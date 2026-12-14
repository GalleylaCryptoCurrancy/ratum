import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.Hygiene

/-!
# Account-database wire, multi-slot dirty frames, and CPI stack buffers

* `commit_dirty_and_clean` lifts one data-only `MemStackOr` frame over a list of dirty slots
  to the committed account database: clean accounts, and presence, owner, lamports, length,
  executable bit, raw bytes and typed `readBytes` of every dirty slot.
* `MemStackOr.chain_dirty` and `dirtyData_subset_of_mem` chain handler phases and widen
  their footprints to one dirty list. `commitCoverage_of_readonly_or_mem` and friends build
  `CommitCoverage` for arbitrary slot lists.
* `CpiBufAuto`: stack-only frames, `inAccMem` geometry, `Avoids` footprints, header
  preservation, and read framing for CPI stack buffers below `STACK_MEM_HI`.
* Tactics `svm_dirty_sub`, `svm_acc_read` and `svm_wire_commit`.
-/

namespace LeanSVM.Verify.WireAuto

open LeanSVM TxCommitFrame FrameAuto

/-! ### Dirty-slot footprint algebra -/

section DirtyAlgebra

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix progId n}

/-- Widen a dirty-data footprint along list inclusion. -/
theorem dirtyData_subset_of_mem {d₁ d₂ : List (Fin n)} (h : ∀ i ∈ d₁, i ∈ d₂) {x : Ptr}
    (hx : dirtyData b d₁ x) : dirtyData b d₂ x := by
  obtain ⟨i, hi, hnd, hIn⟩ := hx
  obtain ⟨j, hj, he⟩ := List.mem_map.mp hi
  obtain rfl : j = i := Fin.ext he
  exact ⟨j, List.mem_map_of_mem (h j hj), hnd, hIn⟩

theorem not_dirtyData_nil {x : Ptr} : ¬ dirtyData b [] x := by
  rintro ⟨_, hi, _, _⟩
  exact List.not_mem_nil hi

theorem dirtyData_cons_of {i : Fin n} {d : List (Fin n)} {x : Ptr} (hx : dirtyData b d x) :
    dirtyData b (i :: d) x :=
  dirtyData_subset_of_mem (fun _ hj => List.mem_cons_of_mem _ hj) hx

theorem dirtyData_append_left {d₁ d₂ : List (Fin n)} {x : Ptr} (hx : dirtyData b d₁ x) :
    dirtyData b (d₁ ++ d₂) x :=
  dirtyData_subset_of_mem (fun _ hj => List.mem_append_left _ hj) hx

theorem dirtyData_append_right {d₁ d₂ : List (Fin n)} {x : Ptr} (hx : dirtyData b d₂ x) :
    dirtyData b (d₁ ++ d₂) x :=
  dirtyData_subset_of_mem (fun _ hj => List.mem_append_right _ hj) hx

/-- A span inside a dirty slot's data buffer, including realloc padding, is dirty. -/
theorem in_dirtyData_padded {dirty : List (Fin n)} {i : Fin n} (hi : i ∈ dirty)
    (hnd : b.nonDup i = true) {off w x : UInt64}
    (hFit : off.toNat + w.toNat ≤ (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hx : inSpan (b.dataPtr i.val + off) w x) : dirtyData b dirty x := by
  have hEnd := (b.slot_info hnd).2.1
  have hData : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hOff : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  refine ⟨i, List.mem_map_of_mem hi, hnd, ?_⟩
  unfold inSpan at hx
  unfold inSpanNat
  rw [hOff] at hx
  omega

/-- Every field in the first 10 KiB of a dirty slot is dirty, whatever the account length. -/
theorem in_dirtyData_small {dirty : List (Fin n)} {i : Fin n} (hi : i ∈ dirty)
    (hnd : b.nonDup i = true) {off w x : UInt64}
    (hFit : off.toNat + w.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    (hx : inSpan (b.dataPtr i.val + off) w x) : dirtyData b dirty x :=
  in_dirtyData_padded hi hnd (Nat.le_trans hFit (Nat.le_add_left _ _)) hx

/-- The base-pointer form of `in_dirtyData_small`. -/
theorem in_dirtyData_base {dirty : List (Fin n)} {i : Fin n} (hi : i ∈ dirty)
    (hnd : b.nonDup i = true) {w x : UInt64}
    (hFit : w.toNat ≤ (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hx : inSpan (b.dataPtr i.val) w x) : dirtyData b dirty x :=
  in_dirtyData_padded (off := 0) hi hnd (by simpa using hFit) (by simpa only [u64_add_0] using hx)

end DirtyAlgebra

/-! ### Multi-phase `MemStackOr` chaining -/

namespace MemStackOr

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix progId n}
  {s₁ s₂ s₃ : SvmState} {W₁ W₂ : Ptr → Prop}

theorem symm (h : MemStackOr s₁ s₂ W₁) : MemStackOr s₂ s₁ W₁ :=
  memEqOutside_symm h

/-- Re-express any write footprint as the dirty-data footprint of `dirty`. -/
theorem to_dirty {dirty : List (Fin n)} (h : MemStackOr s₁ s₂ W₁)
    (hW : ∀ x, W₁ x → dirtyData b dirty x) : MemStackOr s₁ s₂ (dirtyData b dirty) :=
  h.weaken hW

/-- Chain two phases and widen both footprints to one dirty list. -/
theorem chain_dirty {dirty : List (Fin n)} (h₁ : MemStackOr s₁ s₂ W₁) (h₂ : MemStackOr s₂ s₃ W₂)
    (hW₁ : ∀ x, W₁ x → dirtyData b dirty x) (hW₂ : ∀ x, W₂ x → dirtyData b dirty x) :
    MemStackOr s₁ s₃ (dirtyData b dirty) :=
  (h₁.weaken hW₁).trans_same (h₂.weaken hW₂)

/-- Chain two dirty-list phases into their common superset. -/
theorem chain_dirty_mem {d₁ d₂ dirty : List (Fin n)}
    (h₁ : MemStackOr s₁ s₂ (dirtyData b d₁)) (h₂ : MemStackOr s₂ s₃ (dirtyData b d₂))
    (hs₁ : ∀ i ∈ d₁, i ∈ dirty) (hs₂ : ∀ i ∈ d₂, i ∈ dirty) :
    MemStackOr s₁ s₃ (dirtyData b dirty) :=
  chain_dirty h₁ h₂ (fun _ => dirtyData_subset_of_mem hs₁) (fun _ => dirtyData_subset_of_mem hs₂)

/-- Drop the stack part of a footprint: stack bytes are always allowed by `MemStackOr`. -/
theorem weaken_stack {W : Ptr → Prop} (hSub : ∀ x, W₁ x → x.toNat < STACK_MEM_HI.toNat ∨ W x)
    (h : MemStackOr s₁ s₂ W₁) : MemStackOr s₁ s₂ W :=
  fun x hx => h x fun hor => hx (hor.elim Or.inl (hSub x))

/-- A stack-only phase followed by a dirty phase. -/
theorem stack_then {W : Ptr → Prop} (h₁ : MemStackOr s₁ s₂ (fun _ => False))
    (h₂ : MemStackOr s₂ s₃ W) : MemStackOr s₁ s₃ W :=
  (h₁.weaken fun _ h => h.elim).trans_same h₂

/-- A dirty phase followed by a stack-only phase. -/
theorem then_stack {W : Ptr → Prop} (h₁ : MemStackOr s₁ s₂ W)
    (h₂ : MemStackOr s₂ s₃ (fun _ => False)) : MemStackOr s₁ s₃ W :=
  h₁.trans_same (h₂.weaken fun _ h => h.elim)

end MemStackOr

/-! ### Commit coverage builders -/

section Coverage

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix progId n}
  {dirty : List (Fin n)}

/-- Every transaction key is read-only, already present, or a dirty key. -/
theorem commitCoverage_of_readonly_or_mem
    (h : ∀ m ∈ metas, metaIsWritable metas m.key = false ∨ c.accts m.key ≠ none ∨
      m.key ∈ dirtyKeys b dirty) :
    CommitCoverage b dirty := by
  intro key hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  obtain ⟨⟨_, hW⟩, hAbsent⟩ := (CommitCoverage.materialized_facts b.hB).1 hi
  rcases h _ (List.getElem_mem i.isLt) with h | h | h
  · exact absurd (hW.symm.trans h) (by decide)
  · exact absurd hAbsent h
  · exact h

/-- No writable transaction key is absent from the database. -/
theorem commitCoverage_of_writable_present
    (h : ∀ key, metaIsWritable metas key = true → c.accts key ≠ none) : CommitCoverage b dirty :=
  commitCoverage_of_readonly_or_mem fun m _ => by
    cases hW : metaIsWritable metas m.key with
    | false => exact Or.inl rfl
    | true => exact Or.inr (Or.inl (h _ hW))

/-- Every transaction key is already present in the database. -/
theorem commitCoverage_of_present (h : ∀ m ∈ metas, c.accts m.key ≠ none) :
    CommitCoverage b dirty :=
  commitCoverage_of_readonly_or_mem fun m hm => Or.inr (Or.inl (h m hm))

/-- Coverage of a full-length bundle from a per-slot condition. -/
theorem commitCoverage_of_slots (hn : metas.length ≤ n)
    (h : ∀ i : Fin n, metaIsWritable metas (b.key i) = false ∨ c.accts (b.key i) ≠ none ∨
      i ∈ dirty) :
    CommitCoverage b dirty := by
  refine commitCoverage_of_readonly_or_mem fun m hm => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
  let i : Fin n := ⟨j, Nat.lt_of_lt_of_le hj hn⟩
  have hk : b.key i = (metas[j]'hj).key := rfl
  rcases h i with h | h | h
  · exact Or.inl (hk ▸ h)
  · exact Or.inr (Or.inl (hk ▸ h))
  · exact Or.inr (Or.inr (hk ▸ List.mem_map_of_mem h))

/-- Coverage is monotone in the dirty list. -/
theorem CommitCoverage.mono {d₁ d₂ : List (Fin n)} (h : CommitCoverage b d₁)
    (hs : ∀ i ∈ d₁, i ∈ d₂) : CommitCoverage b d₂ := by
  intro key hk
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (h key hk)
  exact List.mem_map_of_mem (hs i hi)

theorem writable_nil : ∀ i ∈ ([] : List (Fin n)), WritableSlot b i :=
  fun _ h => absurd h List.not_mem_nil

theorem writable_cons {i : Fin n} {d : List (Fin n)} (hi : WritableSlot b i)
    (hd : ∀ j ∈ d, WritableSlot b j) : ∀ j ∈ i :: d, WritableSlot b j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hi
  · exact hd j hj

end Coverage

/-! ### Multi-slot commit -/

section MultiSlot

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix progId n}
  {dirty : List (Fin n)} {sPre sPost : SvmState}

/-- The committed account of slot `i`. -/
abbrev postAcct (b : TxSlotBundle c metas signers ix progId n) (sPost : SvmState) (i : Fin n) :
    ChainAcct :=
  (commitTx c metas signers sPost).acctOrEmpty (b.key i)

/-- A certified dirty-slot list: every slot is writable and the list covers materializations. -/
structure DirtySlotSet (b : TxSlotBundle c metas signers ix progId n) where
  slots : List (Fin n)
  writable : ∀ i ∈ slots, WritableSlot b i
  cover : CommitCoverage b slots

/-- The expected decoded post-state value of one dirty slot, read through its own codec. -/
structure SlotSpec (b : TxSlotBundle c metas signers ix progId n) (sPost : SvmState) : Type 1 where
  slot : Fin n
  α : Type
  codec : TypedStructCodec α
  value : α
  fits : codec.size.toNat ≤ (b.acct slot).data.size
  read_eq : codec.read sPost (b.dataPtr slot.val) = value

/-- Everything a data-only handler frame says about the committed account database. -/
structure MultiSlotPost (b : TxSlotBundle c metas signers ix progId n) (dirty : List (Fin n))
    (sPost : SvmState) (specs : List (SlotSpec b sPost)) : Prop where
  clean : CleanAccounts b dirty sPost
  present : ∀ i ∈ dirty,
    (commitTx c metas signers sPost).accts (b.key i) = some (postAcct b sPost i)
  owner : ∀ i ∈ dirty, (postAcct b sPost i).owner = (b.acct i).owner
  lamports : ∀ i ∈ dirty, (postAcct b sPost i).lamports = (b.acct i).lamports
  dataLen : ∀ i ∈ dirty, (postAcct b sPost i).data.size = (b.acct i).data.size
  executable : ∀ i ∈ dirty, (postAcct b sPost i).executable = (b.acct i).executable
  data : ∀ i ∈ dirty,
    (postAcct b sPost i).data = readByteArray sPost (b.dataPtr i.val) (b.acct i).data.size
  readStruct : ∀ i ∈ dirty, ∀ {α : Type} (codec : TypedStructCodec α),
    codec.size.toNat ≤ (b.acct i).data.size →
      codec.readBytes (postAcct b sPost i).data = codec.read sPost (b.dataPtr i.val)
  lamports_all : ∀ key, ((commitTx c metas signers sPost).acctOrEmpty key).lamports =
    (c.acctOrEmpty key).lamports
  typed : ∀ v ∈ specs, v.codec.readBytes (postAcct b sPost v.slot).data = v.value
  readback : ∀ i ∈ dirty, SlotReadback b sPost i

/-- One call: lift a data-only frame over `dirty` and decode every listed slot. -/
theorem commit_dirty_and_clean (hPre : sPre.mem = b.sPre.mem)
    (hFrame : MemStackOr sPre sPost (dirtyData b dirty))
    (hw : ∀ i ∈ dirty, WritableSlot b i) (hCover : CommitCoverage b dirty)
    (specs : List (SlotSpec b sPost)) (hSpecs : ∀ v ∈ specs, v.slot ∈ dirty) :
    MultiSlotPost b dirty sPost specs := by
  have h := of_memStackOr hPre hFrame hw hCover.covers
  refine ⟨h.unchanged, fun i hi => (h.readback i hi).lookup, fun i hi => (h.readback i hi).owner_eq,
    fun i _ => h.lamports_unchanged _, fun i hi => (h.readback i hi).data_size_eq,
    fun i hi => (h.readback i hi).executable_eq, fun i hi => (h.readback i hi).data_eq,
    fun i hi _ codec hFit => (h.readback i hi).readStruct codec hFit, h.lamports_unchanged, ?_,
    h.readback⟩
  intro v hv
  rw [(h.readback v.slot (hSpecs v hv)).readStruct v.codec v.fits, v.read_eq]

/-- `commit_dirty_and_clean` for a certified dirty-slot set. -/
theorem DirtySlotSet.commit (D : DirtySlotSet b) (hPre : sPre.mem = b.sPre.mem)
    (hFrame : MemStackOr sPre sPost (dirtyData b D.slots))
    (specs : List (SlotSpec b sPost)) (hSpecs : ∀ v ∈ specs, v.slot ∈ D.slots) :
    MultiSlotPost b D.slots sPost specs :=
  commit_dirty_and_clean hPre hFrame D.writable D.cover specs hSpecs

private theorem byteArray_eq_of_size_zero {a a' : ByteArray} (ha : a.size = 0) (ha' : a'.size = 0) :
    a = a' := by
  cases a; cases a'
  simp only [ByteArray.size] at ha ha'
  rw [Array.eq_empty_of_size_eq_zero ha, Array.eq_empty_of_size_eq_zero ha']

private theorem chainAcct_ext {a a' : ChainAcct} (hk : a.key = a'.key) (ho : a.owner = a'.owner)
    (hl : a.lamports = a'.lamports) (hd : a.data = a'.data) (he : a.executable = a'.executable) :
    a = a' := by
  cases a; cases a'
  simp only at hk ho hl hd he
  subst hk ho hl hd he
  rfl

/-- Extend `dirty` by every canonical materialization, so coverage holds by construction. -/
private theorem extended_frame (hPre : sPre.mem = b.sPre.mem)
    (hFrame : MemStackOr sPre sPost (dirtyData b dirty)) (hw : ∀ i ∈ dirty, WritableSlot b i) :
    DataFrame (CommitCoverage.fullBundle (progId := progId) b.hB)
      (dirty.map (Fin.castLE b.hLen) ++ CommitCoverage.materialized (progId := progId) b.hB) sPost := by
  let full := CommitCoverage.fullBundle (progId := progId) b.hB
  let all := dirty.map (Fin.castLE b.hLen) ++ CommitCoverage.materialized (progId := progId) b.hB
  have hLift {i} (hi : b.nonDup i = true) : full.nonDup (Fin.castLE b.hLen i) = true :=
    (CommitCoverage.full_nonDup b.hB _).2 (b.hNonDup i hi)
  have hWrites : ∀ i ∈ all, WritableSlot full i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact ⟨hLift (hw j hj).1, (hw j hj).2⟩
    · exact ((CommitCoverage.materialized_facts b.hB).1 hi).1
  have hCover : CommitCoverage full all := by
    intro key hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    exact List.mem_map_of_mem (List.mem_append_right _ hi)
  have hFull : MemStackOr sPre sPost (dirtyData full all) := hFrame.weaken fun _ ⟨i, hi, hn, hx⟩ => by
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hi
    obtain rfl : j = i := Fin.ext he
    exact ⟨Fin.castLE b.hLen j,
      List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem hj)), hLift hn, hx⟩
  exact of_memStackOr hPre hFull hWrites hCover.covers

/-- Every key outside `dirtyKeys b dirty` keeps its `acctOrEmpty` view after the commit.

**`CleanView` vs `CleanAccounts` (read before relying on either).** `CleanView` compares
`Chain.acctOrEmpty`, where an ABSENT account (`accts key = none`) reads as the empty System
account. So an absent writable key that `commitTx` materializes as an empty account still
satisfies `CleanView` even though the underlying map gained a `some` entry; `CleanView` therefore
needs no `CommitCoverage` (see `lift_data_open`). `CleanAccounts` (`FrameAuto.lean`) is strictly
stronger: it compares the exact `Chain.accts` map (presence bit included) and is only derivable
with `CommitCoverage` (absent writable keys must sit in the dirty list; see
`commit_dirty_and_clean`). Use `CleanView` for value-level reasoning about balances/data and
`CleanAccounts` whenever account existence matters. -/
def CleanView (b : TxSlotBundle c metas signers ix progId n) (dirty : List (Fin n))
    (sPost : SvmState) : Prop :=
  ∀ key ∉ dirtyKeys b dirty, (commitTx c metas signers sPost).acctOrEmpty key = c.acctOrEmpty key

/-- Coverage-free lift: clean keys keep their `acctOrEmpty` view (absent writable keys are
    materialized as the same empty account) and every dirty slot has its readback. -/
theorem lift_data_open (hPre : sPre.mem = b.sPre.mem)
    (hFrame : MemStackOr sPre sPost (dirtyData b dirty)) (hw : ∀ i ∈ dirty, WritableSlot b i) :
    CleanView b dirty sPost ∧ ∀ i ∈ dirty, SlotReadback b sPost i := by
  have h := extended_frame hPre hFrame hw
  refine ⟨fun key hClean => ?_, fun i hi => ?_⟩
  · by_cases hk : key ∈ dirtyKeys (CommitCoverage.fullBundle (progId := progId) b.hB)
        (dirty.map (Fin.castLE b.hLen) ++ CommitCoverage.materialized (progId := progId) b.hB)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact absurd (List.mem_map_of_mem (f := b.key) hj) hClean
      · have hNone := ((CommitCoverage.materialized_facts b.hB).1 hi).2
        have hRead := h.readback i (List.mem_append_right _ hi)
        have hEmpty : c.acctOrEmpty ((CommitCoverage.fullBundle (progId := progId) b.hB).key i) =
            { key := (CommitCoverage.fullBundle (progId := progId) b.hB).key i, owner := Pubkey.zero,
              lamports := 0, data := ByteArray.empty, executable := false } := by
          unfold Chain.acctOrEmpty; rw [hNone]
        apply chainAcct_ext
        · rw [(commitTx c metas signers sPost).keysConsistent _ _ hRead.lookup, hEmpty]
        · exact hRead.owner_eq
        · exact h.lamports_unchanged _
        · apply byteArray_eq_of_size_zero
          · rw [hRead.data_size_eq]
            exact congrArg (fun a => a.data.size) hEmpty
          · rw [hEmpty]; rfl
        · exact hRead.executable_eq
    · exact h.acct_unchanged hk
  · have read := h.readback (Fin.castLE b.hLen i) (List.mem_append_left _ (List.mem_map_of_mem hi))
    exact ⟨hw i hi, read.lookup, read.data_eq, read.owner_eq, read.lamports_eq_read,
      read.executable_eq, read.span_valid⟩

namespace MultiSlotPost

variable {specs : List (SlotSpec b sPost)}

/-- Decode a dirty slot from an equation on `sPost`. -/
theorem typed_of_read (h : MultiSlotPost b dirty sPost specs) {i : Fin n} (hi : i ∈ dirty)
    {α : Type} (codec : TypedStructCodec α) {v : α} (hFit : codec.size.toNat ≤ (b.acct i).data.size)
    (hRead : codec.read sPost (b.dataPtr i.val) = v) : codec.readBytes (postAcct b sPost i).data = v :=
  (h.readStruct i hi codec hFit).trans hRead

theorem toDataFrame (h : MultiSlotPost b dirty sPost specs) : DataFrame b dirty sPost :=
  ⟨⟨h.clean, h.readback⟩, h.lamports_all⟩

theorem acct_unchanged (h : MultiSlotPost b dirty sPost specs) {key : Pubkey}
    (hClean : key ∉ dirtyKeys b dirty) :
    (commitTx c metas signers sPost).acctOrEmpty key = c.acctOrEmpty key := by
  unfold Chain.acctOrEmpty
  rw [h.clean key hClean]

/-- A clean canonical slot is committed unchanged. -/
theorem slot_unchanged (h : MultiSlotPost b dirty sPost specs) {i : Fin n}
    (hnd : b.nonDup i = true) (hClean : i ∉ dirty) : postAcct b sPost i = b.acct i :=
  h.toDataFrame.slot_unchanged hnd hClean

/-- Owner, executable bit and data length of every key are unchanged. -/
theorem metadata (h : MultiSlotPost b dirty sPost specs) (key : Pubkey) :
    ((commitTx c metas signers sPost).acctOrEmpty key).owner = (c.acctOrEmpty key).owner ∧
    ((commitTx c metas signers sPost).acctOrEmpty key).executable = (c.acctOrEmpty key).executable ∧
    ((commitTx c metas signers sPost).acctOrEmpty key).data.size = (c.acctOrEmpty key).data.size :=
  h.toDataFrame.metadata_unchanged key

end MultiSlotPost

end MultiSlot

/-! ### CPI stack buffers and account-memory framing (`CpiBufAuto`) -/

namespace CpiBufAuto

/-- `[p, p + len)` lies in account or input memory (at or above `STACK_MEM_HI`) without wrap. -/
def inAccMem (p : Ptr) (len : Nat) : Prop :=
  STACK_MEM_HI.toNat ≤ p.toNat ∧ p.toNat + len < 2 ^ 64

section Geometry

variable {p a off x : Ptr} {len w : Nat}

theorem inAccMem_iff_spanValid {sz : UInt64} : inAccMem p sz.toNat ↔ SpanValid p sz := Iff.rfl

theorem inAccMem.spanValid {sz : UInt64} (h : inAccMem p len) (hle : sz.toNat ≤ len) :
    SpanValid p sz :=
  ⟨h.1, by have := h.2; omega⟩

theorem inAccMem_of_spanValid {sz : UInt64} (h : SpanValid p sz) (hle : len ≤ sz.toNat) :
    inAccMem p len :=
  ⟨h.1, by have := h.2; omega⟩

theorem inAccMem.mono (h : inAccMem p len) (hle : w ≤ len) : inAccMem p w :=
  ⟨h.1, by have := h.2; omega⟩

theorem inAccMem.noWrap (h : inAccMem p len) : p.toNat + len ≤ 2 ^ 64 :=
  Nat.le_of_lt h.2

theorem inAccMem.add_toNat (h : inAccMem p len) (hOff : off.toNat ≤ len) :
    (p + off).toNat = p.toNat + off.toNat :=
  u64_add_toNat_noWrap (by have := h.2; omega)

theorem inAccMem_sub (hM : inAccMem p len) (hFit : off.toNat + w ≤ len) : inAccMem (p + off) w := by
  have hAdd := hM.add_toNat (off := off) (by omega)
  exact ⟨by have := hM.1; omega, by have := hM.2; omega⟩

/-- Every byte of an `inAccMem` span is outside the stack. -/
theorem inAccMem.not_stack {sz : UInt64} (h : inAccMem p len) (hx : inSpan p sz x) :
    ¬ x.toNat < STACK_MEM_HI.toNat := by
  unfold inSpan at hx
  have := h.1
  omega

theorem inAccMem_hdr_key (h : inAccMem a len) (hLen : 88 ≤ len := by omega) :
    inAccMem (AccountView.keyPtr a) 32 :=
  inAccMem_sub h (off := ABI.accKeyOffset) (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)

theorem inAccMem_hdr_owner (h : inAccMem a len) (hLen : 88 ≤ len := by omega) :
    inAccMem (AccountView.ownerPtr a) 32 :=
  inAccMem_sub h (off := ABI.accOwnerOffset) (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)

theorem inAccMem_hdr_lamports (h : inAccMem a len) (hLen : 88 ≤ len := by omega) :
    inAccMem (a + ABI.accLamportsOffset) 8 :=
  inAccMem_sub h (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)

theorem inAccMem_hdr_dataLen (h : inAccMem a len) (hLen : 88 ≤ len := by omega) :
    inAccMem (a + ABI.accDataLenOffset) 8 :=
  inAccMem_sub h (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)

theorem inAccMem_hdr_isSigner (h : inAccMem a len) (hLen : 88 ≤ len := by omega) :
    inAccMem (a + ABI.accIsSignerOffset) 1 :=
  inAccMem_sub h (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)

theorem inAccMem_hdr_isWritable (h : inAccMem a len) (hLen : 88 ≤ len := by omega) :
    inAccMem (a + ABI.accIsWritableOffset) 1 :=
  inAccMem_sub h (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)

theorem inAccMem_hdr_isExecutable (h : inAccMem a len) (hLen : 88 ≤ len := by omega) :
    inAccMem (a + ABI.accIsExecutableOffset) 1 :=
  inAccMem_sub h (by have : ABI.accIsExecutableOffset.toNat = 3 := rfl; omega)

theorem inAccMem_data (h : inAccMem a (88 + len)) : inAccMem (AccountView.dataPtr a) len :=
  inAccMem_sub h (off := ABI.accDataOffset) (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)

/-- A field `[dataPtr a + off, … + w)` of an account whose data fits in `len` bytes. -/
theorem inAccMem_data_field (h : inAccMem a (88 + len)) (hFit : off.toNat + w ≤ len) :
    inAccMem (AccountView.dataPtr a + off) w :=
  inAccMem_sub (inAccMem_data h) hFit

/-- A data field of an account whose header and data fit in `len` bytes. -/
theorem inAccMem_data_sub (h : inAccMem a len) (hFit : 88 + off.toNat + w ≤ len) :
    inAccMem (AccountView.dataPtr a + off) w :=
  inAccMem_sub (inAccMem_sub h (off := ABI.accDataOffset) (w := len - 88)
    (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)) (by omega)

theorem inAccMem_data_sub0 (h : inAccMem a len) (hFit : 88 + w ≤ len) :
    inAccMem (AccountView.dataPtr a) w :=
  inAccMem_sub h (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)

/-- Every certified non-duplicate slot header and data buffer is in account memory. -/
theorem inAccMem_slot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n}
    (hnd : b.nonDup i = true) :
    inAccMem (b.slotPtr i.val) (88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) := by
  have h := b.slot_info hnd
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact ⟨Nat.le_trans hStack h.1, by have := h.2.1; omega⟩

end Geometry

/-! #### Stack-only frames -/

section StackOnly

variable {s s' s'' : SvmState} {p x : Ptr}

/-- A stack-only frame is exactly agreement at and above `STACK_MEM_HI`. -/
theorem stackOnly_iff : MemStackOr s s' (fun _ => False) ↔
    ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x :=
  ⟨fun h x hx => h x fun hor => hor.elim (fun hlt => absurd hlt (Nat.not_lt.mpr hx)) id,
   fun h x hx => h x (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))⟩

theorem stackOnly_of_forall (h : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) :
    MemStackOr s s' (fun _ => False) :=
  stackOnly_iff.mpr h

theorem stackOnly_of_memEqOutside
    (h : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    MemStackOr s s' (fun _ => False) :=
  memEqOutside_weaken h fun _ hx => Or.inl hx

theorem stackOnly_refl (s : SvmState) : MemStackOr s s (fun _ => False) :=
  MemStackOr.refl s _

theorem stackOnly_trans (h₁ : MemStackOr s s' (fun _ => False))
    (h₂ : MemStackOr s' s'' (fun _ => False)) : MemStackOr s s'' (fun _ => False) :=
  h₁.trans_same h₂

theorem stackOnly_weaken (W : Ptr → Prop) (h : MemStackOr s s' (fun _ => False)) :
    MemStackOr s s' W :=
  h.weaken fun _ h => h.elim

/-- Any stack-only step preserves every byte of account memory. -/
theorem stackOnly_preserves_accMem (h : MemStackOr s s' (fun _ => False))
    (hx : STACK_MEM_HI.toNat ≤ x.toNat) : s'.mem x = s.mem x :=
  stackOnly_iff.mp h x hx

/-- A footprint below `STACK_MEM_HI` is a stack-only frame. -/
theorem stackOnly_of_span_below {a w : UInt64} (h : MemStackOr s s' (inSpan a w))
    (hStk : a.toNat + w.toNat ≤ STACK_MEM_HI.toNat) : MemStackOr s s' (fun _ => False) :=
  fun x hx => h x fun hor => hx (hor.elim Or.inl fun hin => Or.inl (by unfold inSpan at hin; omega))

end StackOnly

/-! #### Footprints avoided by a read span -/

/-- The span `[p, p + len)` meets no byte of the write footprint `W`. -/
def Avoids (p len : UInt64) (W : Ptr → Prop) : Prop :=
  ∀ x, inSpan p len x → ¬ W x

namespace Avoids

variable {p len a w : UInt64} {W V : Ptr → Prop}

theorem none : Avoids p len (fun _ => False) := fun _ _ h => h

theorem span (hd : spansDisjoint p len a w) : Avoids p len (inSpan a w) :=
  fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm hd) hx

theorem spanNat {k : Nat} (hd : p.toNat + len.toNat ≤ a.toNat ∨ a.toNat + k ≤ p.toNat) :
    Avoids p len (inSpanNat a k) := by
  intro x hx hw
  unfold inSpan at hx
  unfold inSpanNat at hw
  omega

theorem or (h₁ : Avoids p len W) (h₂ : Avoids p len V) : Avoids p len (fun x => W x ∨ V x) :=
  fun x hx hor => hor.elim (h₁ x hx) (h₂ x hx)

theorem weaken (h : Avoids p len W) (hs : ∀ x, V x → W x) : Avoids p len V :=
  fun x hx hv => h x hx (hs x hv)

theorem stack (hp : STACK_MEM_HI.toNat ≤ p.toNat) :
    Avoids p len (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  intro x hx hlt
  unfold inSpan at hx
  omega

theorem stackOr (hp : STACK_MEM_HI.toNat ≤ p.toNat) (h : Avoids p len W) :
    Avoids p len (stackOrRegion W) :=
  (stack hp).or h

/-- A span inside a clean canonical slot avoids every dirty data buffer. -/
theorem clean_slot {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix progId n} {i : Fin n}
    {dirty : List (Fin n)} (hp : WithinSlot b i p len) (hi : b.nonDup i = true)
    (hClean : i ∉ dirty) : Avoids p len (dirtyData b dirty) :=
  fun _ hx => not_dirtyData_of_clean_slot hp hi hClean hx

theorem spans₂ {a₁ w₁ a₂ w₂ : UInt64} (d₁ : spansDisjoint p len a₁ w₁)
    (d₂ : spansDisjoint p len a₂ w₂) : Avoids p len (fun x => inSpan a₁ w₁ x ∨ inSpan a₂ w₂ x) :=
  (span d₁).or (span d₂)

theorem spans₃ {a₁ w₁ a₂ w₂ a₃ w₃ : UInt64} (d₁ : spansDisjoint p len a₁ w₁)
    (d₂ : spansDisjoint p len a₂ w₂) (d₃ : spansDisjoint p len a₃ w₃) :
    Avoids p len (fun x => inSpan a₁ w₁ x ∨ inSpan a₂ w₂ x ∨ inSpan a₃ w₃ x) :=
  (span d₁).or ((span d₂).or (span d₃))

theorem spans₄ {a₁ w₁ a₂ w₂ a₃ w₃ a₄ w₄ : UInt64} (d₁ : spansDisjoint p len a₁ w₁)
    (d₂ : spansDisjoint p len a₂ w₂) (d₃ : spansDisjoint p len a₃ w₃)
    (d₄ : spansDisjoint p len a₄ w₄) :
    Avoids p len (fun x => inSpan a₁ w₁ x ∨ inSpan a₂ w₂ x ∨ inSpan a₃ w₃ x ∨ inSpan a₄ w₄ x) :=
  (span d₁).or ((span d₂).or ((span d₃).or (span d₄)))

/-- Restrict to a fitting subspan. -/
theorem sub {off sz : UInt64} (h : Avoids p len W) (hNW : p.toNat + len.toNat < 2 ^ 64)
    (hFit : off.toNat + sz.toNat ≤ len.toNat) : Avoids (p + off) sz W := by
  intro x hx
  apply h x
  unfold inSpan at hx ⊢
  rw [u64_add_toNat_noWrap (by omega)] at hx
  omega

end Avoids

/-! #### Reads outside the written spans -/

section Reads

variable {s s' : SvmState} {W : Ptr → Prop} {p : Ptr}

theorem accMemUnchanged_outside_writes {sz : UInt64} (h : MemStackOr s s' W) (hv : SpanValid p sz)
    (hA : Avoids p sz W) : AccMemUnchanged s s' p sz :=
  h.accMemUnchanged hv hA

theorem readU8_outside_writes (h : MemStackOr s s' W) (hm : inAccMem p 1) (hA : Avoids p 1 W) :
    s'.readU8 p = s.readU8 p :=
  (readU8_eq_of_memEqRange (h.accMemUnchanged (hm.spanValid (by decide)) hA)).symm

theorem readU16_outside_writes (h : MemStackOr s s' W) (hm : inAccMem p 2) (hA : Avoids p 2 W) :
    s'.readU16 p = s.readU16 p :=
  (readU16_eq_of_memEqRange hm.noWrap (h.accMemUnchanged (hm.spanValid (by decide)) hA)).symm

theorem readU32_outside_writes (h : MemStackOr s s' W) (hm : inAccMem p 4) (hA : Avoids p 4 W) :
    s'.readU32 p = s.readU32 p :=
  (readU32_eq_of_memEqRange hm.noWrap (h.accMemUnchanged (hm.spanValid (by decide)) hA)).symm

theorem readU64_outside_writes (h : MemStackOr s s' W) (hm : inAccMem p 8) (hA : Avoids p 8 W) :
    s'.readU64 p = s.readU64 p :=
  (readU64_eq_of_memEqRange hm.noWrap (h.accMemUnchanged (hm.spanValid (by decide)) hA)).symm

theorem readPubkey_outside_writes (h : MemStackOr s s' W) (hm : inAccMem p 32)
    (hA : Avoids p 32 W) : readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange hm.noWrap (h.accMemUnchanged (hm.spanValid (by decide)) hA)).symm

theorem readStruct_outside_writes {α : Type} (codec : TypedStructCodec α) (h : MemStackOr s s' W)
    (hm : inAccMem p codec.size.toNat) (hA : Avoids p codec.size W) :
    codec.read s' p = codec.read s p :=
  codec.read_local hm (h.accMemUnchanged hm hA)

theorem stackOnly_preserves_readU8 (h : MemStackOr s s' (fun _ => False)) (hm : inAccMem p 1) :
    s'.readU8 p = s.readU8 p :=
  readU8_outside_writes h hm Avoids.none

theorem stackOnly_preserves_readU16 (h : MemStackOr s s' (fun _ => False)) (hm : inAccMem p 2) :
    s'.readU16 p = s.readU16 p :=
  readU16_outside_writes h hm Avoids.none

theorem stackOnly_preserves_readU32 (h : MemStackOr s s' (fun _ => False)) (hm : inAccMem p 4) :
    s'.readU32 p = s.readU32 p :=
  readU32_outside_writes h hm Avoids.none

theorem stackOnly_preserves_readU64 (h : MemStackOr s s' (fun _ => False)) (hm : inAccMem p 8) :
    s'.readU64 p = s.readU64 p :=
  readU64_outside_writes h hm Avoids.none

theorem stackOnly_preserves_readPubkey (h : MemStackOr s s' (fun _ => False))
    (hm : inAccMem p 32) : readPubkey s' p = readPubkey s p :=
  readPubkey_outside_writes h hm Avoids.none

theorem stackOnly_preserves_readStruct {α : Type} (codec : TypedStructCodec α)
    (h : MemStackOr s s' (fun _ => False)) (hm : inAccMem p codec.size.toNat) :
    codec.read s' p = codec.read s p :=
  readStruct_outside_writes codec h hm Avoids.none

theorem stackOnly_accMemUnchanged {sz : UInt64} (h : MemStackOr s s' (fun _ => False))
    (hv : SpanValid p sz) : AccMemUnchanged s s' p sz :=
  h.accMemUnchanged hv Avoids.none

end Reads

/-! #### Serialized account headers -/

/-- The seven serialized header fields of `a` agree between `s` and `s'`. -/
structure HdrEq (s s' : SvmState) (a : AccountView) : Prop where
  key : accKey s' a = accKey s a
  owner : accOwner s' a = accOwner s a
  lamports : s'.readU64 (a + ABI.accLamportsOffset) = s.readU64 (a + ABI.accLamportsOffset)
  dataLen : s'.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset)
  isSigner : s'.readU8 (a + ABI.accIsSignerOffset) = s.readU8 (a + ABI.accIsSignerOffset)
  isWritable : s'.readU8 (a + ABI.accIsWritableOffset) = s.readU8 (a + ABI.accIsWritableOffset)
  isExecutable :
    s'.readU8 (a + ABI.accIsExecutableOffset) = s.readU8 (a + ABI.accIsExecutableOffset)

namespace HdrEq

variable {s s' s'' : SvmState} {a : AccountView} {W : Ptr → Prop}

theorem refl (s : SvmState) (a : AccountView) : HdrEq s s a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trans (h₁ : HdrEq s s' a) (h₂ : HdrEq s' s'' a) : HdrEq s s'' a :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2, h₂.3.trans h₁.3, h₂.4.trans h₁.4, h₂.5.trans h₁.5,
    h₂.6.trans h₁.6, h₂.7.trans h₁.7⟩

theorem symm (h : HdrEq s s' a) : HdrEq s' s a :=
  ⟨h.1.symm, h.2.symm, h.3.symm, h.4.symm, h.5.symm, h.6.symm, h.7.symm⟩

/-- An unchanged 88-byte header gives all seven field equalities. -/
theorem of_unchanged (hv : SpanValid a 88) (hU : AccMemUnchanged s s' a 88) : HdrEq s s' a :=
  ⟨(hU.readPubkey hv (off := ABI.accKeyOffset) (by decide)).symm,
    (hU.readPubkey hv (off := ABI.accOwnerOffset) (by decide)).symm,
    (hU.readU64 hv (off := ABI.accLamportsOffset) (by decide)).symm,
    (hU.readU64 hv (off := ABI.accDataLenOffset) (by decide)).symm,
    (hU.readU8 hv (off := ABI.accIsSignerOffset) (by decide)).symm,
    (hU.readU8 hv (off := ABI.accIsWritableOffset) (by decide)).symm,
    (hU.readU8 hv (off := ABI.accIsExecutableOffset) (by decide)).symm⟩

/-- Any frame whose footprint avoids the header preserves it. -/
theorem of_avoids (h : MemStackOr s s' W) (hm : inAccMem a 88) (hA : Avoids a 88 W) :
    HdrEq s s' a :=
  of_unchanged hm (h.accMemUnchanged hm hA)

end HdrEq

/-- A stack-only step (for example a `k`-account CPI buffer build) preserves every header. -/
theorem stackOnly_preserves_hdr {s s' : SvmState} {a : AccountView}
    (h : MemStackOr s s' (fun _ => False)) (hm : inAccMem a 88) : HdrEq s s' a :=
  HdrEq.of_avoids h hm Avoids.none

theorem stackOnly_preserves_hdrs {s s' : SvmState} {accs : List AccountView}
    (h : MemStackOr s s' (fun _ => False)) (hm : ∀ a ∈ accs, inAccMem a 88) :
    ∀ a ∈ accs, HdrEq s s' a :=
  fun a ha => stackOnly_preserves_hdr h (hm a ha)

/-! #### Stack-buffer writes -/

section Writes

variable {s s' : SvmState}

private theorem stack_lt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide

/-- Universal stack-buffer frame: any program writing only inside a span below `STACK_MEM_HI`. -/
theorem cpi_buf_write_stackOnly {α : Type} {m : SolanaM α} {p w : UInt64}
    (hW : WritesWithin (inSpan p w) m) (hStk : p.toNat + w.toNat ≤ STACK_MEM_HI.toNat)
    {r : α} (hok : m s = .ok r s') : MemStackOr s s' (fun _ => False) :=
  fun x hx => hW s r s' hok x fun hin => hx (Or.inl (by unfold inSpan at hin; omega))

theorem cpi_buf_write_stackOnly_nat {α : Type} {m : SolanaM α} {p : UInt64} {w : Nat}
    (hW : WritesWithin (inSpanNat p w) m) (hStk : p.toNat + w ≤ STACK_MEM_HI.toNat)
    {r : α} (hok : m s = .ok r s') : MemStackOr s s' (fun _ => False) :=
  fun x hx => hW s r s' hok x fun hin => hx (Or.inl (by unfold inSpanNat at hin; omega))

/-- Lift a stack-buffer footprint to a composable `WritesWithin` for `MemStackOr.of_writesWithin`. -/
theorem writesWithin_stack {α : Type} {m : SolanaM α} {p w : UInt64}
    (hW : WritesWithin (inSpan p w) m) (hStk : p.toNat + w.toNat ≤ STACK_MEM_HI.toNat)
    (V : Ptr → Prop) : WritesWithin (stackOrRegion V) m :=
  WritesWithin.weaken (fun _ hin => Or.inl (by unfold inSpan at hin; omega)) hW

theorem writesWithin_stack_nat {α : Type} {m : SolanaM α} {p : UInt64} {w : Nat}
    (hW : WritesWithin (inSpanNat p w) m) (hStk : p.toNat + w ≤ STACK_MEM_HI.toNat)
    (V : Ptr → Prop) : WritesWithin (stackOrRegion V) m :=
  WritesWithin.weaken (fun _ hin => Or.inl (by unfold inSpanNat at hin; omega)) hW

theorem rawStoreU8_stackOnly {addr : Ptr} {v : UInt8} {u : Unit}
    (hStk : addr.toNat + 1 ≤ STACK_MEM_HI.toNat) (hok : rawStoreU8 addr v s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  cpi_buf_write_stackOnly (WritesWithin.rawStoreU8 addr v) hStk hok

theorem rawStoreU16_stackOnly {addr : Ptr} {v : UInt16} {u : Unit}
    (hStk : addr.toNat + 2 ≤ STACK_MEM_HI.toNat) (hok : rawStoreU16 addr v s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  cpi_buf_write_stackOnly (WritesWithin.rawStoreU16 addr v (by have := stack_lt; omega)) hStk hok

theorem rawStoreU32_stackOnly {addr : Ptr} {v : UInt32} {u : Unit}
    (hStk : addr.toNat + 4 ≤ STACK_MEM_HI.toNat) (hok : rawStoreU32 addr v s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  cpi_buf_write_stackOnly (WritesWithin.rawStoreU32 addr v (by have := stack_lt; omega)) hStk hok

theorem rawStoreU64_stackOnly {addr v : UInt64} {u : Unit}
    (hStk : addr.toNat + 8 ≤ STACK_MEM_HI.toNat) (hok : rawStoreU64 addr v s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  cpi_buf_write_stackOnly (WritesWithin.rawStoreU64 addr v (by have := stack_lt; omega)) hStk hok

theorem storeU8_stackOnly {ptr off : UInt64} {v : UInt8} {u : Unit}
    (hStk : (ptr + off).toNat + 1 ≤ STACK_MEM_HI.toNat) (hok : storeU8 ptr off v s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  rawStoreU8_stackOnly hStk hok

theorem storeU16_stackOnly {ptr off : UInt64} {v : UInt16} {u : Unit}
    (hStk : (ptr + off).toNat + 2 ≤ STACK_MEM_HI.toNat) (hok : storeU16 ptr off v s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  rawStoreU16_stackOnly hStk hok

theorem storeU32_stackOnly {ptr off : UInt64} {v : UInt32} {u : Unit}
    (hStk : (ptr + off).toNat + 4 ≤ STACK_MEM_HI.toNat) (hok : storeU32 ptr off v s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  rawStoreU32_stackOnly hStk hok

theorem storeU64_stackOnly {ptr off v : UInt64} {u : Unit}
    (hStk : (ptr + off).toNat + 8 ≤ STACK_MEM_HI.toNat) (hok : storeU64 ptr off v s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  rawStoreU64_stackOnly hStk hok

private theorem buf_add {ptr off : UInt64} {len k : Nat} (hBuf : ptr.toNat + len ≤ STACK_MEM_HI.toNat)
    (hFit : off.toNat + k ≤ len) : (ptr + off).toNat + k ≤ STACK_MEM_HI.toNat := by
  have := stack_lt
  rw [u64_add_toNat_noWrap (by omega)]
  omega

/-- A store at offset `off` of a stack buffer `[ptr, ptr + len)` is stack-only. -/
theorem storeU8_stackBuf {ptr off : UInt64} {len : Nat} {v : UInt8} {u : Unit}
    (hBuf : ptr.toNat + len ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + 1 ≤ len)
    (hok : storeU8 ptr off v s = .ok u s') : MemStackOr s s' (fun _ => False) :=
  storeU8_stackOnly (buf_add hBuf hFit) hok

theorem storeU32_stackBuf {ptr off : UInt64} {len : Nat} {v : UInt32} {u : Unit}
    (hBuf : ptr.toNat + len ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + 4 ≤ len)
    (hok : storeU32 ptr off v s = .ok u s') : MemStackOr s s' (fun _ => False) :=
  storeU32_stackOnly (buf_add hBuf hFit) hok

theorem storeU64_stackBuf {ptr off v : UInt64} {len : Nat} {u : Unit}
    (hBuf : ptr.toNat + len ≤ STACK_MEM_HI.toNat) (hFit : off.toNat + 8 ≤ len)
    (hok : storeU64 ptr off v s = .ok u s') : MemStackOr s s' (fun _ => False) :=
  storeU64_stackOnly (buf_add hBuf hFit) hok

theorem pubkeyCopy_stackOnly {dst src : Ptr} {u : Unit}
    (hStk : dst.toNat + 32 ≤ STACK_MEM_HI.toNat) (hok : pubkeyCopy dst src s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  cpi_buf_write_stackOnly (WritesWithin.pubkeyCopy dst src (by have := stack_lt; omega)) hStk hok

theorem stackAlloc_stackOnly {sz p : UInt64} (hok : stackAlloc sz s = .ok p s') :
    MemStackOr s s' (fun _ => False) :=
  fun x _ => WritesWithin.stackAlloc sz s p s' hok x id

/-- One 16-byte `SolAccountMeta` written into a stack buffer. -/
theorem writeMeta_stackOnly {metaPtr : Ptr} {acc : AccountView} {w sg : UInt8} {u : Unit}
    (hStk : metaPtr.toNat + 16 ≤ STACK_MEM_HI.toNat)
    (hok : CPI.writeMeta metaPtr acc w sg s = .ok u s') : MemStackOr s s' (fun _ => False) :=
  cpi_buf_write_stackOnly_nat (WritesWithin.cpiWriteMeta metaPtr acc w sg
    (by have := stack_lt; omega)) (by omega) hok

/-- One 56-byte `SolAccountInfo` written into a stack buffer. -/
theorem writeAccountInfo_stackOnly {infoPtr : Ptr} {acc : AccountView} {u : Unit}
    (hStk : infoPtr.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hok : CPI.writeAccountInfo infoPtr acc s = .ok u s') : MemStackOr s s' (fun _ => False) :=
  cpi_buf_write_stackOnly_nat (WritesWithin.cpiWriteAccountInfo infoPtr acc
    (by have := stack_lt; omega)) (by omega) hok

/-- One 40-byte `SolInstruction` written into a stack buffer. -/
theorem writeInstruction_stackOnly {ixPtr pk mp nm dp dl : UInt64} {u : Unit}
    (hStk : ixPtr.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hok : CPI.writeInstruction ixPtr pk mp nm dp dl s = .ok u s') :
    MemStackOr s s' (fun _ => False) :=
  cpi_buf_write_stackOnly_nat (WritesWithin.cpiWriteInstruction ixPtr pk mp nm dp dl
    (by have := stack_lt; omega)) hStk hok

/-! Explicit state-level writes, for chains such as `(s.writeU64 a v).writeU32 b w`. -/

theorem memStackOr_writeU8 (s : SvmState) (a : Ptr) (v : UInt8) :
    MemStackOr s (s.writeU8 a v) (inSpan a 1) :=
  fun x hx => mem_writeU8_outside s a x v fun hin => hx (Or.inr hin)

theorem memStackOr_writeU16 {s : SvmState} {a : Ptr} (v : UInt16) (hNW : a.toNat + 2 ≤ 2 ^ 64) :
    MemStackOr s (s.writeU16 a v) (inSpan a 2) :=
  fun x hx => mem_writeU16_outside s a x v hNW fun hin => hx (Or.inr hin)

theorem memStackOr_writeU32 {s : SvmState} {a : Ptr} (v : UInt32) (hNW : a.toNat + 4 ≤ 2 ^ 64) :
    MemStackOr s (s.writeU32 a v) (inSpan a 4) :=
  fun x hx => mem_writeU32_outside s a x v hNW fun hin => hx (Or.inr hin)

theorem memStackOr_writeU64 {s : SvmState} {a : Ptr} (v : UInt64) (hNW : a.toNat + 8 ≤ 2 ^ 64) :
    MemStackOr s (s.writeU64 a v) (inSpan a 8) :=
  fun x hx => mem_writeU64_outside_span s a x v hNW fun hin => hx (Or.inr hin)

theorem memStackOr_writePubkey {s : SvmState} {a : Ptr} (k : Pubkey) (hNW : a.toNat + 32 ≤ 2 ^ 64) :
    MemStackOr s (writePubkey s a k) (inSpan a 32) :=
  fun x hx => mem_writePubkey_outside_span s a x k hNW fun hin => hx (Or.inr hin)

theorem stackOnly_writeU8 {s : SvmState} {a : Ptr} (v : UInt8)
    (hStk : a.toNat + 1 ≤ STACK_MEM_HI.toNat) : MemStackOr s (s.writeU8 a v) (fun _ => False) :=
  stackOnly_of_span_below (memStackOr_writeU8 s a v) hStk

theorem stackOnly_writeU32 {s : SvmState} {a : Ptr} (v : UInt32)
    (hStk : a.toNat + 4 ≤ STACK_MEM_HI.toNat) : MemStackOr s (s.writeU32 a v) (fun _ => False) :=
  stackOnly_of_span_below (memStackOr_writeU32 v (by have := stack_lt; omega)) hStk

theorem stackOnly_writeU64 {s : SvmState} {a : Ptr} (v : UInt64)
    (hStk : a.toNat + 8 ≤ STACK_MEM_HI.toNat) : MemStackOr s (s.writeU64 a v) (fun _ => False) :=
  stackOnly_of_span_below (memStackOr_writeU64 v (by have := stack_lt; omega)) hStk

theorem stackOnly_writePubkey {s : SvmState} {a : Ptr} (k : Pubkey)
    (hStk : a.toNat + 32 ≤ STACK_MEM_HI.toNat) :
    MemStackOr s (writePubkey s a k) (fun _ => False) :=
  stackOnly_of_span_below (memStackOr_writePubkey k (by have := stack_lt; omega)) hStk

end Writes

end CpiBufAuto

/-! ### Tactics -/

section TacticLemmas

variable {s s' : SvmState} {p : Ptr}

theorem readU8_of_unchanged (h : AccMemUnchanged s s' p 1) : s'.readU8 p = s.readU8 p :=
  (readU8_eq_of_memEqRange h).symm

theorem readU16_of_unchanged (hv : SpanValid p 2) (h : AccMemUnchanged s s' p 2) :
    s'.readU16 p = s.readU16 p :=
  (readU16_eq_of_memEqRange (Nat.le_of_lt hv.2) h).symm

theorem readU32_of_unchanged (hv : SpanValid p 4) (h : AccMemUnchanged s s' p 4) :
    s'.readU32 p = s.readU32 p :=
  (readU32_eq_of_memEqRange (Nat.le_of_lt hv.2) h).symm

theorem readU64_of_unchanged (hv : SpanValid p 8) (h : AccMemUnchanged s s' p 8) :
    s'.readU64 p = s.readU64 p :=
  (readU64_eq_of_memEqRange (Nat.le_of_lt hv.2) h).symm

theorem readPubkey_of_unchanged (hv : SpanValid p 32) (h : AccMemUnchanged s s' p 32) :
    readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange (Nat.le_of_lt hv.2) h).symm

/-- Any `memEqOutside` frame is a `MemStackOr` frame with the same footprint. -/
theorem memStackOr_of_memEqOutside {R : Ptr → Prop} (h : memEqOutside s'.mem s.mem R) :
    MemStackOr s s' R :=
  memEqOutside_weaken h fun _ hx => Or.inr hx

theorem slot_dataPtr_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix progId n)
    (j : Nat) : AccountView.dataPtr (b.slotPtr j) = b.dataPtr j := rfl

end TacticLemmas

section Tactics

open Lean Elab Tactic Meta

/-! #### List, slot and arithmetic closers -/

/-- Arithmetic for offsets, widths, and stack/account bounds. -/
macro "svm_wire_arith" : tactic => `(tactic| first
  | with_reducible assumption
  | decide
  | omega
  | exact Nat.le_trans (by decide) (Nat.le_add_left _ _)
  | (simp (config := { failIfUnchanged := false }) only [FrameAuto.slotSize, ABI.accKeyOffset,
       ABI.accOwnerOffset, ABI.accLamportsOffset, ABI.accDataLenOffset, ABI.accDataOffset,
       ABI.accIsSignerOffset, ABI.accIsWritableOffset, ABI.accIsExecutableOffset,
       ABI.maxPermittedDataIncrease, STACK_MEM_HI, ACC_MEM_LO, UInt64.reduceToNat,
       UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, stackOrRegion,
       CpiBufAuto.inAccMem, SpanValid, inSpan, inSpanNat, spansDisjoint, AccountView.keyPtr,
       AccountView.ownerPtr, AccountView.dataPtr] at * <;> omega))

/-- Close `i ∈ l`. -/
macro "svm_wire_mem" : tactic => `(tactic| first
  | assumption
  | exact List.mem_cons_self ..
  | decide
  | (simp; done)
  | (simp [*]; done))

/-- Close `i ≠ j`. -/
macro "svm_wire_ne" : tactic => `(tactic| first
  | assumption
  | exact Ne.symm ‹_›
  | decide
  | (intro h; injection h))

/-- Close `i ∉ l`. -/
macro "svm_wire_not_mem" : tactic => `(tactic| first
  | assumption
  | decide
  | (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or, not_or]
     repeat' constructor
     all_goals svm_wire_ne)
  | (simp [*]; done))

/-- Close list inclusion `∀ i ∈ l₁, i ∈ l₂`. -/
macro "svm_wire_sub" : tactic => `(tactic| first
  | assumption
  | exact fun _ h => h
  | (intro i hi
     repeat' (first
       | (have h := List.mem_cons.mp hi; clear hi; rcases h with rfl | hi)
       | (have h := List.mem_append.mp hi; clear hi; rcases h with hi | hi)
       | exact absurd hi List.not_mem_nil)
     all_goals svm_wire_mem))

/-- Close `b.nonDup i = true`. -/
macro "svm_wire_nonDup" : tactic => `(tactic| first
  | assumption
  | rfl
  | (apply And.left; assumption)
  | (apply And.left; apply ‹∀ _ ∈ _, TxCommitFrame.WritableSlot _ _›; svm_wire_mem)
  | decide)

/-! #### Syntactic pointer shapes

Side goals are discharged by choosing lemmas from the *syntactic* shape of a pointer. Plain
unification of `?base + ?off` against an unrelated pointer can unfold `accPtr` or `UInt64.add`
modulo `2 ^ 64` and exhaust the heartbeat budget, so it is never attempted. -/

private inductive PtrShape where
  /-- `b.dataPtr i.val (+ off)`. -/
  | slotData (b i : Expr) (off : Option Expr)
  /-- `b.slotPtr i.val (+ off)`, including `keyPtr`/`ownerPtr` of a slot. -/
  | slotHdr (b i : Expr) (off : Option Expr)
  /-- Any other base pointer, with an optional offset. -/
  | acc (base : Expr) (off : Option Expr)
  deriving Inhabited

private def finOfVal? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Fin.val 2 then some (e.getArg! 1) else none

private partial def ptrShape (p : Expr) : PtrShape :=
  let p := p.consumeMData
  let hdr (q : Expr) (off : Name) : PtrShape :=
    match ptrShape q with
    | .slotHdr b i none => .slotHdr b i (some (mkConst off))
    | _ => .acc q (some (mkConst off))
  if p.isAppOfArity ``HAdd.hAdd 6 then
    match ptrShape (p.getArg! 4) with
    | .slotData b i none => .slotData b i (some (p.getArg! 5))
    | .slotHdr b i none => .slotHdr b i (some (p.getArg! 5))
    | _ => .acc (p.getArg! 4) (some (p.getArg! 5))
  else if p.isAppOfArity ``TxSlotBundle.dataPtr 8 then
    match finOfVal? (p.getArg! 7) with
    | some i => .slotData (p.getArg! 6) i none
    | none => .acc p none
  else if p.isAppOfArity ``TxSlotBundle.slotPtr 8 then
    match finOfVal? (p.getArg! 7) with
    | some i => .slotHdr (p.getArg! 6) i none
    | none => .acc p none
  else if p.isAppOfArity ``AccountView.dataPtr 1 then
    match ptrShape (p.getArg! 0) with
    | .slotHdr b i none => .slotData b i none
    | _ => .acc p none
  else if p.isAppOfArity ``AccountView.keyPtr 1 then hdr (p.getArg! 0) ``ABI.accKeyOffset
  else if p.isAppOfArity ``AccountView.ownerPtr 1 then hdr (p.getArg! 0) ``ABI.accOwnerOffset
  else .acc p none

/-- A `WithinSlot b i p _` proof term for a slot-shaped pointer. -/
private def withinStx? (p : Expr) : TermElabM (Option (Expr × Expr × Term)) := do
  match ptrShape p with
  | .slotData b i (some off) =>
    return some (b, i, ← `(FrameAuto.slot_data_subspan (b := $(← Term.exprToSyntax b))
      (i := $(← Term.exprToSyntax i)) (off := $(← Term.exprToSyntax off)) (by svm_wire_nonDup)
      (by svm_wire_arith)))
  | .slotData b i none =>
    return some (b, i, ← `(FrameAuto.slot_data_span (b := $(← Term.exprToSyntax b))
      (i := $(← Term.exprToSyntax i)) (by svm_wire_nonDup) (by svm_wire_arith)))
  | .slotHdr b i (some off) =>
    return some (b, i, ← `(FrameAuto.slot_subspan (b := $(← Term.exprToSyntax b))
      (i := $(← Term.exprToSyntax i)) (off := $(← Term.exprToSyntax off)) (by svm_wire_nonDup)
      (by svm_wire_arith)))
  | .slotHdr b i none =>
    return some (b, i, ← `(FrameAuto.slot_base_span (b := $(← Term.exprToSyntax b))
      (i := $(← Term.exprToSyntax i)) (by svm_wire_arith)))
  | .acc .. => return none

/-! #### Goal-directed closers -/

private def typeOf (e : Expr) : MetaM Expr := do
  return (← instantiateMVars (← inferType e)).consumeMData.headBeta

private def goalType (g : MVarId) : MetaM Expr := do
  return (← instantiateMVars (← g.getType)).consumeMData.headBeta

/-- Run `tac` on `g` and return the remaining goals. A step that logs an error fails: failed
    term elaboration and unsolved nested tactic blocks are reported by logging, not thrown. -/
private def runChecked (g : MVarId) (tac : TSyntax `tactic) : TacticM (List MVarId) := do
  let log ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let gs ← Tactic.run g (evalTactic tac)
    if (← Core.getMessageLog).hasErrors then throwError "svm_wire: tactic step logged errors"
    return gs
  finally
    Core.setMessageLog log

/-- Run `tac` on `g`, requiring it to close the goal. -/
private def closeWith (g : MVarId) (tac : TSyntax `tactic) : TacticM Unit := do
  unless (← runChecked g tac).isEmpty do throwError "svm_wire: side goal not closed"

/-- Try `tac` on `g`; restore the state on failure. -/
private def tryClose (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    closeWith g tac
    return true
  catch _ =>
    saved.restore
    return false

private def tryCloseAll (g : MVarId) (tacs : List (TSyntax `tactic)) : TacticM Bool := do
  for tac in tacs do
    if ← tryClose g tac then return true
  return false

/-- The value of a closed `UInt64` term such as a struct size or a named field offset. -/
private def u64Value? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar || (e.nat?).isSome then return none
  if e.isAppOfArity ``OfNat.ofNat 3 then return none
  try
    let r ← whnf (mkApp (mkConst ``UInt64.toNat) e)
    return match r with
      | .lit (.natVal v) => some v
      | _ => r.nat?
  catch _ => return none

/-- Record `c.toNat = v` for every closed constant in `cs`, so `omega` can see through it. -/
private def addU64Facts (g : MVarId) (cs : List Expr) : MetaM MVarId := do
  let mut g := g
  for c in cs do
    if let some v ← u64Value? c then
      let ty ← mkEq (mkApp (mkConst ``UInt64.toNat) c) (mkNatLit v)
      g ← g.assert `hc ty (← mkDecideProof ty)
      (_, g) ← g.intro1
  return g

private def shapeOff : PtrShape → List Expr
  | .slotData _ _ (some o) | .slotHdr _ _ (some o) | .acc _ (some o) => [o]
  | _ => []

/-- Close `WithinSlot b i p w`. -/
private def proveWithin (g : MVarId) : TacticM Unit := g.withContext do
  if ← tryClose g (← `(tactic| with_reducible assumption)) then return
  let ty ← goalType g
  unless ty.isAppOfArity ``FrameAuto.WithinSlot 10 do throwError "svm_wire: expected WithinSlot"
  let some (_, _, stx) ← withinStx? (ty.getArg! 8) | throwError "svm_wire: not a slot pointer"
  closeWith g (← `(tactic| exact $stx))

/-- Close `SpanValid p sz` from `inAccMem`/`SpanValid` hypotheses or slot geometry. -/
private def proveValid (g : MVarId) : TacticM Unit := g.withContext do
  if ← tryClose g (← `(tactic| with_reducible assumption)) then return
  let ty ← goalType g
  unless ty.isAppOfArity ``SpanValid 2 do throwError "svm_wire: expected SpanValid"
  let p := ty.getArg! 0
  if let some (_, _, w) ← withinStx? p then
    if ← tryClose g (← `(tactic| exact FrameAuto.slot_spanValid $w (by svm_wire_nonDup))) then
      return
  let (base, off?) := match ptrShape p with
    | .acc base off => (base, off)
    | _ => (p, none)
  let dataBase? : Option Expr :=
    if base.isAppOfArity ``AccountView.dataPtr 1 then some (base.getArg! 0) else none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    let isAcc := t.isAppOfArity ``CpiBufAuto.inAccMem 2
    unless isAcc || t.isAppOfArity ``SpanValid 2 do continue
    let q := t.getArg! 0
    let h ← Term.exprToSyntax d.toExpr
    let mut tacs : List (TSyntax `tactic) := []
    if q == p then
      tacs := tacs ++ [← if isAcc then `(tactic| exact CpiBufAuto.inAccMem.spanValid $h (by svm_wire_arith))
        else `(tactic| exact SpanValid.mono (by svm_wire_arith) $h)]
    if let some o := off? then
      let o ← Term.exprToSyntax o
      if q == base then
        tacs := tacs ++ [← if isAcc then `(tactic| exact CpiBufAuto.inAccMem.spanValid
            (CpiBufAuto.inAccMem_sub (off := $o) $h (by svm_wire_arith)) (Nat.le_refl _))
          else `(tactic| exact SpanValid.subspan (off := $o) $h (by svm_wire_arith))]
      if isAcc && dataBase? == some q then
        tacs := tacs ++ [← `(tactic| exact CpiBufAuto.inAccMem.spanValid
          (CpiBufAuto.inAccMem_data_sub (off := $o) $h (by svm_wire_arith)) (Nat.le_refl _))]
    else if isAcc && dataBase? == some q then
      tacs := tacs ++ [← `(tactic| exact CpiBufAuto.inAccMem.spanValid
        (CpiBufAuto.inAccMem_data_sub0 $h (by svm_wire_arith)) (Nat.le_refl _))]
    if ← tryCloseAll g tacs then return
  let g' ← addU64Facts g ([ty.getArg! 1] ++ shapeOff (ptrShape p))
  closeWith g' (← `(tactic| (unfold SpanValid; constructor <;> svm_wire_arith)))

/-- From `hx : inSpan p sz x` and footprint atom(s) `hW`, close `False`. -/
private partial def avoidCore (g : MVarId) (hx hW : Expr) : TacticM Unit := g.withContext do
  let ty ← typeOf hW
  let hxS ← Term.exprToSyntax hx
  let hWS ← Term.exprToSyntax hW
  if ty.isConstOf ``False then
    closeWith g (← `(tactic| exact $hWS))
    return
  if ty.isAppOfArity ``Or 2 then
    for sg in ← g.cases hW.fvarId! do
      avoidCore sg.mvarId (sg.subst.apply hx) sg.fields[0]!
    return
  let p := (← typeOf hx).getArg! 0
  let arith ← `(tactic| svm_wire_arith)
  if ty.isAppOfArity ``inSpan 3 then
    let a := ty.getArg! 0
    let mut tacs : List (TSyntax `tactic) := [
      ← `(tactic| exact absurd $hWS
        (not_inSpan_of_spansDisjoint (by with_reducible assumption) $hxS)),
      ← `(tactic| exact absurd $hWS
        (not_inSpan_of_spansDisjoint (spansDisjoint_symm (by with_reducible assumption)) $hxS))]
    if let some (bA, iA, wA) ← withinStx? a then
      if let some (bP, iP, wP) ← withinStx? p then
        if bA == bP && iA != iP then
          tacs := tacs ++ [← `(tactic| exact absurd $hWS (not_inSpan_of_spansDisjoint
            (FrameAuto.slots_disjoint $wA $wP (by svm_wire_ne) (by svm_wire_nonDup)
              (by svm_wire_nonDup)) $hxS))]
    if ← tryCloseAll g tacs then return
    let sz := (← typeOf hx).getArg! 1
    let g' ← addU64Facts g ([sz, ty.getArg! 1] ++ shapeOff (ptrShape p) ++ shapeOff (ptrShape a))
    if ← tryClose g' arith then return
    throwError "svm_wire: cannot separate the read span from{indentExpr ty}"
  if ty.isAppOf ``TxSlotBundle.inDirtyDataSlots || ty.isAppOf ``TxCommitFrame.dirtyData then
    if let some (_, _, wP) ← withinStx? p then
      if ← tryClose g (← `(tactic| exact absurd $hWS (FrameAuto.not_dirtyData_of_clean_slot $wP
          (by svm_wire_nonDup) (by svm_wire_not_mem) $hxS))) then
        return
    throwError "svm_wire: read span may meet the dirty footprint{indentExpr ty}"
  let sz := (← typeOf hx).getArg! 1
  closeWith (← addU64Facts g ([sz] ++ shapeOff (ptrShape p))) arith

/-- Close `Avoids p sz W` or `∀ x, inSpan p sz x → ¬ W x`. -/
private def proveAvoid (g : MVarId) : TacticM Unit := g.withContext do
  let gs ← runChecked g (← `(tactic| ((try unfold CpiBufAuto.Avoids); intro x hx hW)))
  let [g'] := gs | throwError "svm_wire: unexpected Avoids goal"
  g'.withContext do
    let decls := (← getLCtx).decls.toArray.filterMap id
    let some hW := decls.back? | throwError "svm_wire: missing hypothesis"
    let some hx := decls[decls.size - 2]? | throwError "svm_wire: missing hypothesis"
    avoidCore g' hx.toExpr hW.toExpr

/-- Close a `dirtyData` goal from a footprint hypothesis `hx`. -/
private partial def dirtyCore (g : MVarId) (hx : Expr) : TacticM Unit := g.withContext do
  let ty ← typeOf hx
  let hxS ← Term.exprToSyntax hx
  if ty.isConstOf ``False then
    closeWith g (← `(tactic| exact False.elim $hxS))
    return
  if ty.isAppOfArity ``Or 2 then
    for sg in ← g.cases hx.fvarId! do
      dirtyCore sg.mvarId sg.fields[0]!
    return
  if ← tryClose g (← `(tactic| with_reducible exact $hxS)) then return
  if ty.isAppOf ``TxSlotBundle.inDirtyDataSlots || ty.isAppOf ``TxCommitFrame.dirtyData then
    closeWith g (← `(tactic| exact dirtyData_subset_of_mem (by svm_wire_sub) $hxS))
    return
  if ty.isAppOfArity ``inSpan 3 then
    match ptrShape (ty.getArg! 0) with
    | .slotData b i (some _) =>
      let b ← Term.exprToSyntax b
      let i ← Term.exprToSyntax i
      if ← tryCloseAll g [
          ← `(tactic| exact in_dirtyData_small (b := $b) (i := $i) (by svm_wire_mem)
            (by svm_wire_nonDup) (by decide) $hxS),
          ← `(tactic| exact in_dirtyData_padded (b := $b) (i := $i) (by svm_wire_mem)
            (by svm_wire_nonDup) (by svm_wire_arith) $hxS)] then
        return
    | .slotData b i none =>
      let b ← Term.exprToSyntax b
      let i ← Term.exprToSyntax i
      if ← tryClose g (← `(tactic| exact in_dirtyData_base (b := $b) (i := $i) (by svm_wire_mem)
          (by svm_wire_nonDup) (by svm_wire_arith) $hxS)) then
        return
    | _ => pure ()
  if ← tryClose g (← `(tactic| (exfalso; svm_wire_arith))) then return
  throwError "svm_dirty_sub: cannot place{indentExpr ty}\ninside the dirty footprint"

private def conclHead? (e : Expr) : Option Name :=
  e.getForallBody.getAppFn.constName?

/-- Close `∀ x, P x → dirtyData b d x`, `P x → dirtyData b d x` or `∀ i ∈ d₁, i ∈ d₂`. -/
private def proveDirtySub (g : MVarId) : TacticM Unit := g.withContext do
  let t ← goalType g
  if conclHead? t == some ``Membership.mem then
    closeWith g (← `(tactic| svm_wire_sub))
    return
  if t.isForall then
    let n := if (← whnfR t.bindingDomain!).isConstOf ``UInt64 && t.bindingBody!.isForall then 2
      else 1
    let (fvs, g') ← g.introN n
    g'.withContext do dirtyCore g' (.fvar fvs.back!)
    return
  unless ← tryClose g (← `(tactic| with_reducible assumption)) do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let saved ← saveState
      try
        dirtyCore g d.toExpr
        return
      catch _ => saved.restore
    throwError "svm_dirty_sub: no footprint hypothesis fits the goal"

/-- Close `∀ x, P x → dirtyData b dirty x` and `dirtyData b d₁ x → dirtyData b d₂ x` goals,
    and list inclusions `∀ i ∈ d₁, i ∈ d₂`. `P` may be any `∨`-tree of `False`, dirty
    footprints over sublists, and data spans (`b.dataPtr i.val + off`) of dirty slots. -/
elab "svm_dirty_sub" : tactic => do
  proveDirtySub (← getMainGoal)
  replaceMainGoal []

/-! #### Frame-chain search -/

/-- A local frame `MemStackOr src dst W`. -/
private structure FrameEdge where
  src : Expr
  dst : Expr
  pf : Expr

private def frameEdgeOf? (h : Expr) : MetaM (Option FrameEdge) := do
  let ty := (← instantiateMVars (← inferType h)).consumeMData
  if ty.isAppOfArity ``LeanSVM.Verify.MemStackOr 3 then
    return some ⟨ty.getArg! 0, ty.getArg! 1, h⟩
  let conv? :=
    if ty.isAppOfArity ``memEqOutside 3 then
      if (ty.getArg! 2).isLambda then some ``CpiBufAuto.stackOnly_of_memEqOutside
      else some ``memStackOr_of_memEqOutside
    else if ty.isForall then some ``CpiBufAuto.stackOnly_of_forall
    else none
  let some conv := conv? | return none
  if conv == ``CpiBufAuto.stackOnly_of_forall then
    unless (← whnfR ty.bindingDomain!).isConstOf ``UInt64 do return none
  for conv in [conv, ``memStackOr_of_memEqOutside] do
    try
      let pf ← mkAppM conv #[h]
      let ty := (← instantiateMVars (← inferType pf)).consumeMData
      if ty.isAppOfArity ``LeanSVM.Verify.MemStackOr 3 && !ty.hasExprMVar then
        return some ⟨ty.getArg! 0, ty.getArg! 1, pf⟩
    catch _ => pure ()
  return none

private def collectEdges : MetaM (Array FrameEdge) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some e ← frameEdgeOf? d.toExpr then out := out.push e
  return out

private def sameState (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withNewMCtxDepth <| withReducible <| isDefEq a b

/-- Simple frame paths from `s` to `t`, shortest first; each step records its direction. -/
private def framePaths (edges : Array FrameEdge) (s t : Expr) :
    MetaM (Array (List (FrameEdge × Bool))) := do
  let mut out : Array (List (FrameEdge × Bool)) := #[]
  let mut queue : Array (Expr × List (FrameEdge × Bool) × List Expr) := #[(s, [], [s])]
  let mut idx := 0
  while idx < queue.size && idx < 512 && out.size < 24 do
    let (cur, path, seen) := queue[idx]!
    idx := idx + 1
    if path.length ≥ 8 then continue
    for e in edges do
      for fwd in [true, false] do
        let (a, b) := if fwd then (e.src, e.dst) else (e.dst, e.src)
        unless ← sameState a cur do continue
        if ← seen.anyM (sameState b) then continue
        let path' := path ++ [(e, fwd)]
        if ← sameState b t then
          out := out.push path'
        else
          queue := queue.push (b, path', b :: seen)
  return out

private def orientedFrame (e : FrameEdge) (fwd : Bool) : MetaM Expr :=
  if fwd then pure e.pf else mkAppM ``LeanSVM.Verify.WireAuto.MemStackOr.symm #[e.pf]

/-- `AccMemUnchanged a b p sz` across one frame edge. -/
private def unchangedStep (e : FrameEdge) (fwd : Bool) (p sz : Expr) : TacticM Expr := do
  let pf ← orientedFrame e fwd
  let hvTy ← mkAppM ``SpanValid #[p, sz]
  let hv ← mkFreshExprSyntheticOpaqueMVar hvTy
  proveValid hv.mvarId!
  let W := (← instantiateMVars (← inferType pf)).consumeMData.getArg! 2
  let av ← mkFreshExprSyntheticOpaqueMVar
    (← mkArrow hvTy (← mkAppM ``CpiBufAuto.Avoids #[p, sz, W]))
  let (_, avg) ← av.mvarId!.intro1
  proveAvoid avg
  mkAppM ``LeanSVM.Verify.MemStackOr.accMemUnchanged #[pf, hv, mkApp av hv]

/-- Close `AccMemUnchanged s s' p sz` by chaining local frames whose footprints avoid the span. -/
private def proveUnchanged (g : MVarId) : TacticM Unit := g.withContext do
  let ty ← goalType g
  unless ty.isAppOfArity ``LeanSVM.Verify.AccMemUnchanged 4 do
    throwError "svm_acc_read: expected an AccMemUnchanged goal, got{indentExpr ty}"
  let s := ty.getArg! 0
  let s' := ty.getArg! 1
  let p := ty.getArg! 2
  let sz := ty.getArg! 3
  if ← sameState s s' then
    g.assign (← mkAppM ``LeanSVM.Verify.AccMemUnchanged.refl #[s, p, sz])
    return
  if ← tryClose g (← `(tactic| with_reducible assumption)) then return
  for path in ← framePaths (← collectEdges) s s' do
    let saved ← saveState
    try
      let mut acc : Option Expr := none
      for (e, fwd) in path do
        let step ← unchangedStep e fwd p sz
        match acc with
        | none => acc := some step
        | some a => acc := some (← mkAppM ``LeanSVM.Verify.AccMemUnchanged.trans #[a, step])
      let some pf := acc | throwError "empty frame path"
      unless ← isDefEq (← inferType pf) ty do throwError "frame path mismatch"
      g.assign pf
      return
    catch _ => saved.restore
  throwError "svm_acc_read: no chain of local frames from{indentExpr s}\nto{indentExpr s'}\n\
    avoids the span at{indentExpr p}"

/-- From a stack-or-footprint hypothesis tree `hx`, close `x.toNat < STACK_MEM_HI.toNat ∨ W x`. -/
private partial def stackDirtyCore (g : MVarId) (hx : Expr) : TacticM Unit := g.withContext do
  let ty ← typeOf hx
  if ty.isConstOf ``False then
    closeWith g (← `(tactic| exact False.elim $(← Term.exprToSyntax hx)))
    return
  if ty.isAppOfArity ``Or 2 then
    for sg in ← g.cases hx.fvarId! do
      stackDirtyCore sg.mvarId sg.fields[0]!
    return
  let saved ← saveState
  try
    let [g'] ← runChecked g (← `(tactic| refine Or.inr ?_)) | throwError "svm_wire: unexpected goal"
    dirtyCore g' hx
  catch _ =>
    saved.restore
    closeWith g (← `(tactic| (refine Or.inl ?_; svm_wire_arith)))

/-- Widen the frame `pf : MemStackOr a b We` to `MemStackOr a b W`. -/
private def widenFrame (pf We W : Expr) : TacticM Expr := do
  let mkSub (stack : Bool) : MetaM Expr := withLocalDeclD `x (mkConst ``UInt64) fun x => do
    let tgt := (mkApp W x).headBeta
    let tgt ← if stack then mkAppM ``Or #[← mkAppM ``LT.lt #[← mkAppM ``UInt64.toNat #[x],
        ← mkAppM ``UInt64.toNat #[mkConst ``STACK_MEM_HI]], tgt] else pure tgt
    mkForallFVars #[x] (← mkArrow (mkApp We x).headBeta tgt)
  let sub ← mkFreshExprSyntheticOpaqueMVar (← mkSub false)
  let saved ← saveState
  try
    unless ← tryClose sub.mvarId! (← `(tactic| exact fun _ h => h)) do
      proveDirtySub sub.mvarId!
    mkAppM ``LeanSVM.Verify.MemStackOr.weaken #[sub, pf]
  catch _ =>
    saved.restore
    let sub ← mkFreshExprSyntheticOpaqueMVar (← mkSub true)
    let (fvs, g') ← sub.mvarId!.introN 2
    stackDirtyCore g' (.fvar fvs.back!)
    mkAppM ``LeanSVM.Verify.WireAuto.MemStackOr.weaken_stack #[sub, pf]

/-- Close `MemStackOr s s' W` by chaining local frames, widening each footprint into `W`. -/
private def proveFrame (g : MVarId) : TacticM Unit := g.withContext do
  let ty ← goalType g
  unless ty.isAppOfArity ``LeanSVM.Verify.MemStackOr 3 do
    throwError "svm_wire_commit: expected a MemStackOr goal, got{indentExpr ty}"
  let s := ty.getArg! 0
  let s' := ty.getArg! 1
  let W := ty.getArg! 2
  if ← sameState s s' then
    g.assign (← mkAppM ``LeanSVM.Verify.MemStackOr.refl #[s, W])
    return
  if ← tryClose g (← `(tactic| with_reducible assumption)) then return
  for path in ← framePaths (← collectEdges) s s' do
    let saved ← saveState
    try
      let mut acc : Option Expr := none
      for (e, fwd) in path do
        let pf ← orientedFrame e fwd
        let We := (← instantiateMVars (← inferType pf)).consumeMData.getArg! 2
        let step ← widenFrame pf We W
        match acc with
        | none => acc := some step
        | some a => acc := some (← mkAppM ``LeanSVM.Verify.MemStackOr.trans_same #[a, step])
      let some pf := acc | throwError "empty frame path"
      unless ← isDefEq (← inferType pf) ty do throwError "frame path mismatch"
      g.assign pf
      return
    catch _ => saved.restore
  throwError "svm_wire_commit: no chain of local frames from{indentExpr s}\nto{indentExpr s'}\n\
    fits inside{indentExpr W}"

/-! #### `svm_acc_read` -/

private def readTransfer? (lhs : Expr) : MetaM (Option Name) := do
  match lhs.getAppFn.constName? with
  | some ``SvmState.readU8 => return some ``readU8_of_unchanged
  | some ``SvmState.readU16 => return some ``readU16_of_unchanged
  | some ``SvmState.readU32 => return some ``readU32_of_unchanged
  | some ``SvmState.readU64 => return some ``readU64_of_unchanged
  | some ``readPubkey => return some ``readPubkey_of_unchanged
  | some ``TypedStructCodec.read => return some ``TypedStructCodec.read_local
  | some (.str ns "read") =>
    let name := ns ++ `read_eq_of_mem_agree
    return if (← getEnv).contains name then some name else none
  | _ => return none

private def derivedReaders : List Name :=
  [``accKey, ``accOwner, ``splBalance, ``splMint, ``splOwner, ``splState]

/-- Dispatch the side goals of a transfer lemma. -/
private def closeReadGoals (gs : List MVarId) : TacticM Unit := do
  for g in gs do
    if ← g.isAssigned then continue
    let ty ← goalType g
    if ty.isAppOf ``LeanSVM.Verify.AccMemUnchanged then proveUnchanged g
    else if ty.isAppOf ``SpanValid then proveValid g
    else throwError "svm_acc_read: unexpected side goal{indentExpr ty}"

private partial def accReadCore (fuel : Nat) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← goalType g
  if ty.isAppOf ``LeanSVM.Verify.AccMemUnchanged then
    proveUnchanged g
    replaceMainGoal []
    return
  if ty.isAppOf ``CpiBufAuto.HdrEq then
    closeReadGoals (← g.apply (← mkConstWithFreshMVarLevels ``CpiBufAuto.HdrEq.of_unchanged))
    replaceMainGoal []
    return
  let some (_, lhs, _) := ty.eq? | throwError "svm_acc_read: expected a read equality"
  if let some c := lhs.getAppFn.constName? then
    if derivedReaders.contains c && fuel > 0 then
      evalTactic (← `(tactic| unfold $(mkIdent c):ident))
      return ← accReadCore (fuel - 1)
  let some lem ← readTransfer? lhs | throwError "svm_acc_read: unsupported read{indentExpr lhs}"
  let saved ← saveState
  try
    closeReadGoals (← g.apply (← mkConstWithFreshMVarLevels lem))
    replaceMainGoal []
  catch ex =>
    saved.restore
    let g' ← g.applySymm
    try closeReadGoals (← g'.apply (← mkConstWithFreshMVarLevels lem)) catch _ => throw ex
    replaceMainGoal []

/-- Close `s'.readU8/U16/U32/U64 p = s.readU… p`, `readPubkey`, `accKey`, `accOwner`,
    `splBalance`, typed struct reads, `AccMemUnchanged` and `HdrEq` goals by chaining the local
    `MemStackOr` (or stack-only) frames between the two states. Each footprint must avoid the
    read span, using `inAccMem`/`SpanValid` facts, `spansDisjoint` facts or slot geometry. -/
elab "svm_acc_read" : tactic => accReadCore 4

/-! #### `svm_wire_commit` -/

/-- Close `∀ i ∈ dirty, WritableSlot b i`. -/
macro "svm_wire_writable" : tactic => `(tactic| first
  | assumption
  | (repeat' (first | refine writable_cons ?_ ?_ | exact writable_nil)
     all_goals first
       | assumption
       | (refine And.intro ?_ ?_ <;> first | svm_wire_nonDup | assumption | rfl)
       | (apply ‹∀ _ ∈ _, TxCommitFrame.WritableSlot _ _›; svm_wire_mem))
  | (intro i hi; apply ‹∀ _ ∈ _, TxCommitFrame.WritableSlot _ _›; svm_wire_mem))

/-- Close `CommitCoverage b dirty`. -/
macro "svm_wire_cover" : tactic => `(tactic| first
  | assumption
  | (apply CommitCoverage.mono (by assumption); svm_wire_sub)
  | exact commitCoverage_of_present (by assumption)
  | exact commitCoverage_of_writable_present (by assumption)
  | exact commitCoverage_of_readonly_or_mem (by assumption))

/-- Close `∀ v ∈ specs, v.slot ∈ dirty`. -/
macro "svm_wire_specs" : tactic => `(tactic| first
  | assumption
  | (intro v hv
     repeat' (first
       | (have h := List.mem_cons.mp hv; clear hv; rcases h with rfl | hv)
       | exact absurd hv List.not_mem_nil)
     all_goals first | svm_wire_mem | (dsimp only; svm_wire_mem)))

private def wireSide (g : MVarId) : TacticM Unit := do
  if ← g.isAssigned then return
  let ty ← goalType g
  if ty.isAppOfArity ``Eq 3 then
    closeWith g (← `(tactic| first | assumption | rfl))
  else if ty.isAppOf ``LeanSVM.Verify.MemStackOr then proveFrame g
  else if ty.isAppOf ``CommitCoverage then closeWith g (← `(tactic| svm_wire_cover))
  else if conclHead? ty == some ``TxCommitFrame.WritableSlot then
    closeWith g (← `(tactic| svm_wire_writable))
  else closeWith g (← `(tactic| svm_wire_specs))

/-- The pre-state: a local `s` with `s.mem = b.sPre.mem`, or `b.sPre` itself. -/
private def preStateFor (b : Expr) : MetaM Expr := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if let some (_, l, r) := t.eq? then
      if l.isAppOfArity ``SvmState.mem 1 && r.isAppOfArity ``SvmState.mem 1 then
        let r0 := r.getArg! 0
        if r0.isAppOf ``TxSlotBundle.sPre && r0.appArg! == b then return l.getArg! 0
  mkAppM ``TxSlotBundle.sPre #[b]

/-- Lift a data-only handler frame to the committed account database and discharge every
    side condition: `MultiSlotPost` (via `commit_dirty_and_clean`), `CleanAccounts ∧ readbacks`
    (via `lift_data_commit`), `DataFrame`, `CleanAccounts`, `CleanView`, or a dirty
    `MemStackOr` chain. The frame is found by chaining local `MemStackOr` hypotheses and
    widening their footprints with `svm_dirty_sub`. -/
elab "svm_wire_commit" : tactic => withMainContext do
  let ty ← goalType (← getMainGoal)
  let head := if ty.isAppOfArity ``And 2 then (ty.getArg! 0) else ty
  if ty.isAppOf ``LeanSVM.Verify.MemStackOr then
    proveFrame (← getMainGoal)
    replaceMainGoal []
    return
  let b := head.getArg! 6
  let sPre ← Term.exprToSyntax (← preStateFor b)
  let lemma ←
    if ty.isAppOf ``MultiSlotPost then
      `(tactic| refine commit_dirty_and_clean (sPre := $sPre) ?_ ?_ ?_ ?_ _ ?_)
    else if ty.isAppOf ``DataFrame then
      `(tactic| refine TxCommitFrame.of_memStackOr (sPre := $sPre) ?_ ?_ ?_
        (CommitCoverage.covers ?_))
    else if ty.isAppOf ``CleanAccounts then
      `(tactic| refine (commit_dirty_and_clean (sPre := $sPre) ?_ ?_ ?_ ?_ []
        (fun _ h => absurd h List.not_mem_nil)).clean)
    else if ty.isAppOf ``CleanView then
      `(tactic| refine (lift_data_open (sPre := $sPre) ?_ ?_ ?_).1)
    else if head.isAppOf ``CleanAccounts then
      `(tactic| refine FrameAuto.lift_data_commit (sPre := $sPre) ?_ ?_ ?_ ?_)
    else if head.isAppOf ``CleanView then
      `(tactic| refine lift_data_open (sPre := $sPre) ?_ ?_ ?_)
    else
      throwError "svm_wire_commit: unsupported goal{indentExpr ty}"
  evalTactic lemma
  for g in ← getGoals do
    wireSide g
  replaceMainGoal []

end Tactics

end LeanSVM.Verify.WireAuto

namespace LeanSVM.Verify.MemStackOr

export WireAuto.MemStackOr (to_dirty chain_dirty chain_dirty_mem stack_then then_stack)

end LeanSVM.Verify.MemStackOr

namespace LeanSVM.Verify.WireAuto

open LeanSVM TxCommitFrame FrameAuto

section SelfTests

open CpiBufAuto

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  {b : TxSlotBundle c metas signers ix progId n} {i j : Fin n}

private abbrev Hdr := FrameAuto.Examples.VaultHeader

private def hdrCodec : TypedStructCodec Hdr := svm_codec FrameAuto.Examples.VaultHeader

/-! `svm_dirty_sub` -/

private theorem selftest_dirty_spans (_hi : b.nonDup i = true) (_hj : b.nonDup j = true) :
    ∀ x, (inSpan (b.dataPtr i.val + 64) 8 x ∨ False) ∨ inSpan (b.dataPtr j.val) 32 x →
      dirtyData b [i, j] x := by
  svm_dirty_sub

private theorem selftest_dirty_lists {x : Ptr} : dirtyData b [j] x → dirtyData b [i, j] x := by
  svm_dirty_sub

private theorem selftest_dirty_incl : ∀ l ∈ [j, i], l ∈ [i, j] := by
  svm_dirty_sub

/-! `svm_wire_commit` -/

/-- A stack-only phase, a field write in slot `i`, then a phase dirtying `[j]`, widened to
    `[i, j]` with `MemStackOr.chain_dirty` and committed in one call. -/
private theorem selftest_multi_phase {s₀ s₁ s₂ s₃ : SvmState} (hPre : s₀.mem = b.sPre.mem)
    (hw : ∀ l ∈ [i, j], WritableSlot b l) (hCover : CommitCoverage b [i, j])
    (h₁ : MemStackOr s₀ s₁ (fun _ => False))
    (h₂ : MemStackOr s₁ s₂ (inSpan (b.dataPtr i.val + 64) 8))
    (h₃ : MemStackOr s₂ s₃ (dirtyData b [j])) :
    MultiSlotPost b [i, j] s₃ [] := by
  have h₁₂ : MemStackOr s₀ s₂ (dirtyData b [i, j]) :=
    h₁.chain_dirty h₂ (by svm_dirty_sub) (by svm_dirty_sub)
  svm_wire_commit

private theorem selftest_typed {s₀ s₁ : SvmState} (hPre : s₀.mem = b.sPre.mem)
    (hw : WritableSlot b i) (hCover : CommitCoverage b [i])
    (hFit : hdrCodec.size.toNat ≤ (b.acct i).data.size) {v : Hdr}
    (hv : hdrCodec.read s₁ (b.dataPtr i.val) = v)
    (h₁ : MemStackOr s₀ s₁ (inSpan (b.dataPtr i.val + 40) 8)) :
    hdrCodec.readBytes (postAcct b s₁ i).data = v ∧
      (postAcct b s₁ i).owner = (b.acct i).owner := by
  have h : MultiSlotPost b [i] s₁ [⟨i, _, hdrCodec, v, hFit, hv⟩] := by svm_wire_commit
  exact ⟨h.typed _ (List.mem_singleton_self _), h.owner i (List.mem_singleton_self _)⟩

private theorem selftest_lift {s₀ s₁ s₂ : SvmState} (hPre : s₀.mem = b.sPre.mem)
    (hw : ∀ l ∈ [i, j], WritableSlot b l) (hCover : CommitCoverage b [i, j])
    (h₁ : MemStackOr s₀ s₁ (dirtyData b [j]))
    (h₂ : MemStackOr s₁ s₂ (fun x => inSpan (b.dataPtr i.val) 16 x ∨ x.toNat < 64)) :
    CleanAccounts b [i, j] s₂ ∧ ∀ l ∈ [i, j], SlotReadback b s₂ l := by
  svm_wire_commit

private theorem selftest_open {s₀ s₁ : SvmState} (hPre : s₀.mem = b.sPre.mem)
    (hw : ∀ l ∈ [i], WritableSlot b l)
    (h₁ : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₁.mem x = s₀.mem x) : CleanView b [i] s₁ := by
  svm_wire_commit

private theorem selftest_present {s₁ : SvmState} (hw : WritableSlot b i)
    (hP : ∀ m ∈ metas, c.accts m.key ≠ none)
    (h₁ : MemStackOr b.sPre s₁ (inSpan (b.dataPtr i.val + 8) 8)) : DataFrame b [i] s₁ := by
  svm_wire_commit

/-! `svm_acc_read` -/

private theorem selftest_cpi_buf {s₀ s₁ s₂ : SvmState} {acc buf : Ptr}
    (hAcc : inAccMem acc 88) (hBuf : buf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h₁ : MemStackOr s₀ s₁ (inSpan buf 56))
    (h₂ : MemStackOr s₁ s₂ (inSpan (acc + ABI.accLamportsOffset) 8)) :
    accKey s₂ acc = accKey s₀ acc ∧
    s₂.readU64 (acc + ABI.accDataLenOffset) = s₀.readU64 (acc + ABI.accDataLenOffset) ∧
    s₀.readU8 (acc + ABI.accIsSignerOffset) = s₂.readU8 (acc + ABI.accIsSignerOffset) := by
  refine ⟨?_, ?_, ?_⟩ <;> svm_acc_read

private theorem selftest_slots {s s' : SvmState} (_hi : b.nonDup i = true)
    (_hj : b.nonDup j = true) (_hne : j ≠ i)
    (h : MemStackOr s s' (fun x =>
      dirtyData b [i] x ∨ inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x)) :
    accOwner s' (b.slotPtr j.val) = accOwner s (b.slotPtr j.val) ∧
    splBalance s' (b.slotPtr j.val) = splBalance s (b.slotPtr j.val) := by
  constructor <;> svm_acc_read

/-- Separation from an enclosing account-level `spansDisjoint` fact, as in handler layouts. -/
private theorem selftest_enclosing {s s' : SvmState} {a₀ a₁ : Ptr} (_h₀ : inAccMem a₀ 253)
    (_h₁ : inAccMem a₁ 253) (_hd : spansDisjoint a₀ 253 a₁ 253)
    (_h : MemStackOr s s' (inSpan (a₁ + ABI.accLamportsOffset) 8)) :
    s'.readU64 (AccountView.dataPtr a₀ + 64) = s.readU64 (AccountView.dataPtr a₀ + 64) ∧
    readPubkey s' (AccountView.ownerPtr a₀) = readPubkey s (AccountView.ownerPtr a₀) := by
  constructor <;> svm_acc_read

private theorem selftest_hdr {s s₁ s₂ : SvmState} {acc : Ptr} (_hAcc : inAccMem acc 88)
    (_h₁ : MemStackOr s s₁ (fun _ => False))
    (_h₂ : memEqOutside s₂.mem s₁.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    HdrEq s s₂ acc := by
  svm_acc_read

private theorem selftest_struct {s s' : SvmState} {base : Ptr} (_hv : inAccMem base 128)
    (_h : MemStackOr s s' (fun x => inSpan (base + 72) 8 x ∨ inSpan (base + 100) 4 x)) :
    Examples.VaultHeader.read s' base = Examples.VaultHeader.read s base ∧
      hdrCodec.read s base = hdrCodec.read s' base := by
  constructor <;> svm_acc_read

/-! Term-mode `CpiBufAuto` -/

private theorem selftest_account_info {s s₁ s₂ : SvmState} {info a₀ a₁ : Ptr} {u : Unit}
    (hStk : info.toNat + 56 ≤ STACK_MEM_HI.toNat) (h₀ : inAccMem a₀ 88) (h₁ : inAccMem a₁ 88)
    (hok : CPI.writeAccountInfo info a₀ s = .ok u s₁)
    (d : spansDisjoint (a₀ + ABI.accDataLenOffset) 8 (a₁ + ABI.accLamportsOffset) 8)
    (hw : MemStackOr s₁ s₂ (inSpan (a₁ + ABI.accLamportsOffset) 8)) :
    (∀ a ∈ [a₀, a₁], HdrEq s s₁ a) ∧
      s₂.readU64 (a₀ + ABI.accDataLenOffset) = s.readU64 (a₀ + ABI.accDataLenOffset) := by
  have hS := writeAccountInfo_stackOnly hStk hok
  refine ⟨stackOnly_preserves_hdrs hS (by simp [h₀, h₁]), ?_⟩
  rw [readU64_outside_writes hw (inAccMem_hdr_dataLen h₀) (Avoids.span d),
    stackOnly_preserves_readU64 hS (inAccMem_hdr_dataLen h₀)]

end SelfTests

end LeanSVM.Verify.WireAuto

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.WireAuto."

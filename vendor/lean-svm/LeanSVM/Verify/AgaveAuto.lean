import LeanSVM.Verify.TxForward
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Harness
import LeanSVM.Verify.CalleeLinkResolve

/-!
# Agave transaction proof automation

Connect certified serialized slots, CPI buffers, and successful handler runs to account lookups
and framed Agave traces. All commit and CPI conclusions refer to the existing runtime model.
-/

namespace LeanSVM.Verify.AgaveAuto

open LeanSVM
open LeanSVM.Verify.FrameAuto (WithinSlot slot_spanValid slots_disjoint CommitCoverage)
open LeanSVM.Verify.TxCommitFrame (SlotReadback WritableSlot dirtyData dirtyKeys)
open LeanSVM.Verify.WireAuto (DirtySlotSet MultiSlotPost SlotSpec postAcct)
open LeanSVM.Verify.WireAuto.CpiBufAuto (Avoids)
open LeanSVM.Verify.TxForward (FramedAgaveTrace)
open LeanSVM.Verify.SymExec (SymFrame)
open LeanSVM.Verify.Harness (readAccDataLen readAccDataBytes)

section Slots

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n}

/-- Validate serialization directly from account and packet size bounds. Duplicate metas are supported. -/
theorem validInput_of_sizes (count : metas.length ≤ MAX_TX_ACCOUNTS) (packet : ix.size ≤ PACKET_DATA_SIZE)
    (sizes : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    ValidSerializedInput (serializeTx c metas signers ix pid) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
  (TxBuilderAuto.agaveTxBounds_of_slot_sizes count packet sizes).valid_input pid

/-- Certify disjointness for a family of spans in distinct canonical slots. -/
theorem slotSpans_disjoint {base size : Fin n → UInt64}
    (canonical : ∀ i, b.nonDup i = true)
    (within : ∀ i, WithinSlot b i (base i) (size i)) :
    ∀ i j, i ≠ j → spansDisjoint (base i) (size i) (base j) (size j) :=
  fun i j ne => slots_disjoint (within i) (within j) ne (canonical i) (canonical j)

/-- A single dirty-slot frame preserves every fitting span in a clean canonical slot. -/
theorem cleanSlot_unchanged {s t : SvmState} {dirty : List (Fin n)} {i : Fin n} {p w : UInt64}
    (frame : MemStackOr s t (dirtyData b dirty)) (within : WithinSlot b i p w)
    (canonical : b.nonDup i = true) (clean : i ∉ dirty) : AccMemUnchanged s t p w :=
  frame.accMemUnchanged (slot_spanValid within canonical) (Avoids.clean_slot within canonical clean)

/-- Convert an actual database lookup into the corresponding defaulted account view. -/
theorem acctOrEmpty_eq_of_lookup {key : Pubkey} {a : ChainAcct} (lookup : c.accts key = some a) :
    c.acctOrEmpty key = a := by
  rw [Chain.acctOrEmpty, lookup]

/-- Decode the specific account returned by a committed database lookup. -/
theorem readStruct_of_lookup {s : SvmState} {i : Fin n} {a : ChainAcct} {α : Type}
    (slot : SlotReadback b s i) (lookup : (commitTx c metas signers s).accts (b.key i) = some a)
    (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes a.data = codec.read s (b.dataPtr i.val) := by
  rw [← acctOrEmpty_eq_of_lookup lookup]
  exact slot.readStruct codec fit

/-- With the original serialized length, harness and commit reads return the same bytes. -/
theorem readAccDataBytes_commit {s : SvmState} {i : Fin n} (slot : SlotReadback b s i)
    (len : (readAccDataLen s (b.slotPtr i.val)).toNat = (b.acct i).data.size) :
    readAccDataBytes s (b.slotPtr i.val) = (postAcct b s i).data := by
  rw [slot.data_eq]
  exact congrArg (readByteArray s (b.dataPtr i.val)) len

/-- Decode a struct via the harness's serialized account reader. -/
theorem readStruct_readAccDataBytes {s : SvmState} {i : Fin n} {α : Type}
    (slot : SlotReadback b s i) (len : (readAccDataLen s (b.slotPtr i.val)).toNat = (b.acct i).data.size)
    (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes (readAccDataBytes s (b.slotPtr i.val)) = codec.read s (b.dataPtr i.val) :=
  (congrArg codec.readBytes (readAccDataBytes_commit slot len)).trans (slot.readStruct codec fit)

/-- The post-state length needed for harness reads follows from a data-only frame. -/
theorem readAccDataLen_of_dataFrame {s : SvmState} {dirty : List (Fin n)} {i : Fin n}
    (frame : MemStackOr b.sPre s (dirtyData b dirty)) (canonical : b.nonDup i = true) :
    (readAccDataLen s (b.slotPtr i.val)).toNat = (b.acct i).data.size := by
  have hslot := b.slot_info canonical
  have hm := WireAuto.CpiBufAuto.inAccMem_slot canonical
  have hlen := (WireAuto.CpiBufAuto.HdrEq.of_unchanged (hm.mono (by change 88 ≤ _; omega))
    (b.hdr_unchanged_of_inDirtyDataSlots frame canonical)).dataLen
  change (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = _
  rw [hlen, hslot.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- Any observed function of a clean account is preserved, including its presence bit. -/
theorem commitLookup_preserved {s : SvmState} {dirty : List (Fin n)} {specs : List (SlotSpec b s)}
    {key : Pubkey} (post : MultiSlotPost b dirty s specs) (clean : key ∉ dirtyKeys b dirty)
    {α : Type} (observe : Option ChainAcct → α) :
    observe ((commitTx c metas signers s).accts key) = observe (c.accts key) :=
  congrArg observe (post.clean key clean)

/-- The footprint avoids owner, length and data bytes of every canonical slot outside the dirty keys. -/
def SlotsAvoid (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (dirty : Pubkey → Prop) (W : Ptr → Prop) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length),
    ((txAccSpecs c metas signers)[j]'(by rwa [txAccSpecs_length])).isDup = false →
    ¬ dirty (metas[j]'hj).key → ∀ x,
    inSlotHeaderOrData (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x → ¬ W x

theorem SlotsAvoid.mono {dirty : Pubkey → Prop} {W V : Ptr → Prop}
    (avoid : SlotsAvoid c metas signers dirty W) (sub : ∀ x, V x → W x) :
    SlotsAvoid c metas signers dirty V :=
  fun j hj nd clean x hx hw => avoid j hj nd clean x hx (sub x hw)

theorem SlotsAvoid.union {dirty : Pubkey → Prop} {W V : Ptr → Prop}
    (left : SlotsAvoid c metas signers dirty W) (right : SlotsAvoid c metas signers dirty V) :
    SlotsAvoid c metas signers dirty (fun x => W x ∨ V x) :=
  fun j hj nd clean x hx hw => hw.elim (left j hj nd clean x hx) (right j hj nd clean x hx)

theorem SlotsAvoid.of_dirtySlots {dirty : Pubkey → Prop} {slots : List Nat}
    (keys : ∀ i : Fin n, i.val ∈ slots → dirty (b.key i)) :
    SlotsAvoid c metas signers dirty (b.inDirtySlots slots) := by
  intro j hj nd clean x hx hw
  obtain ⟨i, hi, ndi, hxi⟩ := hw
  have ne : i.val ≠ j := by
    intro eq
    apply clean
    have hKey := keys i hi
    change dirty (metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)).key at hKey
    simpa only [eq] using hKey
  have info := serializeTx_slot_info c metas signers ix pid b.hB hj nd
  exact inSlotFull_disjoint_of_ne c metas signers ix pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) hj ne (b.hNonDup i ndi) nd
    (inSlotHeaderOrData_sub_inSlotFull info.2.1 hx) hxi

theorem SlotsAvoid.of_dirtyDataSlots {dirty : Pubkey → Prop} {slots : List Nat}
    (keys : ∀ i : Fin n, i.val ∈ slots → dirty (b.key i)) :
    SlotsAvoid c metas signers dirty (b.inDirtyDataSlots slots) :=
  (of_dirtySlots (b := b) keys).mono fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h

/-- Dirty-slot certificates use finite indices. Lift their keys directly into a commit footprint. -/
theorem SlotsAvoid.of_dirtyData {dirty : Pubkey → Prop} {slots : List (Fin n)}
    (keys : ∀ k ∈ dirtyKeys b slots, dirty k) : SlotsAvoid c metas signers dirty (dirtyData b slots) := by
  apply of_dirtyDataSlots
  intro i hi
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp hi
  cases Fin.ext eq
  exact keys _ (List.mem_map_of_mem hj)

/-- Owner, data and executable status are preserved for present clean keys. A writable key that
    was absent may be materialized with empty System-owned data. Lamports may change. -/
structure AccountFrame (c post : Chain) (dirty : Pubkey → Prop) : Prop where
  present : ∀ k a, ¬ dirty k → c.accts k = some a →
    ∃ a', post.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧ a'.executable = a.executable
  absent : ∀ k, ¬ dirty k → c.accts k = none → ∀ a', post.accts k = some a' →
    a'.owner = Pubkey.zero ∧ a'.data.size = 0

/-- Commit a handler frame with arbitrary byte writes and an explicit clean-slot avoidance proof. -/
theorem accountFrame_of_avoid {s t : SvmState} {dirty : Pubkey → Prop} {W : Ptr → Prop}
    (bounds : AgaveTxBounds c metas signers ix) (pre : s.mem = (serializeTx c metas signers ix pid).mem)
    (frame : MemStackOr s t W) (avoid : SlotsAvoid c metas signers dirty W) :
    AccountFrame c (commitTx c metas signers t) dirty := by
  have hMem (x : Ptr) (hx : ACC_MEM_LO.toNat ≤ x.toNat) (hn : ¬ W x) :
      t.mem x = (serializeTxWithCpi c metas signers ix pid defaultCpiHandler).mem x := by
    change t.mem x = (serializeTx c metas signers ix pid).mem x
    rw [← pre]
    exact frame x (fun h => h.elim (fun hs =>
      Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx) hs) hn)
  refine ⟨fun k a clean old => ?_, fun k clean missing a lookup => ?_⟩
  · apply commitTx_preserves_acct_outside_written_slots
      c metas signers ix pid defaultCpiHandler t W k a bounds old hMem
    intro j hj nd key x hx
    exact avoid j hj nd (key ▸ clean) x (by rwa [key, acctOrEmpty_eq_of_lookup old])
  · exact commitTx_preserves_universal_acct_pred
      (fun key a => c.accts key = none → ¬ dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h hNone hClean => h hNone hClean) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler t W bounds (fun _ _ old none => nomatch old.symm.trans none)
      hMem (fun _ j hj key nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (key ▸ hc) x (key ▸ hx) hw).elim)
      k a lookup missing clean

end Slots

/-- Close routine serialization, slot-disjointness, readback and commit frame obligations. -/
macro "svm_agave_close" : tactic =>
  `(tactic| first
    | assumption
    | solve
      | apply TxSlotBundle.validInput <;> assumption
      | apply TxSlotBundle.validInputWithCpi <;> assumption
      | apply AgaveTxBounds.valid_input <;> assumption
      | apply AgaveTxBounds.valid_input_withCpi <;> assumption
      | apply validInput_of_sizes <;> (first | assumption | decide)
      | apply slotSpans_disjoint <;> assumption
      | apply slots_disjoint <;> (first | assumption | decide)
      | apply cleanSlot_unchanged <;> (first | assumption | decide)
      | apply readStruct_of_lookup <;> assumption
      | apply readAccDataBytes_commit <;> assumption
      | apply readAccDataLen_of_dataFrame <;> assumption
      | apply SlotsAvoid.of_dirtyData <;> assumption
      | apply SlotsAvoid.of_dirtySlots <;> assumption
      | apply SlotsAvoid.of_dirtyDataSlots <;> assumption
      | apply readStruct_readAccDataBytes <;> assumption
      | apply TxForward.commitSlot_preserved <;> assumption
      | apply commitLookup_preserved <;> assumption
      | apply accountFrame_of_avoid <;> (first | assumption | rfl))

/-! ## CPI stack buffers and runtime privilege checks -/

namespace CpiFrame

open LeanSVM.Verify.WireAuto.CpiBufAuto

variable {s t u : SvmState} {W V : Ptr → Prop}

/-- Compose a stack-buffer preparation phase with its CPI or handler tail. -/
theorem prepend (prep : MemStackOr s t (fun _ => False)) (tail : MemStackOr t u W) :
    MemStackOr s u W :=
  (stackOnly_weaken W prep).trans_same tail

/-- Compose a CPI or handler prefix with a stack-only cleanup phase. -/
theorem append (head : MemStackOr s t W) (cleanup : MemStackOr t u (fun _ => False)) :
    MemStackOr s u W :=
  head.trans_same (stackOnly_weaken W cleanup)

/-- The syscall's runtime writeback filter provides an account-memory frame for any callee. -/
theorem invoke {ip ap al sp sl rc : UInt64} (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) :
    MemStackOr s t (SymExec.cpiWriteback s ip ap al sp sl) :=
  fun x hx => (sysInvokeSignedC_preserves_non_writable ip ap al sp sl s t rc run).2 x
    (Bool.eq_false_iff.mpr fun hw => hx (Or.inr hw))

/-- Keep a clean account span across stack preparation, CPI writeback, and a handler tail. -/
theorem preserve {p len : UInt64} {v : SvmState}
    (prep : MemStackOr s t (fun _ => False)) (call : MemStackOr t u W) (tail : MemStackOr u v V)
    (span : SpanValid p len) (safeCpi : Avoids p len W) (safeTail : Avoids p len V) :
    AccMemUnchanged s v p len :=
  ((prepend prep call).trans_union tail).accMemUnchanged span (safeCpi.or safeTail)

private theorem stackEnd : STACK_MEM_HI.toNat ≤ 2 ^ 64 := by decide

/-- Decode the meta just written, preserving the rest of account memory. -/
theorem writeMeta {p : Ptr} {a : AccountView} {w sg : UInt8}
    (bound : p.toNat + 16 ≤ STACK_MEM_HI.toNat) (run : CPI.writeMeta p a w sg s = .ok () t) :
    decodeCpiMetas t.mem p 1 = [⟨a.keyPtr, w != 0, sg != 0⟩] ∧ MemStackOr s t (fun _ => False) := by
  obtain ⟨_, _, _, _, key, writable, signer, _⟩ :=
    writeMeta_ok_spec p a w sg s t (Nat.le_trans bound stackEnd) run
  exact ⟨by simp only [decodeCpiMetas, memReadU64_eq_readU64, key, writable, signer],
    writeMeta_stackOnly bound run⟩

/-- Decode the info just written, preserving the rest of account memory. -/
theorem writeAccountInfo {p : Ptr} {a : AccountView}
    (bound : p.toNat + 56 ≤ STACK_MEM_HI.toNat) (run : CPI.writeAccountInfo p a s = .ok () t) :
    decodeCpiInfos t.mem p 1 =
      [⟨p, a.keyPtr, a + ABI.accLamportsOffset, readAccDataLen s a, a.dataPtr, a.ownerPtr,
        s.mem (a + ABI.accIsSignerOffset) != 0, s.mem (a + ABI.accIsWritableOffset) != 0⟩] ∧
      MemStackOr s t (fun _ => False) := by
  obtain ⟨_, _, _, _, key, lamports, len, data, owner, signer, writable, _⟩ :=
    writeAccountInfo_ok_spec p a s t (Nat.le_trans bound stackEnd) run
  exact ⟨by simp only [decodeCpiInfos, memReadU64_eq_readU64, key, lamports, len, data, owner,
      signer, writable, readAccDataLen],
    writeAccountInfo_stackOnly bound run⟩

/-- Frame a pair of ABI buffer writes as a single stack-only preparation phase. -/
theorem writeMetaInfo {mp ip : Ptr} {a : AccountView} {w sg : UInt8}
    (metaBound : mp.toNat + 16 ≤ STACK_MEM_HI.toNat) (infoBound : ip.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (run : (do CPI.writeMeta mp a w sg; CPI.writeAccountInfo ip a) s = .ok () t) :
    MemStackOr s t (fun _ => False) := by
  obtain ⟨⟨⟩, mid, metaRun, infoRun⟩ := (bind_ok_iff _ _ _ _ _).mp run
  exact (writeMeta_stackOnly metaBound metaRun).trans_same (writeAccountInfo_stackOnly infoBound infoRun)

end CpiFrame

/-- Recover the checked signer and writable guard from a successful CPI return code. -/
theorem invoke_privileges {s t : SvmState} {ip ap al sp sl : UInt64}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok 0 t) :
    cpiPrivilegesValid s.mem (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated) = true :=
  (sysInvokeSignedC_ok0_elim ip ap al sp sl s t run).2.2.1

/-- Discharge the runtime guard from a resolved table and per-meta writable and signer evidence.
    The signer evidence explicitly includes the runtime PDA check for a delegated signer. -/
theorem cpiPrivileges_of_resolved {mem : Ptr → UInt8} {inv : CpiInvocation}
    {infos : List CpiAccountInfo}
    (seedCount : inv.seedsLen ≤ MAX_CPI_SIGNERS) (seedPtr : inv.seedsLen ≠ 0 → inv.seedsPtr ≠ 0)
    (metaCount : inv.metasLen ≤ 255) (metaPtr : inv.metasLen ≠ 0 → inv.metasPtr ≠ 0)
    (resolved : resolveCpiInfos mem inv = some infos)
    (privileges : ∀ (i : Nat) (hm : i < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length)
      (hi : i < infos.length),
      (!((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isWritable || (infos[i]'hi).isWritable) =
        true ∧
      (!((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]'hm).isSigner || (infos[i]'hi).isSigner ||
        cpiSignedBySeeds mem inv.callerProgramId (infos[i]'hi).keyPtr inv.seedsPtr inv.seedsLen) = true) :
    cpiPrivilegesValid mem inv = true :=
  (cpiMetasResolveOk_eq_true_iff mem inv).mpr
    ⟨seedCount, seedPtr, metaCount, metaPtr, infos, resolved, privileges⟩

/-- Construct a successful invocation from the runtime's pointer, privilege, callee and growth checks. -/
theorem invoke_ok {s : SvmState} {ip ap al sp sl : UInt64} {proposed : Ptr → UInt8}
    (ixPtr : ip ≠ 0) (infosPtr : al ≠ 0 → ap ≠ 0) (infosLen : al ≤ 255)
    (priv : cpiPrivilegesValid s.mem (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated) = true)
    (callee : s.cpiHandler s.mem (decodeCpiInvocation s.mem ip ap al sp sl
      s.callerProgramId s.txDataAllocated) = (0, proposed))
    (budget : let inv := decodeCpiInvocation s.mem ip ap al sp sl s.callerProgramId s.txDataAllocated
      let used := s.txDataAllocated + cpiTotalDataIncrease s.mem proposed inv inv.infos
      s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, sysInvokeSignedC ip ap al sp sl s = .ok 0 t := by
  have infoGuard : (al != 0 && ap == 0) = false := by
    by_cases len : al = 0
    · simp [len]
    · simp [len, infosPtr len]
  have notTooMany : ¬ al > 255 := UInt64.not_lt.mpr infosLen
  have notWrap := UInt64.not_lt.mpr budget.1
  have notOver := UInt64.not_lt.mpr budget.2
  unfold sysInvokeSignedC
  simp only [beq_eq_false_iff_ne.mpr ixPtr, infoGuard, notTooMany, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, priv, Bool.not_true, callee, bne_self_eq_false, notWrap, notOver]
  exact ⟨_, rfl⟩

/-- Close buffer writes and frames using local run equations, stack bounds, and privilege evidence. -/
macro "svm_cpi_close" : tactic =>
  `(tactic| first
    | assumption
    | solve
      | apply CpiFrame.writeMeta <;> (first | assumption | omega)
      | apply CpiFrame.writeAccountInfo <;> (first | assumption | omega)
      | apply CpiFrame.writeMetaInfo <;> (first | assumption | omega)
      | apply WireAuto.CpiBufAuto.writeMeta_stackOnly <;> (first | assumption | omega)
      | apply WireAuto.CpiBufAuto.writeAccountInfo_stackOnly <;> (first | assumption | omega)
      | apply WireAuto.CpiBufAuto.writeInstruction_stackOnly <;> (first | assumption | omega)
      | apply CpiFrame.invoke <;> assumption
      | apply CpiFrame.preserve <;> assumption
      | apply invoke_privileges <;> assumption
      | apply cpiPrivileges_of_resolved <;> (first | assumption | omega)
      | apply invoke_ok <;> (first | assumption | omega |
          (apply cpiPrivileges_of_resolved <;> (first | assumption | omega)))
    | svm_frame_close)

/-! ## Framed Agave trace composition -/

namespace FramedAgaveTrace

variable {pid : Pubkey} {prog : SvmProgram} {offCurve : IsOffCurvePda}
  {progPda allowed inbound keep : Pubkey → Prop} {guard : ByteArray → Prop}
  {c₀ c t : Chain} {sg : List Pubkey}

local notation "Trace" => TxForward.FramedAgaveTrace pid prog offCurve progPda allowed inbound guard keep
local notation "Step" => ProgramAgaveStep pid prog offCurve progPda allowed inbound guard

/-- Append any real Agave step with a verified frame on the protected keys. -/
theorem snoc (prev : Trace c₀ c) (step : Step c t sg)
    (frame : ∀ k, keep k → t.accts k = c.accts k) : Trace c₀ t :=
  ⟨prev.trace.step step, fun k hk => (frame k hk).trans (prev.lookup k hk)⟩

theorem single (step : Step c t sg) (frame : ∀ k, keep k → t.accts k = c.accts k) : Trace c t :=
  snoc (TxForward.FramedAgaveTrace.refl c) step frame

/-- Append a commit with a data-only handler frame and coverage for absent writable keys. -/
theorem commit_mem {metas : List TxAccMeta} {ix : ByteArray} {n : Nat}
    {b : TxSlotBundle c metas sg ix pid n} {s : SvmState} (prev : Trace c₀ c)
    (step : Step c (commitTx c metas sg s) sg) (dirty : DirtySlotSet b)
    (frame : MemStackOr b.sPre s (dirtyData b dirty.slots))
    (clean : ∀ k, keep k → k ∉ dirtyKeys b dirty.slots) :
    Trace c₀ (commitTx c metas sg s) :=
  prev.commit step (dirty.commit rfl frame [] (fun _ h => (List.not_mem_nil h).elim)) clean

/-- Transport an arbitrary predicate on protected lookups across the entire trace. -/
theorem preserves (trace : Trace c t) (Inv : Pubkey → Option ChainAcct → Prop)
    (initial : ∀ k, keep k → Inv k (c.accts k)) : ∀ k, keep k → Inv k (t.accts k) :=
  fun k hk => (trace.lookup k hk).symm ▸ initial k hk

end FramedAgaveTrace

/-- Close one framed trace step, given its successful Agave transition and account frame. -/
macro "svm_agave_step" : tactic =>
  `(tactic| first
    | assumption
    | solve
      | apply FramedAgaveTrace.commit_mem <;> assumption
      | apply FramedAgaveTrace.snoc <;> assumption
      | apply FramedAgaveTrace.single <;> assumption
      | apply TxForward.FramedAgaveTrace.refl)

/-- Compose an ordered list of framed Agave steps or trace segments. -/
macro "svm_agave_step" "[" segments:term,+ "]" : tactic => do
  let segments := segments.getElems
  let mut proof := segments[0]!
  for next in segments.toList.drop 1 do
    proof ← `(TxForward.FramedAgaveTrace.trans $proof $next)
  `(tactic| exact $proof)

/-! ## Standard symbolic execution rules -/

attribute [svm_symexec_rule]
  SymExec.step_loadU8 SymExec.step_loadU16 SymExec.step_loadU32 SymExec.step_loadU64
  SymExec.step_dataLen SymExec.step_lamports SymExec.step_isSigner SymExec.step_isWritable
  SymExec.step_isExecutable SymExec.step_pubkeyEq SymExec.step_require
  SymExec.step_checkSigner SymExec.step_checkWritable SymExec.step_checkOwned
  SymExec.step_requireKeyEq SymExec.step_requireKeyNe
  SymExec.step_sysGetClock SymExec.step_sysInvokeSignedC SymExec.step_mulDiv64 SymExec.step_mulDiv64Ceil
  PeelFrameAuto.bind_readDataU8_ok PeelFrameAuto.bind_readDataU32_ok PeelFrameAuto.bind_readDataU64_ok

section Rules

variable {β : Type} {r : β} {s t : SvmState}

@[svm_symexec_rule]
theorem step_requireSigner {a : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    (run : (LeanSVM.requireSigner a err >>= f) s = .ok r t) :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r t :=
  SymExec.step_checkSigner run

@[svm_symexec_rule]
theorem step_requireWritable {a : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    (run : (LeanSVM.requireWritable a err >>= f) s = .ok r t) :
    s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ f () s = .ok r t :=
  SymExec.step_checkWritable run

@[svm_symexec_rule]
theorem step_getClockSlot {f : UInt64 → SolanaM β} (room : 41 ≤ s.stackSp.toNat)
    (run : (getClockSlot >>= f) s = .ok r t) :
    ∃ u, getClockSlot s = .ok s.slot u ∧ SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  obtain ⟨value, u, clock, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have sub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by rw [h40]; omega)
  have nonzero : s.stackSp - 40 ≠ 0 := by
    intro eq
    rw [eq] at sub
    change 0 = _ at sub
    omega
  obtain ⟨rfl, slot, sp, mem⟩ := DoStep.do_getClockSlot_ok (by omega) nonzero clock
  have spNat : u.stackSp.toNat = s.stackSp.toNat - 40 := by rw [sp, sub]
  have le : u.stackSp.toNat ≤ s.stackSp.toNat := by omega
  refine ⟨u, clock, ⟨fun x hx => mem x (fun h => hx (Or.inl ?_)), le, slot⟩, ⟨by omega, le⟩, next⟩
  unfold inSpan at h
  omega

@[svm_symexec_rule]
theorem step_writeMeta {p : Ptr} {a : AccountView} {w sg : UInt8} {f : Unit → SolanaM β}
    (bound : p.toNat + 16 ≤ 2 ^ 64) (run : (CPI.writeMeta p a w sg >>= f) s = .ok r t) :
    ∃ u, CPI.writeMeta p a w sg s = .ok () u ∧
      SymFrame (inSpanNat p 16) s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨sp, _, _, _, _, _, _, outside⟩ := writeMeta_ok_spec p a w sg s u bound hu
  refine ⟨u, hu, ⟨fun x hx => outside x (fun h => hx (Or.inr ?_)), Nat.le_of_eq (congrArg UInt64.toNat sp),
    ?_⟩, next⟩
  · unfold inSpanNat at *
    omega
  · unfold CPI.writeMeta at hu
    cases hu
    rfl

@[svm_symexec_rule]
theorem step_writeAccountInfo {p : Ptr} {a : AccountView} {f : Unit → SolanaM β}
    (bound : p.toNat + 56 ≤ 2 ^ 64) (run : (CPI.writeAccountInfo p a >>= f) s = .ok r t) :
    ∃ u, CPI.writeAccountInfo p a s = .ok () u ∧
      SymFrame (inSpanNat p 56) s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨sp, _, _, _, _, _, _, _, _, _, _, outside⟩ := writeAccountInfo_ok_spec p a s u bound hu
  refine ⟨u, hu, ⟨fun x hx => outside x (fun h => hx (Or.inr ?_)), Nat.le_of_eq (congrArg UInt64.toNat sp),
    ?_⟩, next⟩
  · unfold inSpanNat at *
    omega
  · unfold CPI.writeAccountInfo at hu
    cases hu
    rfl

/-- Serialized geometry used by the classic SPL Token summaries, for either authority mode. -/
structure TransferContext (s : SvmState) (token src mint dst authority : AccountView) : Prop where
  tokenLo : ACC_MEM_LO.toNat ≤ token.toNat
  tokenEnd : token.toNat + 88 < 2 ^ 64
  tokenId : accKey s token = splTokenProgId
  srcLo : ACC_MEM_LO.toNat ≤ src.toNat
  srcEnd : src.toNat + 88 + (readAccDataLen s src).toNat + 10240 < 2 ^ 64
  dstLo : ACC_MEM_LO.toNat ≤ dst.toNat
  dstEnd : dst.toNat + 88 + (readAccDataLen s dst).toNat + 10240 < 2 ^ 64
  mintLo : ACC_MEM_LO.toNat ≤ mint.toNat
  mintEnd : mint.toNat + 170 < 2 ^ 64
  authorityLo : ACC_MEM_LO.toNat ≤ authority.toNat
  authorityEnd : authority.toNat + 88 < 2 ^ 64
  distinct : accKey s src ≠ accKey s dst
  disjoint : spansDisjoint src 253 dst 253

/-- Build the SPL context at any handler phase that has changed only stack and account data. -/
theorem TransferContext.of_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n}
    {dirty : List (Fin n)} (slots : TxCommitFrame.TransferSlots b)
    (frame : MemStackOr b.sPre s (dirtyData b dirty)) :
    TransferContext s (b.slotPtr slots.token.val) (b.slotPtr slots.source.val) (b.slotPtr slots.mint.val)
      (b.slotPtr slots.destination.val) (b.slotPtr slots.authority.val) := by
  have bounds (i : Fin n) (nd : b.nonDup i = true) := (b.slot_info nd).2.1
  have lower (i : Fin n) (nd : b.nonDup i = true) := (b.slot_info nd).1
  have key (i : Fin n) (nd : b.nonDup i = true) :=
    (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1
  have realloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have width (i : Fin n) : (253 : UInt64).toNat ≤ FrameAuto.slotSize b i := by
    change 253 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
    omega
  refine ⟨lower _ slots.token_nonDup, ?_, (key _ slots.token_nonDup).trans slots.token_key,
    lower _ slots.source_nonDup, ?_, lower _ slots.destination_nonDup, ?_,
    lower _ slots.mint_nonDup, ?_, lower _ slots.authority_nonDup, ?_, ?_, ?_⟩
  · have := bounds _ slots.token_nonDup
    omega
  · rw [readAccDataLen_of_dataFrame frame slots.source_nonDup, ← realloc]
    exact bounds _ slots.source_nonDup
  · rw [readAccDataLen_of_dataFrame frame slots.destination_nonDup, ← realloc]
    exact bounds _ slots.destination_nonDup
  · have := bounds _ slots.mint_nonDup
    omega
  · have := bounds _ slots.authority_nonDup
    omega
  · rw [key _ slots.source_nonDup, key _ slots.destination_nonDup]
    exact b.key_ne slots.source_ne_destination slots.source_nonDup slots.destination_nonDup
  · exact slots_disjoint (FrameAuto.slot_base_span (width _)) (FrameAuto.slot_base_span (width _))
      slots.source_ne_destination slots.source_nonDup slots.destination_nonDup

/-- The account-memory footprint of the classic transfer summary, including lamport writeback. -/
def transferWrites (src dst : AccountView) (x : Ptr) : Prop :=
  x.toNat < ACC_MEM_LO.toNat ∨ SplTokenSpecs.SplTransferFootprintGen src dst x

private theorem transferFrame {u : SvmState} {src dst : AccountView} {spent : UInt64}
    (room : spent.toNat ≤ s.stackSp.toNat) (sp : u.stackSp = s.stackSp - spent) (slot : u.slot = s.slot)
    (mem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTokenSpecs.SplTransferFootprintGen src dst x →
      u.mem x = s.mem x) : SymFrame (transferWrites src dst) s u ∧ MathSpecs.StackStep s u spent.toNat := by
  have hsp : u.stackSp.toNat = s.stackSp.toNat - spent.toNat := by
    rw [sp, u64_sub_toNat_noWrap room]
  have le : u.stackSp.toNat ≤ s.stackSp.toNat := hsp ▸ Nat.sub_le _ _
  refine ⟨⟨fun x hx => mem x ?_ ?_, le, slot⟩, ⟨Nat.le_of_eq hsp.symm, le⟩⟩
  · exact Nat.le_of_not_lt (fun h => hx (Or.inr (Or.inl h)))
  · exact fun h => hx (Or.inr (Or.inr h))

/-- Keep the balance equations, caller privileges, and bounded frame of a classic unsigned transfer. -/
@[svm_symexec_rule]
theorem step_tokenTransferChecked {token src mint dst authority : AccountView}
    {amt : UInt64} {decimals : UInt8} {f : Unit → SolanaM β}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (ctx : TransferContext s token src mint dst authority)
    (run : (CPI.tokenTransferChecked token src mint dst authority amt decimals >>= f) s = .ok r t) :
    ∃ u, CPI.tokenTransferChecked token src mint dst authority amt decimals s = .ok () u ∧
      amt.toNat ≤ (splBalance s src).toNat ∧ (splBalance s dst).toNat + amt.toNat < 2 ^ 64 ∧
      splBalance u src = splBalance s src - amt ∧ splBalance u dst = splBalance s dst + amt ∧
      s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
      s.mem (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      SymFrame (transferWrites src dst) s u ∧ MathSpecs.StackStep s u 376 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨sp, _, _, slot, debit, credit, source, dest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    srcWrite, dstWrite, signer, mem, _⟩ :=
    SplTokenSpecs.tokenTransferChecked_general_ok policy rfl room.1 room.2 ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd ctx.distinct ctx.disjoint hu
  obtain ⟨frame, stack⟩ := transferFrame (spent := 376) room.1 sp slot mem
  exact ⟨u, hu, debit, credit, source, dest, srcWrite, dstWrite, signer, frame, stack, next⟩

/-- Keep the balance equations, writable privileges, and the PDA derivation if the caller did
    not sign for the authority. -/
@[svm_symexec_rule]
theorem step_tokenTransferCheckedSigned {token src mint dst authority : AccountView}
    {amt : UInt64} {decimals bump : UInt8} {tag : UInt32} {seed : Ptr} {f : Unit → SolanaM β}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 449) (ctx : TransferContext s token src mint dst authority)
    (seedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (seedEnd : seed.toNat + 32 < 2 ^ 64)
    (run : (CPI.tokenTransferCheckedSigned token src mint dst authority amt decimals tag seed bump >>= f) s =
      .ok r t) :
    ∃ u, CPI.tokenTransferCheckedSigned token src mint dst authority amt decimals tag seed bump s = .ok () u ∧
      amt.toNat ≤ (splBalance s src).toNat ∧ (splBalance s dst).toNat + amt.toNat < 2 ^ 64 ∧
      splBalance u src = splBalance s src - amt ∧ splBalance u dst = splBalance s dst + amt ∧
      s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
      (s.mem (authority + ABI.accIsSignerOffset) = 0 →
        pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
          pubkeyToBytes (accKey s authority)) ∧
      SymFrame (transferWrites src dst) s u ∧ MathSpecs.StackStep s u 448 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨sp, _, _, slot, debit, credit, source, dest, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    srcWrite, dstWrite, signer, mem, _⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_ok policy rfl room.1 room.2 ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd seedLo seedEnd ctx.distinct ctx.disjoint hu
  obtain ⟨frame, stack⟩ := transferFrame (spent := 448) (Nat.le_trans (by decide : 448 ≤ 449) room.1) sp slot mem
  exact ⟨u, hu, debit, credit, source, dest, srcWrite, dstWrite, signer, frame, stack, next⟩

end Rules

namespace SelfTest

open Lean Elab Tactic in
local elab "check_agave_budget" name:str tac:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic tac
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 10000 * 1000 then
    throwError "{name.getString} used {used / 1000} heartbeats (limit: 10000)"
  logInfo m!"{name.getString}: {used / 1000} heartbeats"

private theorem sixAccountReadback
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c metas signers ix pid 6) (s : SvmState)
    (frame : MemStackOr b.sPre s (dirtyData b (List.finRange 6)))
    (coverage : CommitCoverage b (List.finRange 6)) (writable : ∀ i, WritableSlot b i)
    (α : Fin 6 → Type) (codec : ∀ i, TypedStructCodec (α i))
    (fit : ∀ i, (codec i).size.toNat ≤ (b.acct i).data.size) :
    ∀ i, (commitTx c metas signers s).accts (b.key i) = some (postAcct b s i) ∧
      (codec i).readBytes (postAcct b s i).data = (codec i).read s (b.dataPtr i.val) ∧
      (codec i).readBytes (readAccDataBytes s (b.slotPtr i.val)) = (codec i).read s (b.dataPtr i.val) := by
  check_agave_budget "six-account commit readback"
    have post := WireAuto.commit_dirty_and_clean rfl frame (fun i _ => writable i) coverage [] (by simp)
    intro i
    have slot := post.readback i (List.mem_finRange i)
    have len := readAccDataLen_of_dataFrame frame (writable i).1
    exact ⟨slot.lookup, slot.readStruct (codec i) (fit i), readStruct_readAccDataBytes slot len (codec i) (fit i)⟩

private theorem cpiStackBuffer {s beforeCall afterCall : SvmState} {mp ip : Ptr} {a : AccountView}
    {ix infos count seeds groups : UInt64}
    (metaBound : mp.toNat + 16 ≤ STACK_MEM_HI.toNat) (infoBound : ip.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (setup : (do CPI.writeMeta mp a 1 0; CPI.writeAccountInfo ip a) s = .ok () beforeCall)
    (run : sysInvokeSignedC ix infos count seeds groups beforeCall = .ok 0 afterCall)
    {p len : UInt64} (span : SpanValid p len)
    (safe : Avoids p len (SymExec.cpiWriteback beforeCall ix infos count seeds groups)) :
    AccMemUnchanged s afterCall p len := by
  check_agave_budget "CPI stack buffer and writeback"
    have prep : MemStackOr s beforeCall (fun _ => False) := by svm_cpi_close
    have call : MemStackOr beforeCall afterCall (SymExec.cpiWriteback beforeCall ix infos count seeds groups) :=
      by svm_cpi_close
    exact (CpiFrame.prepend prep call).accMemUnchanged span safe

private theorem sdkHandler {a : AccountView} {pid p : Ptr} {s t : SvmState} {out : Bool}
    (run : (do
      LeanSVM.requireSigner a
      LeanSVM.requireWritable a
      checkOwned a pid 8
      let tag ← AccountView.readDataU64 a 0
      SolanaM.require (tag == 2) Err.invalidAccountData
      pubkeyEq p pid) s = .ok out t) :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s a = readPubkey s pid ∧ s.readU64 (a + ABI.accDataLenOffset) = 8 ∧
      out = decide (readPubkey s p = readPubkey s pid) ∧ t = s := by
  svm_symexec run
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩

private theorem splHandler {s t : SvmState} {token src mint dst authority : AccountView}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (ctx : TransferContext s token src mint dst authority)
    (run : (do
      CPI.tokenTransferChecked token src mint dst authority 5 6
      log64 0 0 0 0 0) s = .ok () t) :
    SymFrame (transferWrites src dst) s t ∧ s.mem (authority + ABI.accIsSignerOffset) ≠ 0 := by
  svm_symexec run
  exact ⟨by svm_frame_close, by assumption⟩

private theorem signedHandler {s t : SvmState} {token src mint dst authority : AccountView}
    {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 449) (ctx : TransferContext s token src mint dst authority)
    (seedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (seedEnd : seed.toNat + 32 < 2 ^ 64)
    (run : CPI.tokenTransferCheckedSigned token src mint dst authority 5 6 tag seed bump s = .ok () t) :
    splBalance t dst = splBalance s dst + 5 ∧
      (s.mem (authority + ABI.accIsSignerOffset) = 0 →
        pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
          pubkeyToBytes (accKey s authority)) := by
  svm_symexec run
  exact ⟨by assumption, by assumption⟩

private theorem closeAccountFrame {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} {W : Ptr → Prop} {dirty : Pubkey → Prop}
    (bounds : AgaveTxBounds c metas signers ix)
    (frame : MemStackOr (serializeTx c metas signers ix pid) s W)
    (avoids : SlotsAvoid c metas signers dirty W) : AccountFrame c (commitTx c metas signers s) dirty := by
  svm_agave_close

private abbrev key (v : UInt64) : Pubkey := ⟨v, 0, 0, 0⟩
private abbrev pid := key 7
private abbrev metas : List TxAccMeta := [⟨key 1, true⟩]
private abbrev ix := ByteArray.empty

private def handler (input : Ptr) : SolanaM Unit :=
  rawStoreU8 (AccountView.dataPtr (Input.firstAccount input)) 7

private def stateAfter (c : Chain) : SvmState :=
  (serializeTx c metas [] ix pid).writeU8
    (AccountView.dataPtr (Input.firstAccount ACC_MEM_LO)) 7

private def next (c : Chain) : Chain := commitTx c metas [] (stateAfter c)

private abbrev Trace :=
  TxForward.FramedAgaveTrace pid handler (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => True) (· ≠ key 1)

private def genesis : Chain where
  accts k := if k = key 1 then some { emptyChainAcct (key 1) with data := ⟨#[0]⟩ } else none
  keysConsistent := by
    intro k a h
    split at h
    · rename_i eq
      cases h
      exact eq.symm
    · cases h

private abbrev OneByte (c : Chain) : Prop := (c.acctOrEmpty (key 1)).data.size = 1

private theorem transaction {c : Chain} (size : OneByte c) : Trace c (next c) ∧ OneByte (next c) := by
  let b : TxSlotBundle c metas [] ix pid 1 := TxBuilderAuto.mkBundle
    (by decide) (by decide) (by decide) (by
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      change (c.acctOrEmpty (key 1)).data.size ≤ MAX_PERMITTED_DATA_LENGTH
      rw [size]
      decide)
  let d : DirtySlotSet b :=
    ⟨List.finRange 1, fun i _ => by
      have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      subst i
      exact ⟨rfl, rfl⟩,
      WireAuto.commitCoverage_of_slots (by decide) (fun i => Or.inr (Or.inr (List.mem_finRange i)))⟩
  have hFrame : MemStackOr b.sPre (stateAfter c) (dirtyData b d.slots) := by
    intro x hx
    apply SymExec.mem_writeU8_of_not_wspan _ _
    intro h
    apply hx
    right
    have hp : AccountView.dataPtr (Input.firstAccount ACC_MEM_LO) = b.dataPtr 0 :=
      congrArg AccountView.dataPtr b.firstAcc_eq
    have hsize : (b.acct 0).data.size = 1 := size
    have hv := (b.slot_spanValid (i := (0 : Fin 1)) rfl).1.2
    rw [hsize] at hv
    have noWrap : (b.dataPtr 0).toNat + 1 ≤ 2 ^ 64 := Nat.le_of_lt hv
    rw [hp, SymExec.WSpan.iff_inSpanNat noWrap] at h
    refine ⟨0, List.mem_map_of_mem (List.mem_finRange 0), rfl, h.1, ?_⟩
    change x.toNat < (b.dataPtr 0).toNat + ((b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat)
    rw [hsize]
    exact Nat.lt_of_lt_of_le h.2 (by omega)
  have step := TxCommitFrame.AgaveConstructiveStep.target_of_ok (prog := handler) b
    (isOffCurve := fun _ => False) (isProgPda := fun _ => False) (allowedSigners := fun _ => False)
    (allowedInboundPdas := fun _ => False) (matcherIxGuard := fun _ => True) (by simp)
    (show handler ACC_MEM_LO b.sPre = .ok () (stateAfter c) from rfl)
  have clean (k : Pubkey) (hk : k ≠ key 1) : k ∉ dirtyKeys b d.slots := by
    change k ∉ [key 1]
    simpa using hk
  have slot := (d.commit rfl hFrame [] (by simp)).readback 0 (List.mem_finRange 0)
  have start : Trace c c := TxForward.FramedAgaveTrace.refl c
  exact ⟨by svm_agave_step, slot.data_size_eq.trans size⟩

private theorem tenTransactions : Trace genesis (next (next (next (next (next
    (next (next (next (next (next genesis)))))))))) := by
  check_agave_budget "ten Agave transactions"
    obtain ⟨t₁, s₁⟩ := transaction (show OneByte genesis from rfl)
    obtain ⟨t₂, s₂⟩ := transaction s₁
    obtain ⟨t₃, s₃⟩ := transaction s₂
    obtain ⟨t₄, s₄⟩ := transaction s₃
    obtain ⟨t₅, s₅⟩ := transaction s₄
    obtain ⟨t₆, s₆⟩ := transaction s₅
    obtain ⟨t₇, s₇⟩ := transaction s₆
    obtain ⟨t₈, s₈⟩ := transaction s₇
    obtain ⟨t₉, s₉⟩ := transaction s₈
    obtain ⟨t₁₀, _⟩ := transaction s₉
    svm_agave_step [t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀]

end SelfTest

#eval Hygiene.auditNamespace "LeanSVM.Verify.AgaveAuto."

end LeanSVM.Verify.AgaveAuto

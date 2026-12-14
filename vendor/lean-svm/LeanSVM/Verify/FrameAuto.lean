import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.Hygiene

/-! Commit coverage, serialized slot geometry, and tactics for account-memory frames. -/

namespace LeanSVM.Verify.FrameAuto

open LeanSVM TxCommitFrame

section Commit

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}

namespace CommitCoverage

/-- The canonical bundle covers the full transaction and uses the actual duplicate markers. -/
def fullBundle (hB : AgaveTxBounds c metas signers ix) :
    TxSlotBundle c metas signers ix progId metas.length :=
  mkCanonBundle hB (Nat.le_refl _)

theorem full_nonDup (hB : AgaveTxBounds c metas signers ix) (i : Fin metas.length) :
    (fullBundle (progId := progId) hB).nonDup i = true ↔
      ((txAccSpecs c metas signers)[i.val]'(by rw [txAccSpecs_length]; exact i.isLt)).isDup =
        false := by
  simp [fullBundle, mkCanonBundle]

/-- Canonical slots for absent accounts that `commitTx` will materialize. Writability
    includes privileges merged from duplicate metas. -/
def materialized (hB : AgaveTxBounds c metas signers ix) : List (Fin metas.length) :=
  let b := fullBundle (progId := progId) hB
  (List.finRange metas.length).filter fun i =>
    b.nonDup i && metaIsWritable metas (b.key i) && (c.accts (b.key i)).isNone

theorem materialized_facts (hB : AgaveTxBounds c metas signers ix) {i : Fin metas.length} :
    i ∈ materialized (progId := progId) hB ↔
      WritableSlot (fullBundle (progId := progId) hB) i ∧
        c.accts ((fullBundle (progId := progId) hB).key i) = none := by
  simp [materialized, WritableSlot, Bool.and_eq_true]

end CommitCoverage

variable {b : TxSlotBundle c metas signers ix progId n} {dirty : List (Fin n)}
  {sPre sPost : SvmState}

/-- The declared dirty keys cover the canonical materializations, even with a prefix bundle. -/
def CommitCoverage (b : TxSlotBundle c metas signers ix progId n) (dirty : List (Fin n)) : Prop :=
  ∀ key ∈ dirtyKeys (CommitCoverage.fullBundle (progId := progId) b.hB)
      (CommitCoverage.materialized (progId := progId) b.hB), key ∈ dirtyKeys b dirty

theorem CommitCoverage.covers (h : CommitCoverage b dirty) : CoversAbsentWritable b dirty := by
  intro key hClean hAbsent
  cases hW : metaIsWritable metas key with
  | false => rfl
  | true =>
    obtain ⟨m, hm, hMatch⟩ := List.any_eq_true.mp hW
    simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
    obtain ⟨j, hj, hSlotKey, hNonDup⟩ :=
      txAccSpecs_exists_nonDup_of_mem c metas signers ⟨m, hm, hMatch.1⟩
    let i : Fin metas.length := ⟨j, hj⟩
    have hk : (fullBundle (progId := progId) b.hB).key i = key := hSlotKey
    have hi : i ∈ materialized (progId := progId) b.hB :=
      (materialized_facts b.hB).2
        ⟨⟨(full_nonDup b.hB i).2 hNonDup, hk ▸ hW⟩, hk ▸ hAbsent⟩
    exact False.elim (hClean (h key (hk ▸ List.mem_map_of_mem hi)))

/-- Exact database lookup is preserved outside the dirty keys. -/
def CleanAccounts (b : TxSlotBundle c metas signers ix progId n) (dirty : List (Fin n))
    (sPost : SvmState) : Prop :=
  ∀ key ∉ dirtyKeys b dirty, (commitTx c metas signers sPost).accts key = c.accts key

/-- Lift an instantiated data-only handler frame, independently of its return value. -/
theorem lift_data_commit (hPre : sPre.mem = b.sPre.mem)
    (hFrame : MemStackOr sPre sPost (dirtyData b dirty))
    (hw : ∀ i ∈ dirty, WritableSlot b i) (hCover : CommitCoverage b dirty) :
    CleanAccounts b dirty sPost ∧ ∀ i ∈ dirty, SlotReadback b sPost i :=
  let h := of_memStackOr hPre hFrame hw hCover.covers
  ⟨h.unchanged, h.readback⟩

/-- Lift a successful handler with one classic SPL Token `TransferChecked`, using the
    successful CPI and the data-only frames immediately before and after it. The transfer
    frame includes clean-account equality and the source, destination, and dirty readbacks. -/
theorem lift_spl_commit (slots : TransferSlots b) {α : Type} {handler : SolanaM α} {r : α}
    {hCpi : VerifyCpiHandler} {amount : UInt64} {decimals : UInt8}
    (hPol : CpiPolicyAgave progId hCpi) (hPre : sPre.mem = b.sPre.mem)
    (spec : ∀ final, handler sPre = .ok r final →
      ∃ mid after, CPI.tokenTransferChecked (b.slotPtr slots.token.val) (b.slotPtr slots.source.val)
        (b.slotPtr slots.mint.val) (b.slotPtr slots.destination.val)
        (b.slotPtr slots.authority.val) amount decimals mid = .ok () after ∧
      mid.cpiHandler = hCpi ∧ 376 ≤ mid.stackSp.toNat ∧ mid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      MemStackOr sPre mid (dirtyData b dirty) ∧ MemStackOr after final (dirtyData b dirty))
    (hRun : handler sPre = .ok r sPost)
    (hw : ∀ i ∈ dirty, WritableSlot b i)
    (hCover : CommitCoverage b (slots.source :: slots.destination :: dirty))
    (hCleanSrc : slots.source ∉ dirty) (hCleanDst : slots.destination ∉ dirty) :
    TransferFrame b dirty sPost slots amount ∧ b.key slots.authority ∈ signers := by
  obtain ⟨mid, after, hTransfer, hHandler, hRoom, hStack, hPrefix, hTail⟩ := spec sPost hRun
  exact splTransfer_of_memStackOr slots hPol hHandler hPre hPrefix hTail hw hCover.covers
    hCleanSrc hCleanDst hRoom hStack hTransfer

end Commit

/-! ### Span geometry -/

section Geometry

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  {b : TxSlotBundle c metas signers ix progId n} {i j : Fin n}

/-- The length of a serialized non-duplicate slot, including realloc padding. -/
def slotSize (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) : Nat :=
  88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat

/-- Both endpoints of a subspan lie within the full serialized slot. -/
def WithinSlot (b : TxSlotBundle c metas signers ix progId n) (i : Fin n) (p w : UInt64) : Prop :=
  (b.slotPtr i.val).toNat ≤ p.toNat ∧
    p.toNat + w.toNat ≤ (b.slotPtr i.val).toNat + slotSize b i

private theorem slot_end_lt (hi : b.nonDup i = true) :
    (b.slotPtr i.val).toNat + slotSize b i < 2 ^ 64 := by
  have h := (b.slot_info hi).2.1
  unfold slotSize
  omega

/-- Any two fitting subspans of distinct canonical slots are disjoint. -/
theorem slots_disjoint {p w q z : UInt64} (hp : WithinSlot b i p w) (hq : WithinSlot b j q z)
    (hne : i ≠ j) (hi : b.nonDup i = true) (hj : b.nonDup j = true) :
    spansDisjoint p w q z := by
  have hd := slotDisjoint hne hi hj
  unfold WithinSlot slotSize at hp hq
  unfold SlotDisjoint at hd
  unfold spansDisjoint
  omega

theorem slot_base_span {w : UInt64} (hFit : w.toNat ≤ slotSize b i) :
    WithinSlot b i (b.slotPtr i.val) w :=
  ⟨Nat.le_refl _, Nat.add_le_add_left hFit _⟩

theorem slot_subspan {off w : UInt64} (hi : b.nonDup i = true)
    (hFit : off.toNat + w.toNat ≤ slotSize b i) :
    WithinSlot b i (b.slotPtr i.val + off) w := by
  have hEnd := slot_end_lt hi
  unfold WithinSlot
  rw [u64_add_toNat_noWrap (by omega)]
  omega

theorem slot_data_subspan {off w : UInt64} (hi : b.nonDup i = true)
    (hFit : off.toNat + w.toNat ≤ (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    WithinSlot b i (b.dataPtr i.val + off) w := by
  have hEnd := slot_end_lt hi
  unfold slotSize at hEnd
  have hData : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  unfold WithinSlot slotSize
  rw [u64_add_toNat_noWrap (by rw [hData]; omega), hData]
  omega

theorem slot_data_span {w : UInt64} (hi : b.nonDup i = true)
    (hFit : w.toNat ≤ (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    WithinSlot b i (b.dataPtr i.val) w := by
  simpa only [u64_add_0] using slot_data_subspan (off := 0) hi (by simpa using hFit)

private theorem accountDataPtr_eq (j : Nat) :
    AccountView.dataPtr (b.slotPtr j) = b.dataPtr j := rfl

theorem slot_spanValid {p w : UInt64} (hp : WithinSlot b i p w) (hi : b.nonDup i = true) :
    SpanValid p w := by
  have hLo := (b.slot_info hi).1
  have hEnd := slot_end_lt hi
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold WithinSlot at hp
  exact ⟨by omega, by omega⟩

/-- A stack span whose end is below the account region is disjoint from every account span. -/
theorem account_stack_disjoint {acc w stack z : UInt64}
    (hAcc : ACC_MEM_LO.toNat ≤ acc.toNat) (hStack : stack.toNat + z.toNat ≤ ACC_MEM_LO.toNat) :
    spansDisjoint acc w stack z :=
  Or.inr (Nat.le_trans hStack hAcc)

/-- Disjoint field offsets can be compared in `Nat` because both subspans fit. -/
theorem fields_disjoint {base sz o₁ w₁ o₂ w₂ : UInt64} (hv : SpanValid base sz)
    (h₁ : o₁.toNat + w₁.toNat ≤ sz.toNat) (h₂ : o₂.toNat + w₂.toNat ≤ sz.toNat)
    (hd : o₁.toNat + w₁.toNat ≤ o₂.toNat ∨ o₂.toNat + w₂.toNat ≤ o₁.toNat) :
    spansDisjoint (base + o₁) w₁ (base + o₂) w₂ := by
  unfold spansDisjoint
  rw [(hv.field_noWrap h₁).1, (hv.field_noWrap h₂).1]
  omega

theorem base_field_disjoint {base sz w₁ off w₂ : UInt64} (hv : SpanValid base sz)
    (h₁ : w₁.toNat ≤ sz.toNat) (h₂ : off.toNat + w₂.toNat ≤ sz.toNat) (hd : w₁.toNat ≤ off.toNat) :
    spansDisjoint base w₁ (base + off) w₂ := by
  simpa only [u64_add_0] using
    fields_disjoint (o₁ := 0) (w₁ := w₁) hv (by simpa using h₁) h₂ (Or.inl (by simpa using hd))

/-- The complete fixed header fits in `UInt64` for a certified non-duplicate slot. -/
theorem header_end_lt (hi : b.nonDup i = true) :
    (b.slotPtr i.val).toNat + ABI.accDataOffset.toNat < 2 ^ 64 := by
  have h := slot_end_lt hi
  unfold slotSize at h
  change (b.slotPtr i.val).toNat + 88 < 2 ^ 64
  omega

theorem keyPtr_noWrap {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.keyPtr a).toNat = a.toNat + ABI.accKeyOffset.toNat :=
  keyPtr_toNat_of_lt (by omega)

theorem ownerPtr_noWrap {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.ownerPtr a).toNat = a.toNat + ABI.accOwnerOffset.toNat :=
  ownerPtr_toNat_of_lt (by omega)

theorem dataPtr_noWrap {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.dataPtr a).toNat = a.toNat + ABI.accDataOffset.toNat :=
  dataPtr_toNat_of_lt h

theorem lamportsOffset_noWrap {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (a + ABI.accLamportsOffset).toNat = a.toNat + ABI.accLamportsOffset.toNat := by
  apply u64_add_toNat_noWrap
  change a.toNat + 72 < 2 ^ 64
  omega

theorem dataLenOffset_noWrap {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (a + ABI.accDataLenOffset).toNat = a.toNat + ABI.accDataLenOffset.toNat := by
  apply u64_add_toNat_noWrap
  change a.toNat + 80 < 2 ^ 64
  omega

/-- A byte in a clean canonical slot is outside every dirty account data buffer. -/
theorem not_dirtyData_of_clean_slot {dirty : List (Fin n)} {p w x : UInt64}
    (hp : WithinSlot b i p w) (hi : b.nonDup i = true) (hClean : i ∉ dirty)
    (hx : inSpan p w x) : ¬ dirtyData b dirty x := by
  rintro ⟨j, hj, hjNonDup, hjData⟩
  obtain ⟨k, hk, hkj⟩ := List.mem_map.mp hj
  have hne : i ≠ j := fun h => hClean ((Fin.ext hkj).trans h.symm ▸ hk)
  have hDisj := slotDisjoint hne hi hjNonDup
  have hEnd := slot_end_lt hjNonDup
  unfold slotSize at hEnd
  have hData : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  unfold WithinSlot slotSize at hp
  unfold SlotDisjoint at hDisj
  unfold inSpanNat at hjData
  unfold inSpan at hx
  omega

end Geometry

/-! ### Framing reads and single-field writes -/

namespace MemStackOr

variable {s s' s'' : SvmState} {W V : Ptr → Prop} {p : Ptr}

theorem trans_union (h₁ : MemStackOr s s' W) (h₂ : MemStackOr s' s'' V) :
    MemStackOr s s'' (fun x => W x ∨ V x) :=
  h₁.trans h₂

theorem weaken_or (h : MemStackOr s s' W) : MemStackOr s s' (fun x => W x ∨ V x) :=
  h.weaken fun _ => Or.inl

theorem readU8_disjoint (h : MemStackOr s s' W) (hv : SpanValid p 1)
    (hd : ∀ x, inSpan p 1 x → ¬ W x) : s'.readU8 p = s.readU8 p :=
  (h.accMemUnchanged hv hd p (by simp [inSpan])).symm

theorem readU64_disjoint (h : MemStackOr s s' W) (hv : SpanValid p 8)
    (hd : ∀ x, inSpan p 8 x → ¬ W x) : s'.readU64 p = s.readU64 p :=
  (readU64_eq_of_memEqRange (Nat.le_of_lt hv.2) (h.accMemUnchanged hv hd)).symm

theorem readPubkey_disjoint (h : MemStackOr s s' W) (hv : SpanValid p 32)
    (hd : ∀ x, inSpan p 32 x → ¬ W x) : readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange (Nat.le_of_lt hv.2) (h.accMemUnchanged hv hd)).symm

theorem readStruct_disjoint {α : Type} (h : MemStackOr s s' W) (codec : TypedStructCodec α)
    (hv : SpanValid p codec.size) (hd : ∀ x, inSpan p codec.size x → ¬ W x) :
    codec.read s' p = codec.read s p :=
  codec.read_eq_of_memStackOr hv h hd

end MemStackOr

section FieldFrames

variable {s s' : SvmState} {base sz ro wo width : UInt64}

private theorem single_field_frame {w : UInt64} (hv : SpanValid base sz)
    (hr : ro.toNat + width.toNat ≤ sz.toNat) (hw : wo.toNat + w.toNat ≤ sz.toNat)
    (hd : ro.toNat + width.toNat ≤ wo.toNat ∨ wo.toNat + w.toNat ≤ ro.toNat)
    (h : StructMemWrites base [⟨wo, w⟩] s s') :
    AccMemUnchanged s s' (base + ro) width := by
  apply h.to_memStackOr.accMemUnchanged (hv.subspan hr)
  rintro x hx ⟨f, hf, hWrite⟩
  obtain rfl := List.mem_singleton.mp hf
  exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (fields_disjoint hv hr hw hd)) hx hWrite

/-- Preserve any fitting read field after a disjoint 8-byte store. -/
theorem storeU64_preserves_other_field {v : UInt64} (hv : SpanValid base sz)
    (hr : ro.toNat + width.toNat ≤ sz.toNat) (hw : wo.toNat + 8 ≤ sz.toNat)
    (hd : ro.toNat + width.toNat ≤ wo.toNat ∨ wo.toNat + 8 ≤ ro.toNat)
    (h : storeU64 base wo v s = .ok () s') : AccMemUnchanged s s' (base + ro) width :=
  single_field_frame hv hr hw hd (StructMemWrites.storeU64 (hv.field_noWrap hw).2.1 h)

/-- Preserve any fitting read field after a disjoint byte store. -/
theorem storeU8_preserves_other_field {v : UInt8} (hv : SpanValid base sz)
    (hr : ro.toNat + width.toNat ≤ sz.toNat) (hw : wo.toNat + 1 ≤ sz.toNat)
    (hd : ro.toNat + width.toNat ≤ wo.toNat ∨ wo.toNat + 1 ≤ ro.toNat)
    (h : storeU8 base wo v s = .ok () s') : AccMemUnchanged s s' (base + ro) width :=
  single_field_frame hv hr hw hd (StructMemWrites.storeU8 h)

/-- Preserve any fitting read field after a disjoint pubkey store. -/
theorem storePubkey_preserves_other_field {v : Pubkey} (hv : SpanValid base sz)
    (hr : ro.toNat + width.toNat ≤ sz.toNat) (hw : wo.toNat + 32 ≤ sz.toNat)
    (hd : ro.toNat + width.toNat ≤ wo.toNat ∨ wo.toNat + 32 ≤ ro.toNat)
    (h : storePubkeyAt base wo v s = .ok () s') : AccMemUnchanged s s' (base + ro) width :=
  single_field_frame hv hr hw hd (storePubkeyAt_spec hv hw h).2

theorem addU64At_frame {d r : UInt64} (hv : SpanValid base sz)
    (hr : ro.toNat + width.toNat ≤ sz.toNat) (hw : wo.toNat + 8 ≤ sz.toNat)
    (hd : ro.toNat + width.toNat ≤ wo.toNat ∨ wo.toNat + 8 ≤ ro.toNat)
    (h : addU64At base wo d s = .ok r s') : AccMemUnchanged s s' (base + ro) width :=
  single_field_frame hv hr hw hd (StructMemWrites.addU64At (hv.field_noWrap hw).2.1 h)

theorem subU64At_frame {d err r : UInt64} (hv : SpanValid base sz)
    (hr : ro.toNat + width.toNat ≤ sz.toNat) (hw : wo.toNat + 8 ≤ sz.toNat)
    (hd : ro.toNat + width.toNat ≤ wo.toNat ∨ wo.toNat + 8 ≤ ro.toNat)
    (h : subU64At base wo d err s = .ok r s') : AccMemUnchanged s s' (base + ro) width :=
  single_field_frame hv hr hw hd (StructMemWrites.subU64At (hv.field_noWrap hw).2.1 h)

end FieldFrames

/-! ### Tactics -/

section Tactics
open Lean Elab Tactic Meta

private def spanArith [Monad m] [MonadQuotation m] : m (TSyntax `tactic) :=
  `(tactic| first
    | with_reducible assumption
    | (simp (config := { failIfUnchanged := false }) only
         [slotSize, ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accLamportsOffset,
         ABI.accDataLenOffset, ABI.accDataOffset, ABI.maxPermittedDataIncrease, STACK_MEM_HI,
         ACC_MEM_LO, UInt64.reduceToNat, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;>
       first | with_reducible assumption | omega | decide)
    | (simp only [STACK_MEM_HI, ACC_MEM_LO, UInt64.reduceToNat,
         UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at * <;> omega))

private def withinSlotTac [Monad m] [MonadQuotation m] : m (TSyntax `tactic) := do
  let arith ← spanArith
  `(tactic| ((try simp only [accountDataPtr_eq]); first
    | with_reducible assumption
    | (with_reducible apply slot_data_subspan <;> $arith:tactic)
    | (with_reducible apply slot_data_span <;> $arith:tactic)
    | (with_reducible apply slot_base_span; $arith:tactic)
    | ((try simp only [AccountView.keyPtr, AccountView.ownerPtr, u64_add_assoc]);
       with_reducible apply slot_subspan <;> $arith:tactic)))

private def spanDisjTac : TacticM (TSyntax `tactic) := do
  let arith ← spanArith
  let within ← withinSlotTac
  `(tactic| first
    | with_reducible assumption
    | (with_reducible apply slots_disjoint
       · $within:tactic
       · $within:tactic
       · with_reducible first | assumption | (apply Ne.symm; assumption) | decide
       · with_reducible assumption
       · with_reducible assumption)
    | ((try simp only [AccountView.keyPtr, AccountView.ownerPtr, AccountView.dataPtr]);
       refine fields_disjoint (by assumption) ?_ ?_ ?_ <;> $arith:tactic)
    | (refine base_field_disjoint (by assumption) ?_ ?_ ?_ <;> $arith:tactic)
    | (with_reducible apply spansDisjoint_symm;
       refine base_field_disjoint (by assumption) ?_ ?_ ?_ <;> $arith:tactic)
    | (with_reducible apply account_stack_disjoint <;> $arith:tactic)
    | (with_reducible apply spansDisjoint_symm; with_reducible apply account_stack_disjoint <;>
       $arith:tactic)
    | (unfold spansDisjoint; $arith:tactic))

/-- Close span disjointness and non-membership goals using local layout and address bounds. -/
elab "svm_disj" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  if target.isAppOf ``spansDisjoint then
    evalTactic (← spanDisjTac)
  else if target.isAppOfArity ``Not 1 && target.appArg!.isAppOf ``inSpan then
    let disj ← spanDisjTac
    let arith ← spanArith
    evalTactic (← `(tactic| first
      | with_reducible assumption
      | (refine not_inSpan_of_spansDisjoint ?_ (by with_reducible assumption); $disj:tactic)
      | (unfold inSpan at *; $arith:tactic)))
  else
    let within ← withinSlotTac
    evalTactic (← `(tactic| first
      | assumption
      | (with_reducible apply not_dirtyData_of_clean_slot
         case hx => assumption
         case hp => $within:tactic
         all_goals assumption)))

private def spanValidTac [Monad m] [MonadQuotation m] : m (TSyntax `tactic) := do
  let arith ← spanArith
  let within ← withinSlotTac
  `(tactic| first
    | assumption
    | (refine SpanValid.subspan (by assumption) ?_; $arith:tactic)
    | (refine SpanValid.mono ?_ (by assumption); $arith:tactic)
    | (with_reducible apply slot_spanValid
       · $within:tactic
       · assumption)
    | (unfold SpanValid; constructor <;> $arith:tactic))

private def unchangedTac : TacticM (TSyntax `tactic) := do
  let arith ← spanArith
  let valid ← spanValidTac
  `(tactic| first
    | assumption
    | (refine LeanSVM.Verify.MemStackOr.accMemUnchanged (by assumption) ?_ ?_
       · $valid:tactic
       · intro x hx
         repeat' apply not_or_intro
         all_goals svm_disj)
    | (first
       | refine storeU64_preserves_other_field (by assumption) ?_ ?_ ?_ (by assumption)
       | refine storeU8_preserves_other_field (by assumption) ?_ ?_ ?_ (by assumption)
       | refine storePubkey_preserves_other_field (by assumption) ?_ ?_ ?_ (by assumption)
       | refine addU64At_frame (by assumption) ?_ ?_ ?_ (by assumption)
       | refine subU64At_frame (by assumption) ?_ ?_ ?_ (by assumption)
       | refine single_field_frame (by assumption) ?_ ?_ ?_ (by assumption)
       all_goals $arith:tactic))

private theorem readU8_of_frame {s s' : SvmState} {p : Ptr}
    (h : AccMemUnchanged s s' p 1) : s'.readU8 p = s.readU8 p :=
  (h p (by simp [inSpan])).symm

private theorem readU64_of_frame {s s' : SvmState} {p : Ptr}
    (hv : SpanValid p 8) (h : AccMemUnchanged s s' p 8) : s'.readU64 p = s.readU64 p :=
  (readU64_eq_of_memEqRange (Nat.le_of_lt hv.2) h).symm

private theorem readPubkey_of_frame {s s' : SvmState} {p : Ptr}
    (hv : SpanValid p 32) (h : AccMemUnchanged s s' p 32) : readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange (Nat.le_of_lt hv.2) h).symm

private def readFrameLemma (lhs : Expr) : TacticM Name := do
  match lhs.getAppFn.constName? with
  | some ``SvmState.readU8 => pure ``readU8_of_frame
  | some ``SvmState.readU64 => pure ``readU64_of_frame
  | some ``readPubkey => pure ``readPubkey_of_frame
  | some ``TypedStructCodec.read => pure ``TypedStructCodec.read_local
  | some (.str ns "read") =>
    let name := ns ++ `read_eq_of_mem_agree
    unless (← getEnv).contains name do
      throwError "no generated read_eq_of_mem_agree theorem for {lhs.getAppFn}"
    pure name
  | _ => throwError "svm_frame expects a supported read equality"

/-- Close read equality and frame goals from local memory frames, slot geometry and
    successful single-field writes. Generated `svm_struct` reads use their framing theorem. -/
elab "svm_frame" : tactic => withMainContext do
  let target := (← instantiateMVars (← getMainTarget)).consumeMData
  let unchanged ← unchangedTac
  if target.isAppOf ``AccMemUnchanged then
    evalTactic unchanged
  else if target.isAppOf ``LeanSVM.Verify.MemStackOr then
    evalTactic (← `(tactic| first
      | assumption
      | (with_reducible apply MemStackOr.trans_union <;> assumption)
      | (with_reducible apply MemStackOr.trans_same <;> assumption)
      | (with_reducible apply MemStackOr.weaken_or; assumption)
      | (refine LeanSVM.Verify.MemStackOr.weaken (fun _ => Or.inr) ?_; assumption)))
  else if let some (_, lhs, _) := target.eq? then
    let lemma := mkIdent (← readFrameLemma lhs)
    let valid ← spanValidTac
    let read ← `(tactic| with_reducible apply $lemma <;> first | $valid:tactic | $unchanged:tactic)
    evalTactic (← `(tactic| first | assumption | $read:tactic | (symm; $read:tactic)))
  else
    throwError "svm_frame expects a read equality, AccMemUnchanged, or MemStackOr goal"

end Tactics

namespace Examples

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}
  {b : TxSlotBundle c metas signers ix progId n} {i j : Fin n}

private theorem slot_geometry_example (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (hne : i ≠ j) :
    spansDisjoint (AccountView.keyPtr (b.slotPtr i.val)) 32
      (b.dataPtr j.val + 64) 8 ∧
    spansDisjoint (b.slotPtr i.val + ABI.accLamportsOffset) 8
      (AccountView.ownerPtr (b.slotPtr j.val)) 32 := by
  constructor <;> svm_disj

private theorem outside_slot_example (hi : b.nonDup i = true) (hj : b.nonDup j = true)
    (hne : i ≠ j) {x : Ptr} (hx : inSpan (b.dataPtr i.val + 64) 8 x) :
    ¬ inSpan (b.slotPtr j.val + ABI.accDataLenOffset) 8 x := by
  svm_disj

private theorem stack_example {acc stack : Ptr} (ha : ACC_MEM_LO ≤ acc)
    (hs : stack.toNat + 376 ≤ STACK_MEM_HI.toNat) :
    spansDisjoint stack 376 acc 165 := by
  svm_disj

private theorem field_geometry_example {base off : Ptr} (hv : SpanValid base 128)
    (hlo : 40 ≤ off.toNat) (hhi : off.toNat + 32 ≤ 128) :
    spansDisjoint (base + 32) 8 (base + off) 32 := by
  svm_disj

private theorem multi_field_example {base : Ptr} {s s₁ s₂ : SvmState} {v : UInt64} {k : Pubkey}
    (hv : SpanValid base 128)
    (hBalance : storeU64 base 64 v s = .ok () s₁)
    (hOwner : storePubkeyAt base 80 k s₁ = .ok () s₂) :
    s₂.readU64 (base + 40) = s.readU64 (base + 40) ∧
    s₁.readU8 (base + 32) = s.readU8 (base + 32) := by
  have h₁ : s₁.readU64 (base + 40) = s.readU64 (base + 40) := by svm_frame
  have h₂ : s₂.readU64 (base + 40) = s₁.readU64 (base + 40) := by svm_frame
  exact ⟨h₂.trans h₁, by svm_frame⟩

private theorem union_frame_example {s s₁ s₂ : SvmState}
    (hi : b.nonDup i = true) (hj : b.nonDup j = true) (hne : i ≠ j)
    (h₁ : MemStackOr s s₁ (inSpan (b.dataPtr i.val + 64) 8))
    (h₂ : MemStackOr s₁ s₂ (inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8)) :
    readPubkey s₂ (AccountView.ownerPtr (b.slotPtr j.val)) =
      readPubkey s (AccountView.ownerPtr (b.slotPtr j.val)) := by
  have h : MemStackOr s s₂ (fun x => inSpan (b.dataPtr i.val + 64) 8 x ∨
    inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) := by svm_frame
  svm_frame

private theorem dirty_commit_frame_example {s s' : SvmState} {dirty : List (Fin n)}
    (hi : b.nonDup i = true) (hClean : i ∉ dirty)
    (h : MemStackOr s s' (dirtyData b dirty)) :
    readPubkey s' (AccountView.ownerPtr (b.slotPtr i.val)) =
      readPubkey s (AccountView.ownerPtr (b.slotPtr i.val)) := by
  svm_frame

svm_struct VaultHeader where
  | version : u8 @ 0
  | authority : pubkey @ 8
  | deposited : u64 @ 40

private theorem struct_frame_example {base : Ptr} {s s' : SvmState} (hv : SpanValid base 128)
    (h : MemStackOr s s' (inSpan (base + 72) 8)) :
    VaultHeader.read s' base = VaultHeader.read s base := by
  svm_frame

end Examples

#eval Hygiene.auditNamespace "LeanSVM.Verify.FrameAuto."

end LeanSVM.Verify.FrameAuto

namespace LeanSVM.Verify.MemStackOr

export FrameAuto.MemStackOr (trans_union weaken_or readU8_disjoint readU64_disjoint
  readPubkey_disjoint readStruct_disjoint)

end LeanSVM.Verify.MemStackOr

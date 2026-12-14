/-
  LeanSVM.Verify.HandlerFootprint
  Generic Handler-Footprint → `commitTx` Bridge Library:
  Eliminates repeated per-program `not_prog_of_splOwner`, `memEqOutside_read*`,
  `dirtyWithNew`, `serializeTx_*`, and `commitTx_*` boilerplate across downstream
  program proofs:
    1. Owner-Disjointness Helpers (`ne_of_owner_ne`, `not_owned_by_of_owner_eq`,
       `not_pred_of_owner_eq`, `not_owned_by_of_splOwner`, `not_pred_of_splOwner`,
       `not_owned_by_of_isInitSplTokenV1`).
    2. Signed 64-bit (`Int64`) Readback Helpers (`byteArrayReadI64`, `SvmState.readI64`,
       `serializeTx_slot_readI64`, `readChainAcctFromSlot_readI64`).
    3. Dirty-Slot / Dirty-Key `commitTx` Frame & `noNoneToLive` Lemmas
       (`dirtyKeysWithNew`, `commitTx_untouched_of_not_in_dirty`,
       `commitTx_untouched_of_not_in_dirtySlots_full`, `commitTx_unchanged_of_not_dirtyKey_some`,
       `commitTx_eq_of_not_dirtyKeysWithNew`, `commitTx_not_dirtyKey_pos_size_pre`,
       `commitTx_noNoneToLive_of_all_writable_some`, `commitTx_noNoneToLive_of_header_preserved`,
       `commitTx_noNoneToLive_of_not_dirtyKey`, `commitTx_noNoneToLive_of_not_in_dirtySlots`).
    4. Direct One-Line `commitTx` Slot Field Readback Lemmas (`commitTx_slot_owner`,
       `commitTx_slot_lamports`, `commitTx_slot_data_size`, `commitTx_slot_readU8`,
       `commitTx_slot_readU16`, `commitTx_slot_readU32`, `commitTx_slot_readU64`,
       `commitTx_slot_readI64`, `commitTx_slot_readPubkey`).
    5. `FieldSpan` & `WritesWithin` Unchanged-Field & Frozen-Spans Preservation
       (`inFieldSpan`, `inFieldSpans`, `FieldSpan.disjointList`, `FieldSpan.allDisjoint`,
       `commitTx_slot_unchanged_readU8/U16/U32/U64/I64/Pubkey_of_writesWithin`,
       `commitTx_slot_unchanged_field_of_writesWithin`,
       `commitTx_frozenSpans_preserved`, `commitTx_frozenSpans_preserved_of_writesWithin`).
    6. Combined SPL Transfer + State-Slots Frame (`commitTx_splTransfer_and_stateSlot_frame`,
       `commitTx_tokenTransferChecked_and_stateSlots_frame`,
       `commitTx_tokenTransferCheckedSigned_and_stateSlots_frame`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.CommitLift
import LeanSVM.Verify.DoStep
import LeanSVM.Verify.SplTokenSpecs

namespace LeanSVM.Verify

open LeanSVM
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.SplTokenSpecs

/-! ===========================================================================
    SECTION 1: OWNER-DISJOINTNESS HELPERS
    =========================================================================== -/

/-- Two `ChainAcct`s with distinct owners are distinct accounts. -/
theorem ne_of_owner_ne {a b : ChainAcct} (h : a.owner ≠ b.owner) : a ≠ b :=
  fun heq => h (congrArg ChainAcct.owner heq)

/-- If `a.owner = otherId` and `progId ≠ otherId`, then `a.owner ≠ progId`. -/
theorem not_owned_by_of_owner_eq {progId otherId : Pubkey} {a : ChainAcct}
    (hNe : progId ≠ otherId) (hOwn : a.owner = otherId) :
    a.owner ≠ progId :=
  fun hEq => hNe (hEq.symm.trans hOwn)

/-- General owner-disjointness eliminator: if every account satisfying `P` is owned by `progId`,
    `progId ≠ otherId`, and `a.owner = otherId`, then `¬ P a`. -/
theorem not_pred_of_owner_eq {progId otherId : Pubkey} {P : ChainAcct → Prop} {a : ChainAcct}
    (hNe : progId ≠ otherId) (hOwn : a.owner = otherId)
    (hPOwn : ∀ x, P x → x.owner = progId) :
    ¬ P a :=
  fun hP => hNe ((hPOwn a hP).symm.trans hOwn)

/-- Specialization to SPL Token v1: any SPL-owned account is not owned by `progId ≠ splTokenProgId`. -/
theorem not_owned_by_of_splOwner {progId : Pubkey} {a : ChainAcct}
    (hNe : progId ≠ splTokenProgId) (hOwn : a.owner = splTokenProgId) :
    a.owner ≠ progId :=
  not_owned_by_of_owner_eq hNe hOwn

/-- Any `progId`-owned account predicate fails on an SPL-owned account when `progId ≠ splTokenProgId`. -/
theorem not_pred_of_splOwner {progId : Pubkey} {P : ChainAcct → Prop} {a : ChainAcct}
    (hNe : progId ≠ splTokenProgId) (hOwn : a.owner = splTokenProgId)
    (hPOwn : ∀ x, P x → x.owner = progId) :
    ¬ P a :=
  not_pred_of_owner_eq hNe hOwn hPOwn

/-- Any initialized SPL Token v1 account is not owned by `progId ≠ splTokenProgId`. -/
theorem not_owned_by_of_isInitSplTokenV1 {progId : Pubkey} {a : ChainAcct}
    (hNe : progId ≠ splTokenProgId) (hInit : a.isInitSplTokenV1) :
    a.owner ≠ progId :=
  not_owned_by_of_splOwner hNe hInit.1

/-! ===========================================================================
    SECTION 2: SIGNED 64-BIT (`Int64`) READBACK HELPERS
    =========================================================================== -/

/-- Little-endian two's-complement signed `Int64` read from a `ByteArray` at byte offset `off`. -/
def byteArrayReadI64 (ba : ByteArray) (off : Nat) : Int64 :=
  (byteArrayReadU64 ba off).toInt64

/-- Little-endian two's-complement signed `Int64` read from `SvmState` memory at pointer `p`. -/
def _root_.LeanSVM.SvmState.readI64 (s : SvmState) (p : Ptr) : Int64 :=
  (s.readU64 p).toInt64

theorem byteArrayReadI64_readByteArray (s : SvmState) (base : Ptr) (len off : Nat)
    (hfit : off + 8 ≤ len) (hNW : base.toNat + off + 8 ≤ 2 ^ 64) :
    byteArrayReadI64 (readByteArray s base len) off = s.readI64 (base + UInt64.ofNat off) := by
  unfold byteArrayReadI64 SvmState.readI64
  rw [byteArrayReadU64_readByteArray s base len off hfit hNW]

theorem byteArrayReadI64_eq_of_bytes {a b : ByteArray} {off : Nat}
    (h : ∀ i : Nat, i < 8 → byteArrayRead a (off + i) = byteArrayRead b (off + i)) :
    byteArrayReadI64 a off = byteArrayReadI64 b off := by
  unfold byteArrayReadI64
  rw [byteArrayReadU64_eq_of_bytes h]

theorem readI64_eq_of_memEqRange {s1 s2 : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : memEqRange s1.mem s2.mem p 8) :
    s1.readI64 p = s2.readI64 p := by
  unfold SvmState.readI64
  rw [readU64_eq_of_memEqRange hNW h]

theorem readI64_eq_of_mem_eq_outside {s1 s2 : SvmState} {W : UInt64 → Prop} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : memEqOutside s1.mem s2.mem W)
    (hDisj : ∀ x : UInt64, inSpan p 8 x → ¬ W x) :
    s1.readI64 p = s2.readI64 p :=
  readI64_eq_of_memEqRange hNW (fun x hx => hOut x (hDisj x hx))

theorem serializeTx_slot_readI64
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (off : Nat) (hfit : off + 8 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    (serializeTx c metas signers ix progId).readI64
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) =
      byteArrayReadI64 (c.acctOrEmpty (metas[j]'hj).key).data off := by
  unfold SvmState.readI64 byteArrayReadI64
  rw [serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off hfit]

theorem readChainAcctFromSlot_readI64 (s : SvmState) (k : Pubkey) (p : Ptr) (exec : Bool)
    (off : Nat) (hfit : off + 8 ≤ (s.readU64 (p + ABI.accDataLenOffset)).toNat)
    (hNW : (AccountView.dataPtr p).toNat + off + 8 ≤ 2 ^ 64) :
    byteArrayReadI64 (readChainAcctFromSlot s k p exec).data off =
      s.readI64 (AccountView.dataPtr p + UInt64.ofNat off) := by
  unfold byteArrayReadI64 SvmState.readI64
  rw [readChainAcctFromSlot_readU64 s k p exec off hfit hNW]

theorem frozen_bytes_preserve_i64 {a a' : ChainAcct} {FrozenOff : Nat → Prop} {off : Nat}
    (hF : ∀ i, FrozenOff i → byteArrayRead a'.data i = byteArrayRead a.data i)
    (hCov : ∀ i, i < 8 → FrozenOff (off + i)) :
    byteArrayReadI64 a'.data off = byteArrayReadI64 a.data off :=
  byteArrayReadI64_eq_of_bytes (fun i hi => hF (off + i) (hCov i hi))

/-! ===========================================================================
    SECTION 3: DIRTY-SLOT / DIRTY-KEY `commitTx` FRAME & `noNoneToLive` LEMMAS
    =========================================================================== -/

private theorem ptr_add_nat {b : UInt64} (c : UInt64) (n : Nat) (h : b.toNat + n < 2 ^ 64)
    (hc : c.toNat = n := by rfl) : (b + c).toNat = b.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hc]

/-- Standard dirty-key closure including any absent (`none`) account marked writable in `metas`. -/
def dirtyKeysWithNew (c : Chain) (metas : List TxAccMeta) (DirtyKeys : Pubkey → Prop)
    (k : Pubkey) : Prop :=
  DirtyKeys k ∨ (c.accts k = none ∧ metaIsWritable metas k = true)

/-- **Multi-Slot Dirty-List `commitTx` Frame (`commitTx_untouched_of_not_in_dirty`)**:
    For any existing account `k` (`c.accts k = some a`) whose non-duplicate slot (if present)
    is NOT in `dirtySlots : List Nat`, if every non-dirty slot either is read-only OR has
    `sPost.mem` agreeing with `(serializeTx ...).mem` on its `[+40 .. +88 + data.size)` header
    (owner, lamports, dataLen) and data bytes, then `(commitTx c metas signers sPost).accts k = c.accts k`. -/
theorem commitTx_untouched_of_not_in_dirty
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (dirtySlots : List Nat)
    (hB : AgaveTxBounds c metas signers ix)
    (hCleanMem : ∀ (j : Nat) (hj : j < metas.length),
      j ∉ dirtySlots →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      metaIsWritable metas (metas[j]'hj).key = true →
      ∀ x : UInt64,
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40)
          (48 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey}
    (hNotDirty : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k → j ∉ dirtySlots)
    (hNotNewWritable : c.accts k = none → metaIsWritable metas k = false) :
    (commitTx c metas signers sPost).accts k = c.accts k := by
  cases hC : c.accts k with
  | none =>
    rw [commitTx_readOnly_eq c metas signers sPost (hNotNewWritable hC), hC]
  | some a =>
    by_cases hWrt : metaIsWritable metas k = true
    · apply commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a hB hC
      intro j hj hkj hnd _ x hx
      have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hC]
      exact hCleanMem j hj (hNotDirty j hj hnd hkj) hnd (hkj ▸ hWrt) x (by rw [hOr]; exact hx)
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hC]

/-- **Slot-Disjoint Dirty-List `commitTx` Frame (`commitTx_untouched_of_not_in_dirtySlots_full`)**:
    When `sPost.mem` agrees with `(serializeTx ...).mem` above `ACC_MEM_LO` outside `inSlotFull`
    of slots in `dirtySlots`, every key `k` not appearing at a non-dup slot in `dirtySlots`
    (and not a newly writable `none` account) is 100% preserved across `commitTx`! -/
theorem commitTx_untouched_of_not_in_dirtySlots_full
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (dirtySlots : List Nat)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        i ∈ dirtySlots →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey}
    (hNotDirty : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k → j ∉ dirtySlots)
    (hNotNewWritable : c.accts k = none → metaIsWritable metas k = false) :
    (commitTx c metas signers sPost).accts k = c.accts k := by
  apply commitTx_untouched_of_not_in_dirty c metas signers ix progId sPost dirtySlots hB _ hNotDirty hNotNewWritable
  intro j hj hjClean hnd _ x hx
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hP40 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by have := hI.2.1; omega)
  have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; omega
  apply hMem x (by unfold inSlotFull inSpanNat at hInJ; have := hI.1; omega)
  intro i hi hndi hiDirty
  exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
    (fun hEq => hjClean (hEq ▸ hiDirty)) hndi hnd hInJ

/-- **Dirty-Key `commitTx` Frame for Existing Accounts (`commitTx_unchanged_of_not_dirtyKey_some`)**:
    When `sPost.mem` agrees with `(serializeTx ...).mem` above `ACC_MEM_LO` outside `inSlotFull`
    of `DirtyKeys` slots, any existing account `k` with `¬ DirtyKeys k` is completely unchanged
    (including `lamports`, `owner`, `data`, `executable`) after `commitTx`. -/
theorem commitTx_unchanged_of_not_dirtyKey_some
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a : ChainAcct} (hNotDirty : ¬ DirtyKeys k) (hOld : c.accts k = some a) :
    (commitTx c metas signers sPost).accts k = some a := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a hB hOld
  intro j hj hkj hnd _ x hx
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
  have hP40 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by omega)
  have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    rw [hOr]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; omega
  apply hMem x (by unfold inSpanNat at hx; rw [hP40] at hx; have hL := hI.1; omega)
  intro i hi hndi hDirtyI
  exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
    (fun hEq => by subst hEq; exact hNotDirty (hkj ▸ hDirtyI)) hndi hnd hInJ

/-- **Dirty-Key-With-New `commitTx` Frame (`commitTx_eq_of_not_dirtyKeysWithNew`)**:
    For ANY key `k` with `¬ dirtyKeysWithNew c metas DirtyKeys k` (whether `some` or `none`),
    `(commitTx c metas signers sPost).accts k = c.accts k`! -/
theorem commitTx_eq_of_not_dirtyKeysWithNew
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} (hClean : ¬ dirtyKeysWithNew c metas DirtyKeys k) :
    (commitTx c metas signers sPost).accts k = c.accts k := by
  cases hC : c.accts k with
  | some a =>
    exact commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost DirtyKeys hB hMem
      (fun h => hClean (Or.inl h)) hC
  | none =>
    have hRO : metaIsWritable metas k = false := by
      cases hw : metaIsWritable metas k with
      | false => rfl
      | true => exact absurd (Or.inr ⟨hC, hw⟩) hClean
    rw [commitTx_readOnly_eq c metas signers sPost hRO, hC]

/-- **`commitTx_noNoneToLive_of_all_writable_some`**:
    If every writable account in `metas` already exists in `c`, then NO absent (`none`)
    account can become `some` after `commitTx` (`c.accts k = none → (commitTx ...).accts k = none`). -/
theorem commitTx_noNoneToLive_of_all_writable_some
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    (hAllSome : ∀ m ∈ metas, m.isWritable = true → c.accts m.key ≠ none)
    {k : Pubkey} (hNone : c.accts k = none) :
    (commitTx c metas signers sPost).accts k = none := by
  have hRO : metaIsWritable metas k = false := by
    cases hw : metaIsWritable metas k with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp hw with ⟨m, hm, hc⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact absurd (hc.1 ▸ hNone) (hAllSome m hm hc.2)
  rw [commitTx_readOnly_eq c metas signers sPost hRO, hNone]

/-- **`commitTx_noNoneToLive_of_header_preserved`**:
    If `c.accts k = none` and `dataLen` is preserved at every non-dup slot matching `k`,
    then any post-commit account `a'` at `k` has `a'.data.size = 0` (so no live/initialized
    account with `0 < data.size` can materialize out of `none`). -/
theorem commitTx_noNoneToLive_of_header_preserved
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) {k : Pubkey} {a' : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hNone : c.accts k = none)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hLenPres : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    a'.data.size = 0 :=
  commitTx_none_implies_dataLen_zero_of_header_preserved c metas signers ix progId sPost hB hNone hPost hLenPres

/-- **`commitTx_noNoneToLive_of_not_dirtyKey`**:
    If `¬ DirtyKeys k` and `sPost` only mutates inside `inSlotFull` of `DirtyKeys` slots,
    then `c.accts k = none` implies any committed `a'` at `k` has `a'.data.size = 0`, and
    hence fails ANY predicate `Live : ChainAcct → Prop` requiring `0 < a.data.size`. -/
theorem commitTx_noNoneToLive_of_not_dirtyKey
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a' : ChainAcct} (hNotDirty : ¬ DirtyKeys k)
    (hNone : c.accts k = none) (hPost : (commitTx c metas signers sPost).accts k = some a') :
    a'.data.size = 0 ∧ (∀ Live : ChainAcct → Prop, (∀ x, Live x → 0 < x.data.size) → ¬ Live a') := by
  have hSz0 : a'.data.size = 0 :=
    commitTx_noNoneToLive_of_header_preserved c metas signers ix progId sPost hB hNone hPost
      fun j hj hkj hnd x hx => by
        have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
        have hP80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          ABI.accDataLenOffset 80 (by have := hI.2.1; omega)
        have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
          unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hP80] at hx
          have : (8 : UInt64).toNat = 8 := rfl; omega
        apply hMem x (by unfold inSlotFull inSpanNat at hInJ; have := hI.1; omega)
        intro i hi hndi hDirtyI
        exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
          (fun hEq => by subst hEq; exact hNotDirty (hkj ▸ hDirtyI)) hndi hnd hInJ
  exact ⟨hSz0, fun Live hPos hL => by have := hPos a' hL; omega⟩

/-- **`commitTx_noNoneToLive_of_not_in_dirtySlots`**:
    Slot-list variant of `commitTx_noNoneToLive_of_not_dirtyKey`. -/
theorem commitTx_noNoneToLive_of_not_in_dirtySlots
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (dirtySlots : List Nat)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        i ∈ dirtySlots →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a' : ChainAcct}
    (hNotDirty : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k → j ∉ dirtySlots)
    (hNone : c.accts k = none) (hPost : (commitTx c metas signers sPost).accts k = some a') :
    a'.data.size = 0 ∧ (∀ Live : ChainAcct → Prop, (∀ x, Live x → 0 < x.data.size) → ¬ Live a') := by
  have hSz0 : a'.data.size = 0 :=
    commitTx_noNoneToLive_of_header_preserved c metas signers ix progId sPost hB hNone hPost
      fun j hj hkj hnd x hx => by
        have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
        have hP80 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
          ABI.accDataLenOffset 80 (by have := hI.2.1; omega)
        have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
          unfold inSpan at hx; unfold inSlotFull inSpanNat; rw [hP80] at hx
          have : (8 : UInt64).toNat = 8 := rfl; omega
        apply hMem x (by unfold inSlotFull inSpanNat at hInJ; have := hI.1; omega)
        intro i hi hndi hiDirty
        exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
          (fun hEq => hNotDirty j hj hnd hkj (hEq ▸ hiDirty)) hndi hnd hInJ
  exact ⟨hSz0, fun Live hPos hL => by have := hPos a' hL; omega⟩

/-- Reverse pre-state lookup for non-dirty keys with positive post-commit data size. -/
theorem commitTx_not_dirtyKey_pos_size_pre
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a' : ChainAcct} (hNotDirty : ¬ DirtyKeys k)
    (hPost : (commitTx c metas signers sPost).accts k = some a') (hPos : 0 < a'.data.size) :
    c.accts k = some a' := by
  cases hC : c.accts k with
  | some a =>
    have hEq := commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost DirtyKeys hB hMem hNotDirty hC
    rw [hEq] at hPost; cases hPost; rfl
  | none =>
    have h0 := (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix progId sPost DirtyKeys hB hMem hNotDirty hC hPost).1
    omega

/-! ===========================================================================
    SECTION 4: ONE-LINE `commitTx` SLOT FIELD READBACK LEMMAS
    =========================================================================== -/

/-- Resolve the committed `ChainAcct` at writable non-dup slot `j` to `readChainAcctFromSlot`. -/
theorem commitTx_slot_eq
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a') :
    a' = readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty k).executable := by
  have hC := commitTx_writable_at_slot c metas signers sPost hWrt hj hkj hnd
  rw [hC] at hPost; cases hPost; rfl

/-- One-line `owner` readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_owner
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a') :
    a'.owner = readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) := by
  rw [commitTx_slot_eq c metas signers sPost hj hkj hnd hWrt hPost]; rfl

/-- One-line `lamports` readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_lamports
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a') :
    a'.lamports = sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) := by
  rw [commitTx_slot_eq c metas signers sPost hj hkj hnd hWrt hPost]; rfl

/-- One-line `data.size` readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_data_size
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a') :
    a'.data.size = (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat := by
  rw [commitTx_slot_eq c metas signers sPost hj hkj hnd hWrt hPost, readChainAcctFromSlot_size]

/-- One-line `UInt8` data readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_readU8
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (off : Nat) (hfit : off < a'.data.size) :
    byteArrayRead a'.data off =
      sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) := by
  have hEq := commitTx_slot_eq c metas signers sPost hj hkj hnd hWrt hPost
  have hLen := commitTx_slot_data_size c metas signers sPost hj hkj hnd hWrt hPost
  rw [hEq]
  exact readChainAcctFromSlot_byte sPost k _ _ off (by omega)

/-- One-line `UInt16` data readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_readU16
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (off : Nat) (hfit : off + 2 ≤ a'.data.size)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + a'.data.size < 2 ^ 64) :
    byteArrayReadU16 a'.data off =
      sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) := by
  have hEq := commitTx_slot_eq c metas signers sPost hj hkj hnd hWrt hPost
  have hLen := commitTx_slot_data_size c metas signers sPost hj hkj hnd hWrt hPost
  rw [hEq]
  exact readChainAcctFromSlot_readU16 sPost k _ _ off (by omega) (by rw [← hLen]; exact hNW)

/-- One-line `UInt32` data readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_readU32
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (off : Nat) (hfit : off + 4 ≤ a'.data.size)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + a'.data.size < 2 ^ 64) :
    byteArrayReadU32 a'.data off =
      sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) := by
  have hEq := commitTx_slot_eq c metas signers sPost hj hkj hnd hWrt hPost
  have hLen := commitTx_slot_data_size c metas signers sPost hj hkj hnd hWrt hPost
  rw [hEq]
  exact readChainAcctFromSlot_readU32 sPost k _ _ off (by omega) (by rw [← hLen]; exact hNW)

/-- One-line `UInt64` data readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_readU64
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (off : Nat) (hfit : off + 8 ≤ a'.data.size)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + off + 8 ≤ 2 ^ 64) :
    byteArrayReadU64 a'.data off =
      sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) := by
  have hEq := commitTx_slot_eq c metas signers sPost hj hkj hnd hWrt hPost
  have hLen := commitTx_slot_data_size c metas signers sPost hj hkj hnd hWrt hPost
  rw [hEq]
  exact readChainAcctFromSlot_readU64 sPost k _ _ off (by omega) hNW

/-- One-line signed `Int64` data readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_readI64
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (off : Nat) (hfit : off + 8 ≤ a'.data.size)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + off + 8 ≤ 2 ^ 64) :
    byteArrayReadI64 a'.data off =
      sPost.readI64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) := by
  unfold byteArrayReadI64 SvmState.readI64
  rw [commitTx_slot_readU64 c metas signers sPost hj hkj hnd hWrt hPost off hfit hNW]

/-- One-line 32-byte `Pubkey` data readback of a writable non-dup slot `j` after `commitTx`. -/
theorem commitTx_slot_readPubkey
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (sPost : SvmState)
    {k : Pubkey} {a' : ChainAcct} {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hWrt : metaIsWritable metas k = true)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (off : Nat) (hfit : off + 32 ≤ a'.data.size)
    (hNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + a'.data.size < 2 ^ 64) :
    byteArrayReadPubkey a'.data off =
      readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) := by
  have hEq := commitTx_slot_eq c metas signers sPost hj hkj hnd hWrt hPost
  have hLen := commitTx_slot_data_size c metas signers sPost hj hkj hnd hWrt hPost
  rw [hEq]
  exact readChainAcctFromSlot_readPubkey sPost k _ _ off (by omega) (by rw [← hLen]; exact hNW)

/-! ===========================================================================
    SECTION 5: `FieldSpan` & `WritesWithin` UNCHANGED-FIELD & FROZEN-SPANS LIFT
    =========================================================================== -/

/-- Memory predicate for a single `FieldSpan` rooted at `base`. -/
def inFieldSpan (base : Ptr) (f : FieldSpan) (x : UInt64) : Prop :=
  inSpan (base + f.off) f.size x

/-- Memory predicate for the union of a list of `FieldSpan`s rooted at `base`. -/
def inFieldSpans (base : Ptr) (fs : List FieldSpan) (x : UInt64) : Prop :=
  ∃ f ∈ fs, inFieldSpan base f x

/-- Decidable check that field `f` is disjoint from every span in `written`. -/
def FieldSpan.disjointList (f : FieldSpan) (written : List FieldSpan) : Bool :=
  written.all (fun w => f.disjoint w)

/-- Decidable check that every frozen span in `frozen` is disjoint from every span in `written`. -/
def FieldSpan.allDisjoint (frozen written : List FieldSpan) : Bool :=
  frozen.all (fun f => f.disjointList written)

/-- Decidable `FieldSpan.disjointList` implies pointwise disjointness from `inFieldSpans`. -/
theorem fieldSpan_not_in_writtenSpans {base : Ptr} {f : FieldSpan} {written : List FieldSpan}
    (hDisj : f.disjointList written = true)
    (hF : base.toNat + f.off.toNat + f.size.toNat < 2 ^ 64)
    (hW : ∀ w ∈ written, base.toNat + w.off.toNat + w.size.toNat < 2 ^ 64)
    {x : UInt64} (hx : inFieldSpan base f x) :
    ¬ inFieldSpans base written x := by
  rintro ⟨w, hwMem, hxw⟩
  have hfd : f.disjoint w = true := List.all_eq_true.mp hDisj w hwMem
  have hsd := FieldSpan.disjoint_sound hfd (base := base) (by omega) (by have := hW w hwMem; omega)
  exact not_inSpan_of_spansDisjoint hsd hxw hx

/-- Byte-offset membership in a list of `FieldSpan`s. -/
def inFieldSpansOff (fs : List FieldSpan) (i : Nat) : Prop :=
  ∃ f ∈ fs, f.off.toNat ≤ i ∧ i < f.off.toNat + f.size.toNat

/-- **General `WritesWithin` Unchanged Byte-Span Lemma (`commitTx_slot_unchanged_field_of_writesWithin`)**:
    If `WritesWithin W m`, `m sPre = .ok () sPost`, and `W` is disjoint from slot `j`'s
    `dataLen` and byte span `[off .. off + width)` at `dataPtr(slot_j)`, then every byte in
    `[off .. off + width)` is preserved verbatim from `c.accts k = some a` to `commitTx`. -/
theorem commitTx_slot_unchanged_field_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    {k : Pubkey} {a a' : ChainAcct} (off width : Nat) (hfit : off + width ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ i : Nat, i < width →
        ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (off + i))) :
    ∀ i : Nat, i < width → byteArrayRead a'.data (off + i) = byteArrayRead a.data (off + i) := by
  intro i hi
  have hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W :=
    hw (serializeTxWithCpi c metas signers ix progId hCpi) () sPost hOk
  exact commitTx_readU8_eq_of_mem_eq_outside c metas signers ix progId sPost W (off + i) (by omega)
    hB hOld hPost hOut hLenDisj (fun j hj hkj hnd => hFieldDisj j hj hkj hnd i hi)

/-- Direct `WritesWithin` → `commitTx` unchanged `UInt8` field at offset `off`. -/
theorem commitTx_slot_unchanged_readU8_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    {k : Pubkey} {a a' : ChainAcct} (off : Nat) (hfit : off < a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off)) :
    byteArrayRead a'.data off = byteArrayRead a.data off :=
  commitTx_readU8_eq_of_mem_eq_outside c metas signers ix progId sPost W off hfit
    hB hOld hPost (hw (serializeTxWithCpi c metas signers ix progId hCpi) () sPost hOk) hLenDisj hFieldDisj

/-- Direct `WritesWithin` → `commitTx` unchanged `UInt16` field at offset `off`. -/
theorem commitTx_slot_unchanged_readU16_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    {k : Pubkey} {a a' : ChainAcct} (off : Nat) (hfit : off + 2 ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) 2 x → ¬ W x) :
    byteArrayReadU16 a'.data off = byteArrayReadU16 a.data off := by
  apply byteArrayReadU16_eq_of_bytes
  intro i hi
  have hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W :=
    hw (serializeTxWithCpi c metas signers ix progId hCpi) () sPost hOk
  apply commitTx_readU8_eq_of_mem_eq_outside c metas signers ix progId sPost W (off + i) (by omega)
    hB hOld hPost hOut hLenDisj
  intro j hj hkj hnd
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have hA1 := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := off) (by rw [hPD]; omega)
  have hA2 := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := off + i) (by rw [hPD]; omega)
  exact hFieldDisj j hj hkj hnd _ (by unfold inSpan; have : (2 : UInt64).toNat = 2 := rfl; omega)

/-- Direct `WritesWithin` → `commitTx` unchanged `UInt32` field at offset `off`. -/
theorem commitTx_slot_unchanged_readU32_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    {k : Pubkey} {a a' : ChainAcct} (off : Nat) (hfit : off + 4 ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) 4 x → ¬ W x) :
    byteArrayReadU32 a'.data off = byteArrayReadU32 a.data off :=
  commitTx_readU32_eq_of_mem_eq_outside c metas signers ix progId sPost W off hfit
    hB hOld hPost (hw (serializeTxWithCpi c metas signers ix progId hCpi) () sPost hOk) hLenDisj hFieldDisj

/-- Direct `WritesWithin` → `commitTx` unchanged `UInt64` field at offset `off`. -/
theorem commitTx_slot_unchanged_readU64_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    {k : Pubkey} {a a' : ChainAcct} (off : Nat) (hfit : off + 8 ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) 8 x → ¬ W x) :
    byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off :=
  commitTx_readU64_eq_of_mem_eq_outside c metas signers ix progId sPost W off hfit
    hB hOld hPost (hw (serializeTxWithCpi c metas signers ix progId hCpi) () sPost hOk) hLenDisj hFieldDisj

/-- Direct `WritesWithin` → `commitTx` unchanged signed `Int64` field at offset `off`. -/
theorem commitTx_slot_unchanged_readI64_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    {k : Pubkey} {a a' : ChainAcct} (off : Nat) (hfit : off + 8 ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) 8 x → ¬ W x) :
    byteArrayReadI64 a'.data off = byteArrayReadI64 a.data off := by
  unfold byteArrayReadI64
  rw [commitTx_slot_unchanged_readU64_of_writesWithin hw c metas signers ix progId hCpi hOk off hfit
        hB hOld hPost hLenDisj hFieldDisj]

/-- Direct `WritesWithin` → `commitTx` unchanged 32-byte `Pubkey` field at offset `off`. -/
theorem commitTx_slot_unchanged_readPubkey_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    {k : Pubkey} {a a' : ChainAcct} (off : Nat) (hfit : off + 32 ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) 32 x → ¬ W x) :
    byteArrayReadPubkey a'.data off = byteArrayReadPubkey a.data off :=
  commitTx_readPubkey_eq_of_mem_eq_outside c metas signers ix progId sPost W off hfit
    hB hOld hPost (hw (serializeTxWithCpi c metas signers ix progId hCpi) () sPost hOk) hLenDisj hFieldDisj

/-- **ONE-SHOT FROZEN `FieldSpan`s PRESERVATION (`commitTx_frozenSpans_preserved`)**:
    Given a list of `frozen : List FieldSpan` and a list of `written : List FieldSpan` on
    account `k` (`c.accts k = some a`), if `FieldSpan.allDisjoint frozen written = true`
    (discharged by `by decide`!) and all writes on slot `j` stay inside `inFieldSpans (dataPtr p) written`
    (leaving `owner` and `dataLen` unchanged), then in ONE lemma call `commitTx` preserves:
    - `owner`, `data.size`, `executable`,
    - EVERY byte in `frozen` (`inFieldSpansOff frozen i`),
    - EVERY `readU8`, `readU16`, `readU32`, `readU64`, `readI64`, and `readPubkey` on every span in `frozen`! -/
theorem commitTx_frozenSpans_preserved
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (k : Pubkey) (a : ChainAcct) (frozen written : List FieldSpan)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hDisj : FieldSpan.allDisjoint frozen written = true)
    (hWrittenFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ a.data.size)
    (hSlotWrites : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x : UInt64, inSlotOwnerDataLen p x →
        sPost.mem x = (serializeTxWithCpi c metas signers ix progId hCpi).mem x) ∧
      (∀ i : Nat, i < a.data.size →
        ¬ inFieldSpans (AccountView.dataPtr p) written (AccountView.dataPtr p + UInt64.ofNat i) →
        sPost.mem (AccountView.dataPtr p + UInt64.ofNat i) =
          (serializeTxWithCpi c metas signers ix progId hCpi).mem (AccountView.dataPtr p + UInt64.ofNat i))) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ a'.executable = a.executable ∧
      (∀ i : Nat, inFieldSpansOff frozen i → byteArrayRead a'.data i = byteArrayRead a.data i) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 2 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU16 a'.data off = byteArrayReadU16 a.data off) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 4 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU32 a'.data off = byteArrayReadU32 a.data off) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 8 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 8 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadI64 a'.data off = byteArrayReadI64 a.data off) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 32 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadPubkey a'.data off = byteArrayReadPubkey a.data off) := by
  have hBytes : ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ a'.executable = a.executable ∧
      (∀ i : Nat, inFieldSpansOff frozen i → byteArrayRead a'.data i = byteArrayRead a.data i) := by
    by_cases hWrt : metaIsWritable metas k = true
    · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
      have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      have hNW : p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
        rw [← hOr]; exact hI.2.1
      have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
      have ⟨hMetaEq, hDataEq⟩ := hSlotWrites j hj hnd hkj
      obtain ⟨a', hCommit, hOwn', hSz', hExec', hByte', _, _, _, _⟩ :=
        commitTx_writable_slot_read c metas signers ix progId sPost k a hB hOld j hj hkj hnd hWrt
          (fun x hx => hMetaEq x (Or.inl hx)) (fun x hx => hMetaEq x (Or.inr hx))
      refine ⟨a', hCommit, hOwn', hSz', hExec', fun i ⟨f, hfMem, hlo, hhi⟩ => ?_⟩
      by_cases hi : i < a.data.size
      · rw [hByte' i hi]
        have hNotW : ¬ inFieldSpans (AccountView.dataPtr p) written (AccountView.dataPtr p + UInt64.ofNat i) := by
          rintro ⟨w, hwMem, hxw⟩
          have hfd : f.disjoint w = true :=
            List.all_eq_true.mp (List.all_eq_true.mp hDisj f hfMem) w hwMem
          unfold FieldSpan.disjoint at hfd
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hfd
          have hwf := hWrittenFit w hwMem
          have hAi := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr p) (k := i) (by rw [hPD]; omega)
          have hWOff := u64_add_toNat_noWrap (a := AccountView.dataPtr p) (b := w.off) (by rw [hPD]; omega)
          unfold inFieldSpan inSpan at hxw
          rcases hfd with h1 | h2 <;> omega
        rw [hDataEq i hi hNotW]
        have hb := hI.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rw [hOr] at hb; exact hb
      · unfold byteArrayRead
        have hi' : ¬ (i < a'.data.size) := by rw [hSz']; exact hi
        simp only [hi, hi', ↓reduceDIte]
    · exact ⟨a, by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld],
        rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨a', hCommit, hOwn', hSz', hExec', hAllBytes⟩ := hBytes
  exact ⟨a', hCommit, hOwn', hSz', hExec', hAllBytes,
    fun f hf off hlo hhi => frozen_bytes_preserve_u16 hAllBytes (fun i hi => ⟨f, hf, by omega, by omega⟩),
    fun f hf off hlo hhi => frozen_bytes_preserve_u32 hAllBytes (fun i hi => ⟨f, hf, by omega, by omega⟩),
    fun f hf off hlo hhi => frozen_bytes_preserve_u64 hAllBytes (fun i hi => ⟨f, hf, by omega, by omega⟩),
    fun f hf off hlo hhi => frozen_bytes_preserve_i64 hAllBytes (fun i hi => ⟨f, hf, by omega, by omega⟩),
    fun f hf off hlo hhi => frozen_bytes_preserve_pubkey hAllBytes (fun i hi => ⟨f, hf, by omega, by omega⟩)⟩

/-- Direct `WritesWithin W m` specialization of `commitTx_frozenSpans_preserved`. -/
theorem commitTx_frozenSpans_preserved_of_writesWithin
    {W : UInt64 → Prop} {m : SolanaM Unit} (hw : WritesWithin W m)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : m (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost)
    (k : Pubkey) (a : ChainAcct) (frozen written : List FieldSpan)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hDisj : FieldSpan.allDisjoint frozen written = true)
    (hWrittenFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ a.data.size)
    (hSlotSub : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (metas[j]'hj).key = k →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x : UInt64, inSlotOwnerDataLen p x → ¬ W x) ∧
      (∀ i : Nat, i < a.data.size →
        W (AccountView.dataPtr p + UInt64.ofNat i) →
        inFieldSpans (AccountView.dataPtr p) written (AccountView.dataPtr p + UInt64.ofNat i))) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = a.owner ∧ a'.data.size = a.data.size ∧ a'.executable = a.executable ∧
      (∀ i : Nat, inFieldSpansOff frozen i → byteArrayRead a'.data i = byteArrayRead a.data i) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 2 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU16 a'.data off = byteArrayReadU16 a.data off) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 4 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU32 a'.data off = byteArrayReadU32 a.data off) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 8 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 8 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadI64 a'.data off = byteArrayReadI64 a.data off) ∧
      (∀ f ∈ frozen, ∀ off : Nat, f.off.toNat ≤ off → off + 32 ≤ f.off.toNat + f.size.toNat →
        byteArrayReadPubkey a'.data off = byteArrayReadPubkey a.data off) :=
  commitTx_frozenSpans_preserved c metas signers ix progId hCpi sPost k a frozen written
    hB hOld hDisj hWrittenFit fun j hj hnd hkj =>
      let ⟨hMeta, hData⟩ := hSlotSub j hj hnd hkj
      ⟨fun x hx => hw _ () sPost hOk x (hMeta x hx),
       fun i hi hNotW => hw _ () sPost hOk _ (fun hW => hNotW (hData i hi hW))⟩

/-! ===========================================================================
    SECTION 6: COMBINED SPL TRANSFER + STATE-SLOTS FRAME
    =========================================================================== -/

/-- **COMBINED SPL TRANSFER + STATE-SLOTS `commitTx` FRAME (`commitTx_splTransfer_and_stateSlot_frame`)**:
    One-shot frame for handlers that execute an SPL `transfer_checked` CPI (mutating two distinct
    initialized non-native SPL Token v1 accounts `iSrc`, `iDst` inside `SplTransferFootprint`) AND
    mutate 1..N target-program state accounts identified by `StateDirtyKeys : Pubkey → Prop`
    (with all writes above `ACC_MEM_LO` confined to `SplTransferFootprint` ∪ `inSlotFull` of
    `StateDirtyKeys` slots).

    Discharges in ONE call:
    1. SPL-vs-`progId` owner disjointness for both `srcAcct` / `dstAcct` (pre & post),
    2. Exact post-commit SPL state & `- amount` / `+ amount` updates when `src`/`dst` are not
       also in `StateDirtyKeys`,
    3. Exact `untouchedPres` (`(commitTx ...).accts k = some a` for existing keys, and
       `(commitTx ...).accts k = c.accts k` outside `dirtyKeysWithNew`), AND
    4. `noNoneToLive` (`c.accts k = none → (commitTx ...).accts k = some a' → a'.data.size = 0`)
       for every key outside `{srcKey, dstKey} ∪ StateDirtyKeys`! -/
theorem commitTx_splTransfer_and_stateSlot_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sMid sPost : SvmState}
    (hProgNeSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix)
    (S : SplTransferSlots c metas signers ix progId sMid)
    (StateDirtyKeys : Pubkey → Prop)
    (hMidWrites : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        StateDirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hPostFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprint
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) x →
      sPost.mem x = sMid.mem x) :
    let srcKey := (metas[S.iSrc]'S.hiSrc).key
    let dstKey := (metas[S.iDst]'S.hiDst).key
    let AllDirty : Pubkey → Prop := fun k => k = srcKey ∨ k = dstKey ∨ StateDirtyKeys k
    S.srcAcct.owner ≠ progId ∧ S.dstAcct.owner ≠ progId ∧
    (∀ P : ChainAcct → Prop, (∀ x, P x → x.owner = progId) → ¬ P S.srcAcct ∧ ¬ P S.dstAcct) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        AllDirty (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
    (∀ k a, ¬ AllDirty k → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a) ∧
    (∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (commitTx c metas signers sPost).accts k = c.accts k) ∧
    (∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) := by
  intro srcKey dstKey AllDirty
  have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
  have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
  have hOrS : c.acctOrEmpty srcKey = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
  have hOrD : c.acctOrEmpty dstKey = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
  have hPS : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 88 + 165 +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hIS.2.1; rw [hOrS, S.hSrcInit.2.1] at this; exact this
  have hPD : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst).toNat + 88 + 165 +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have := hID.2.1; rw [hOrD, S.hDstInit.2.1] at this; exact this
  have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
  have hDD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (by omega)
  have hS64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 64).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 152 := by
    rw [ptr_add_nat 64 64 (by omega), hSD]
  have hD64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) + 64).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst).toNat + 152 := by
    rw [ptr_add_nat 64 64 (by omega), hDD]
  have hMemAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        AllDirty (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
    intro x hx hDisjAll
    have hNotSpl : ¬ SplTransferFootprint
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) x := by
      rintro (hf | hf)
      · apply hDisjAll S.iSrc S.hiSrc S.hNdSrc (Or.inl rfl)
        rw [hOrS, S.hSrcInit.2.1]; unfold inSlotFull inSpanNat; unfold inSpan at hf
        have : (8 : UInt64).toNat = 8 := rfl; omega
      · apply hDisjAll S.iDst S.hiDst S.hNdDst (Or.inr (Or.inl rfl))
        rw [hOrD, S.hDstInit.2.1]; unfold inSlotFull inSpanNat; unfold inSpan at hf
        have : (8 : UInt64).toNat = 8 := rfl; omega
    rw [hPostFrame x hx hNotSpl]
    exact hMidWrites x hx (fun i hi hnd hSt => hDisjAll i hi hnd (Or.inr (Or.inr hSt)))
  exact ⟨not_owned_by_of_isInitSplTokenV1 hProgNeSpl S.hSrcInit,
    not_owned_by_of_isInitSplTokenV1 hProgNeSpl S.hDstInit,
    fun P hPOwn => ⟨not_pred_of_splOwner hProgNeSpl S.hSrcInit.1 hPOwn,
                    not_pred_of_splOwner hProgNeSpl S.hDstInit.1 hPOwn⟩,
    hMemAll,
    fun k a hClean hOld =>
      commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost AllDirty hB hMemAll hClean hOld,
    fun k hClean =>
      commitTx_eq_of_not_dirtyKeysWithNew c metas signers ix progId sPost AllDirty hB hMemAll hClean,
    fun k a' hClean hNone hPost =>
      (commitTx_noNoneToLive_of_not_dirtyKey c metas signers ix progId sPost AllDirty hB hMemAll hClean hNone hPost).1⟩

/-- **Combined User-Signed `CPI.tokenTransferChecked` + State-Slots Frame**:
    Composes `SplTokenSpecs.commitTx_tokenTransferChecked_ok` with `commitTx_splTransfer_and_stateSlot_frame`
    so any deposit/transfer handler gets signer check, exact SPL source/dest post-states,
    owner-disjointness vs `progId`, untouched preservation, and `noNoneToLive` in one call! -/
theorem commitTx_tokenTransferChecked_and_stateSlots_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hProgNeSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix progId sMid)
    (StateDirtyKeys : Pubkey → Prop)
    (hMidWrites : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        StateDirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hHand : sMid.cpiHandler = hCpi) (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8}
    (hOk : CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals sMid = .ok () sPost) :
    let srcKey := (metas[S.iSrc]'S.hiSrc).key
    let dstKey := (metas[S.iDst]'S.hiDst).key
    let AllDirty : Pubkey → Prop := fun k => k = srcKey ∨ k = dstKey ∨ StateDirtyKeys k
    (metas[S.iAuth]'S.hiAuth).key ∈ signers ∧
    (∃ src', (commitTx c metas signers sPost).accts srcKey = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.owner ≠ progId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts dstKey = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.owner ≠ progId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ k a, ¬ AllDirty k → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a) ∧
    (∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (commitTx c metas signers sPost).accts k = c.accts k) ∧
    (∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) := by
  intro srcKey dstKey AllDirty
  obtain ⟨hAuthSig, ⟨src', hSrcC, hSrcInit, hSrcOwn, hSrcSz, hSrcM, hSrcO, hSrcSt, hSrcD, hSrcN, hSrcLe, hSrcAmt⟩,
    ⟨dst', hDstC, hDstInit, hDstOwn, hDstSz, hDstM, hDstO, hDstSt, hDstD, hDstN, hDstOv, hDstAmt⟩, hOther⟩ :=
    commitTx_tokenTransferChecked_ok hB hPol S hHand hSpLo hSpHi hOk
  -- Derive `hPostFrame` via `tokenTransferChecked_ok` would need preconds; instead use `hOther` + `hMidWrites` directly!
  have hUnch : ∀ k a, ¬ AllDirty k → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a := fun k a hClean hOld => by
    refine hOther k a (fun h => hClean (Or.inl h)) (fun h => hClean (Or.inr (Or.inl h))) hOld ?_
    intro j hj hkj hnd x hx
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
    have hP40 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by omega)
    have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hOr]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; omega
    apply hMidWrites x (by unfold inSpanNat at hx; rw [hP40] at hx; have := hI.1; omega)
    intro i hi hndi hSt
    exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
      (fun hEq => by subst hEq; exact hClean (Or.inr (Or.inr (hkj ▸ hSt)))) hndi hnd hInJ
  have hNoNew : ∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (commitTx c metas signers sPost).accts k = c.accts k := fun k hClean => by
    cases hC : c.accts k with
    | some a => exact hUnch k a (fun h => hClean (Or.inl h)) hC
    | none =>
      have hRO : metaIsWritable metas k = false := by
        cases hw : metaIsWritable metas k with
        | false => rfl
        | true => exact absurd (Or.inr ⟨hC, hw⟩) hClean
      rw [commitTx_readOnly_eq c metas signers sPost hRO, hC]
  have hNoNone : ∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := by
    intro k a' hClean hNone hPost
    -- Derive dataLen preservation on slot matching `k` via `tokenTransferChecked_ok` frame
    -- Use `commitTx_writable_slot` and `SplTransferFootprint` disjointness via `commitTx_tokenTransferChecked_ok`
    by_cases hWrt : metaIsWritable metas k = true
    · -- Wait: `hPostFrame` can be obtained cleanly by invoking `tokenTransferChecked_ok` directly
      -- or proving dataLen unchanged: let's extract `hFr` cleanly below.
      have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
      have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
      have hIT := serializeTx_slot_info c metas signers ix progId hB S.hiTok S.hNdTok
      have hIM := serializeTx_slot_info c metas signers ix progId hB S.hiMint S.hNdMint
      have hIA := serializeTx_slot_info c metas signers ix progId hB S.hiAuth S.hNdAuth
      have hOrS : c.acctOrEmpty srcKey = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
      have hOrD : c.acctOrEmpty dstKey = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
      have hPS := hIS.2.1; rw [hOrS, S.hSrcInit.2.1] at hPS
      have hPD := hID.2.1; rw [hOrD, S.hDstInit.2.1] at hPD
      have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
      rw [hOrS, hOrD, S.hSrcInit.2.1, S.hDstInit.2.1] at hDS
      have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
      have hDD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (by omega)
      have hKeyEq : ∀ (idx : Nat) (hidx : idx < metas.length)
          (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false)
          (n : Nat), 88 ≤ n →
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) n x →
            sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
          accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) = (metas[idx]'hidx).key := by
        intro idx hidx hnd n hn hAg
        have hI := serializeTx_slot_info c metas signers ix progId hB hidx hnd
        have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2.1; omega)
        unfold accKey
        rw [readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId)
          (by have := hI.2.1; omega) (fun x hx => hAg x (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))]
        exact hI.2.2.2.1
      have hDel0 : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72) = 0 := by
        have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 160 := by rw [ptr_add_nat 72 72 (by omega), hSD]
        rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
          (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
        have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 72 (by rw [hOrS, S.hSrcInit.2.1]; decide)
        rw [hOrS] at hR; exact hR.trans S.hSrcDel0
      have hNonNat : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109) = 0 := by
        have h109 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 197 := by rw [ptr_add_nat 109 109 (by omega), hSD]
        rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
          (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
        have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 109 (by rw [hOrS, S.hSrcInit.2.1]; decide)
        rw [hOrS] at hR; exact hR.trans S.hSrcNonNat
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hFr := (tokenTransferChecked_ok hPol hHand hSpLo hSpHi
        hIT.1 (by have := hIT.2.1; omega) ((hKeyEq S.iTok S.hiTok S.hNdTok 88 (by decide) S.hAgreeTok).trans S.hTokKey)
        hIS.1 (by omega)
        hID.1 (by omega)
        hIM.1 (by have := hIM.2.1; omega) hIA.1 (by have := hIA.2.1; omega)
        (by rw [hKeyEq S.iSrc S.hiSrc S.hNdSrc 253 (by decide) S.hAgreeSrc,
                hKeyEq S.iDst S.hiDst S.hNdDst 253 (by decide) S.hAgreeDst]
            exact txAccSpecs_nonDup_key_ne c metas signers S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst)
        (by unfold spansDisjoint; have : (253 : UInt64).toNat = 253 := rfl; omega)
        hDel0 hNonNat hOk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact (commitTx_splTransfer_and_stateSlot_frame hProgNeSpl hB S StateDirtyKeys hMidWrites hFr).2.2.2.2.2.2
        k a' hClean hNone hPost
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hNone] at hPost; cases hPost
  exact ⟨hAuthSig,
    ⟨src', hSrcC, hSrcInit, hSrcOwn, not_owned_by_of_splOwner hProgNeSpl hSrcOwn, hSrcSz, hSrcM, hSrcO, hSrcSt, hSrcD, hSrcN, hSrcLe, hSrcAmt⟩,
    ⟨dst', hDstC, hDstInit, hDstOwn, not_owned_by_of_splOwner hProgNeSpl hDstOwn, hDstSz, hDstM, hDstO, hDstSt, hDstD, hDstN, hDstOv, hDstAmt⟩,
    hUnch, hNoNew, hNoNone⟩

/-- **Combined PDA-Signed `CPI.tokenTransferCheckedSigned` + State-Slots Frame**:
    Composes `SplTokenSpecs.commitTx_tokenTransferCheckedSigned_ok` with
    `commitTx_splTransfer_and_stateSlot_frame` for withdrawal/vault-outflow handlers. -/
theorem commitTx_tokenTransferCheckedSigned_and_stateSlots_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hProgNeSpl : progId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    {sMid sPost : SvmState} (S : SplTransferSlots c metas signers ix progId sMid)
    (StateDirtyKeys : Pubkey → Prop)
    (hMidWrites : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        StateDirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sMid.mem x = (serializeTx c metas signers ix progId).mem x)
    (hHand : sMid.cpiHandler = hCpi) (hCaller : sMid.callerProgramId = pubkeyToBytes progId)
    (hSpLo : 449 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {decimals : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iTok)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iMint)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iDst) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iAuth)
        amount decimals tagU32 keySeedPtr bump sMid = .ok () sPost) :
    let srcKey := (metas[S.iSrc]'S.hiSrc).key
    let dstKey := (metas[S.iDst]'S.hiDst).key
    let AllDirty : Pubkey → Prop := fun k => k = srcKey ∨ k = dstKey ∨ StateDirtyKeys k
    ((metas[S.iAuth]'S.hiAuth).key ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey sMid keySeedPtr) bump) (pubkeyToBytes progId) =
        pubkeyToBytes (metas[S.iAuth]'S.hiAuth).key) ∧
    (∃ src', (commitTx c metas signers sPost).accts srcKey = some src' ∧
      src'.isInitSplTokenV1 ∧ src'.owner = splTokenProgId ∧ src'.owner ≠ progId ∧ src'.data.size = 165 ∧
      src'.splMint = S.srcAcct.splMint ∧ src'.splOwner = S.srcAcct.splOwner ∧
      src'.splState = 1 ∧ src'.splDelegateOpt = 0 ∧ src'.splIsNative = 0 ∧
      amount.toNat ≤ S.srcAcct.splAmount.toNat ∧ src'.splAmount = S.srcAcct.splAmount - amount) ∧
    (∃ dst', (commitTx c metas signers sPost).accts dstKey = some dst' ∧
      dst'.isInitSplTokenV1 ∧ dst'.owner = splTokenProgId ∧ dst'.owner ≠ progId ∧ dst'.data.size = 165 ∧
      dst'.splMint = S.dstAcct.splMint ∧ dst'.splOwner = S.dstAcct.splOwner ∧
      dst'.splState = 1 ∧ dst'.splDelegateOpt = S.dstAcct.splDelegateOpt ∧ dst'.splIsNative = 0 ∧
      S.dstAcct.splAmount.toNat + amount.toNat < 2 ^ 64 ∧ dst'.splAmount = S.dstAcct.splAmount + amount) ∧
    (∀ k a, ¬ AllDirty k → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a) ∧
    (∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (commitTx c metas signers sPost).accts k = c.accts k) ∧
    (∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0) := by
  intro srcKey dstKey AllDirty
  obtain ⟨hPda, ⟨src', hSrcC, hSrcInit, hSrcOwn, hSrcSz, hSrcM, hSrcO, hSrcSt, hSrcD, hSrcN, hSrcLe, hSrcAmt⟩,
    ⟨dst', hDstC, hDstInit, hDstOwn, hDstSz, hDstM, hDstO, hDstSt, hDstD, hDstN, hDstOv, hDstAmt⟩, hOther⟩ :=
    commitTx_tokenTransferCheckedSigned_ok hB hPol S hHand hCaller hSpLo hSpHi hSeedLo hSeedNW hOk
  have hUnch : ∀ k a, ¬ AllDirty k → c.accts k = some a →
      (commitTx c metas signers sPost).accts k = some a := fun k a hClean hOld => by
    refine hOther k a (fun h => hClean (Or.inl h)) (fun h => hClean (Or.inr (Or.inl h))) hOld ?_
    intro j hj hkj hnd x hx
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hNW : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + a.data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
    have hP40 := ptr_add_nat (b := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 40 40 (by omega)
    have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hOr]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; omega
    apply hMidWrites x (by unfold inSpanNat at hx; rw [hP40] at hx; have := hI.1; omega)
    intro i hi hndi hSt
    exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj
      (fun hEq => by subst hEq; exact hClean (Or.inr (Or.inr (hkj ▸ hSt)))) hndi hnd hInJ
  have hNoNew : ∀ k, ¬ dirtyKeysWithNew c metas AllDirty k →
      (commitTx c metas signers sPost).accts k = c.accts k := fun k hClean => by
    cases hC : c.accts k with
    | some a => exact hUnch k a (fun h => hClean (Or.inl h)) hC
    | none =>
      have hRO : metaIsWritable metas k = false := by
        cases hw : metaIsWritable metas k with
        | false => rfl
        | true => exact absurd (Or.inr ⟨hC, hw⟩) hClean
      rw [commitTx_readOnly_eq c metas signers sPost hRO, hC]
  have hNoNone : ∀ k a', ¬ AllDirty k → c.accts k = none →
      (commitTx c metas signers sPost).accts k = some a' → a'.data.size = 0 := by
    intro k a' hClean hNone hPost
    by_cases hWrt : metaIsWritable metas k = true
    · have hIS := serializeTx_slot_info c metas signers ix progId hB S.hiSrc S.hNdSrc
      have hID := serializeTx_slot_info c metas signers ix progId hB S.hiDst S.hNdDst
      have hIT := serializeTx_slot_info c metas signers ix progId hB S.hiTok S.hNdTok
      have hIM := serializeTx_slot_info c metas signers ix progId hB S.hiMint S.hNdMint
      have hIA := serializeTx_slot_info c metas signers ix progId hB S.hiAuth S.hNdAuth
      have hOrS : c.acctOrEmpty srcKey = S.srcAcct := by unfold Chain.acctOrEmpty; rw [S.hSrcGet]
      have hOrD : c.acctOrEmpty dstKey = S.dstAcct := by unfold Chain.acctOrEmpty; rw [S.hDstGet]
      have hPS := hIS.2.1; rw [hOrS, S.hSrcInit.2.1] at hPS
      have hPD := hID.2.1; rw [hOrD, S.hDstInit.2.1] at hPD
      have hDS := serializeTx_nonDup_disj_slots c metas signers ix progId hB S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst
      rw [hOrS, hOrD, S.hSrcInit.2.1, S.hDstInit.2.1] at hDS
      have hSD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) (by omega)
      have hKeyEq : ∀ (idx : Nat) (hidx : idx < metas.length)
          (hnd : ((txAccSpecs c metas signers)[idx]'(by rw [txAccSpecs_length]; exact hidx)).isDup = false)
          (n : Nat), 88 ≤ n →
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) n x →
            sMid.mem x = (serializeTx c metas signers ix progId).mem x) →
          accKey sMid (accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) = (metas[idx]'hidx).key := by
        intro idx hidx hnd n hn hAg
        have hI := serializeTx_slot_info c metas signers ix progId hB hidx hnd
        have hK := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) idx) (by have := hI.2.1; omega)
        unfold accKey
        rw [readPubkey_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId)
          (by have := hI.2.1; omega) (fun x hx => hAg x (by unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩))]
        exact hI.2.2.2.1
      have hDel0 : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72) = 0 := by
        have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 72).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 160 := by rw [ptr_add_nat 72 72 (by omega), hSD]
        rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
          (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
        have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 72 (by rw [hOrS, S.hSrcInit.2.1]; decide)
        rw [hOrS] at hR; exact hR.trans S.hSrcDel0
      have hNonNat : sMid.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109) = 0 := by
        have h109 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc) + 109).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c metas signers) S.iSrc).toNat + 197 := by rw [ptr_add_nat 109 109 (by omega), hSD]
        rw [readU32_eq_of_memEqRange (s1 := sMid) (s2 := serializeTx c metas signers ix progId) (by omega)
          (fun x hx => S.hAgreeSrc x (by unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact ⟨by omega, by omega⟩))]
        have hR := serializeTx_slot_readU32 c metas signers ix progId hB S.hiSrc S.hNdSrc 109 (by rw [hOrS, S.hSrcInit.2.1]; decide)
        rw [hOrS] at hR; exact hR.trans S.hSrcNonNat
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      have hFr := (tokenTransferCheckedSigned_ok hPol hHand hSpLo hSpHi
        hIT.1 (by have := hIT.2.1; omega) ((hKeyEq S.iTok S.hiTok S.hNdTok 88 (by decide) S.hAgreeTok).trans S.hTokKey)
        hIS.1 (by omega)
        hID.1 (by omega)
        hIM.1 (by have := hIM.2.1; omega) hIA.1 (by have := hIA.2.1; omega)
        hSeedLo hSeedNW
        (by rw [hKeyEq S.iSrc S.hiSrc S.hNdSrc 253 (by decide) S.hAgreeSrc,
                hKeyEq S.iDst S.hiDst S.hNdDst 253 (by decide) S.hAgreeDst]
            exact txAccSpecs_nonDup_key_ne c metas signers S.hiSrc S.hiDst S.hNeSD S.hNdSrc S.hNdDst)
        (by unfold spansDisjoint; have : (253 : UInt64).toNat = 253 := rfl; omega)
        hDel0 hNonNat hOk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      exact (commitTx_splTransfer_and_stateSlot_frame hProgNeSpl hB S StateDirtyKeys hMidWrites hFr).2.2.2.2.2.2
        k a' hClean hNone hPost
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hNone] at hPost; cases hPost
  exact ⟨hPda,
    ⟨src', hSrcC, hSrcInit, hSrcOwn, not_owned_by_of_splOwner hProgNeSpl hSrcOwn, hSrcSz, hSrcM, hSrcO, hSrcSt, hSrcD, hSrcN, hSrcLe, hSrcAmt⟩,
    ⟨dst', hDstC, hDstInit, hDstOwn, not_owned_by_of_splOwner hProgNeSpl hDstOwn, hDstSz, hDstM, hDstO, hDstSt, hDstD, hDstN, hDstOv, hDstAmt⟩,
    hUnch, hNoNew, hNoNone⟩

end LeanSVM.Verify

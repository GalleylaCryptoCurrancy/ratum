/-
  LeanSVM.Verify.TypedAccounts
  Declarative Account Unpacking + Pure-Chain Transition Lifting (`check*`, `unpack1..unpack4`,
  `TxSlotBundle` lifters, and `svm_accounts` macro/elaborator).
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]`).
-/
import Lean
import LeanSVM.Verify.TypedStruct

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Zero-Overhead Runtime Slot Checks & `unpack1..unpack4` -/

@[inline] def checkSigner (acc : AccountView) (err : UInt64 := Err.missingRequiredSignature) : SolanaM Unit := AccountView.requireSigner acc err
@[inline] def checkWritable (acc : AccountView) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := AccountView.requireWritable acc err
@[inline] def checkExecutable (acc : AccountView) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  let ok ← AccountView.isExecutable acc
  SolanaM.require ok err
@[inline] def checkOwned (acc : AccountView) (progId : Ptr) (exactLen : UInt64) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr acc) progId Err.illegalOwner; let dlen ← AccountView.dataLen acc; SolanaM.require (dlen == exactLen) Err.invalidAccountData
@[inline] def checkMagic (acc : AccountView) (magic : UInt32) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  let m ← AccountView.readDataU32 acc 0; SolanaM.require (m == magic) err
@[inline] def checkOwnedMagic (acc : AccountView) (progId : Ptr) (exactLen : UInt64) (magic : UInt32) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := do
  checkOwned acc progId exactLen; checkMagic acc magic err
@[inline] def checkUninit (acc : AccountView) : SolanaM Unit :=
  checkMagic acc 0
@[inline] def checkUninitErr (acc : AccountView) (err : UInt64 := Err.accountAlreadyInitialized) : SolanaM Unit :=
  checkMagic acc 0 err
@[inline] def unpack1 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict1 input dupErr
@[inline] def unpack2 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict2 input dupErr
@[inline] def unpack3 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict3 input dupErr
@[inline] def unpack4 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict4 input dupErr
@[inline] def unpack5 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict5 input dupErr
@[inline] def unpack6 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict6 input dupErr
@[inline] def unpack7 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict7 input dupErr
@[inline] def unpack8 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict8 input dupErr

/-! ### 2. `TxSlotBundle` Construction & 1-Call Slot-Check Lifters -/

def mkStrictBundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (hB : AgaveTxBounds c metas signers ix) (hLen : k ≤ metas.length)
    (hNd : ∀ i : Fin k, ((txAccSpecs c metas signers)[i.val]'(by rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt hLen)).isDup = false) :
    TxSlotBundle c metas signers ix progId k := ⟨hB, hLen, fun _ => true, fun i _ => hNd i⟩

namespace TxSlotBundle
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

theorem lift_progId : readPubkey b.sPre b.progIdPtr = progId := serializeTx_progId_eq c metas signers ix progId b.hB
theorem lift_read_keyPtr {i : Fin k} (hnd : b.nonDup i = true) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := (b.slot_info hnd).2.2.2.1
theorem lift_checkSigner {i : Fin k} (hnd : b.nonDup i = true) {err : UInt64} {s' : SvmState} (h : checkSigner (b.slotPtr i.val) err b.sPre = .ok () s') : b.key i ∈ signers ∧ s' = b.sPre := b.unpack_requireSigner_meta hnd h
theorem lift_checkWritable {i : Fin k} (hnd : b.nonDup i = true) {err : UInt64} {s' : SvmState} (h : checkWritable (b.slotPtr i.val) err b.sPre = .ok () s') : metaIsWritable metas (b.key i) = true ∧ s' = b.sPre := b.unpack_requireWritable_meta hnd h

theorem lift_checkExecutable {i : Fin k} (hnd : b.nonDup i = true) {err : UInt64} {s' : SvmState}
    (h : checkExecutable (b.slotPtr i.val) err b.sPre = .ok () s') :
    (b.acct i).executable = true ∧ s' = b.sPre := by
  unfold checkExecutable AccountView.isExecutable at h
  simp only [bind_ok_iff, rawLoadU8_ok_iff, pure_ok_iff, require_ok_iff] at h
  rcases h with ⟨_, _, ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩, hne, rfl⟩
  have hBnd := b.validInput.slotsValid i.val
    (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt b.hLen)
  unfold ValidAccSlot at hBnd
  have hnd' := b.hNonDup i hnd
  have hIsDup : (b.specs[i.val]'(by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt b.hLen)).isDup = false := hnd'
  rw [hIsDup] at hBnd
  simp only [Bool.false_eq_true, ↓reduceIte] at hBnd
  have hFlds := txAccSpecs_nonDup_fields c metas signers (Nat.lt_of_lt_of_le i.isLt b.hLen) hnd'
  have hEx : b.sPre.readU8 (b.slotPtr i.val + ABI.accIsExecutableOffset) =
      if (b.acct i).executable then 1 else 0 := hBnd.2.2.2.1.trans hFlds.2.2.2.2.2.1
  have hNe0 : b.sPre.readU8 (b.slotPtr i.val + ABI.accIsExecutableOffset) ≠ 0 := bne_iff_ne.mp hne
  rw [hEx] at hNe0
  cases hex : (b.acct i).executable
  · simp [hex] at hNe0
  · exact ⟨rfl, rfl⟩

theorem lift_checkOwned {i : Fin k} (hnd : b.nonDup i = true) {exactLen : UInt64}
    (hPos : 0 < exactLen.toNat) {s' : SvmState}
    (h : checkOwned (b.slotPtr i.val) b.progIdPtr exactLen b.sPre = .ok () s') :
    s' = b.sPre ∧ ∃ a : ChainAcct, c.accts (b.key i) = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ SpanValid (b.dataPtr i.val) exactLen := by
  unfold checkOwned AccountView.dataLen at h; rw [bind_ok_iff] at h
  rcases h with ⟨_, s1, hReq, hLenB⟩
  obtain ⟨hOwn, rfl⟩ := (requireKeyEq_ok_iff _ _ _ b.sPre s1).mp hReq
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, beq_iff_eq] at hLenB
  rcases hLenB with ⟨dlen, _, ⟨rfl, rfl⟩, hEqLen, rfl⟩
  have hI := b.slot_info hnd
  have hSzLt : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hAcctOwn : (b.acct i).owner = progId := by rw [← hI.2.2.2.2.1, hOwn, b.lift_progId]
  have hAcctSz : (b.acct i).data.size = exactLen.toNat := by
    have hEq := congrArg UInt64.toNat (hI.2.2.2.2.2.2.1.symm.trans hEqLen)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hEq; exact hEq
  cases hGet : c.accts (b.key i) with
  | none => have h0 : (b.acct i).data.size = 0 := by unfold acct Chain.acctOrEmpty; rw [hGet]; rfl
            omega
  | some a =>
    have hOr : b.acct i = a := by unfold acct Chain.acctOrEmpty; rw [hGet]
    rw [hOr] at hAcctOwn hAcctSz
    exact ⟨rfl, a, rfl, hAcctOwn, hAcctSz, b.slot_dataSpanValid_of_eq hnd hEqLen⟩

theorem lift_checkMagic {i : Fin k} (hnd : b.nonDup i = true) {magic : UInt32}
    (hGe4 : 4 ≤ (b.acct i).data.size) {err : UInt64} {s' : SvmState}
    (h : checkMagic (b.slotPtr i.val) magic err b.sPre = .ok () s') :
    s' = b.sPre ∧ byteArrayReadU32 (b.acct i).data 0 = magic := by
  unfold checkMagic AccountView.readDataU32 at h
  simp only [bind_ok_iff, rawLoadU32_ok_iff, require_ok_iff, beq_iff_eq] at h
  rcases h with ⟨m, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  have hR32 := serializeTx_slot_readU32 c metas signers ix progId b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd) 0 hGe4
  rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at hR32
  change b.sPre.readU32 (b.dataPtr i.val) = byteArrayReadU32 (b.acct i).data 0 at hR32
  exact ⟨rfl, by rw [← hR32]; exact congrArg b.sPre.readU32 (by dsimp [TxSlotBundle.dataPtr, AccountView.dataPtr]; rw [u64_add_0])⟩

/-- Generalized `checkUninitErr` lifter supporting arbitrary custom `err : UInt64`
    (complements `TxSlotBundle.lift_checkUninit` in `TypedProgram.lean`). -/
theorem lift_checkUninit_err {i : Fin k} (hnd : b.nonDup i = true)
    (hGe4 : 4 ≤ (b.acct i).data.size) {err : UInt64} {s' : SvmState}
    (h : checkUninitErr (b.slotPtr i.val) err b.sPre = .ok () s') :
    s' = b.sPre ∧ byteArrayReadU32 (b.acct i).data 0 = 0 :=
  b.lift_checkMagic hnd hGe4 h

theorem lift_checkOwnedMagic {i : Fin k} (hnd : b.nonDup i = true) {exactLen : UInt64}
    {magic : UInt32} (hGe4 : 4 ≤ exactLen.toNat) {err : UInt64} {s' : SvmState}
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr exactLen magic err b.sPre = .ok () s') :
    s' = b.sPre ∧ ∃ a : ChainAcct, c.accts (b.key i) = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ byteArrayReadU32 a.data 0 = magic ∧
      SpanValid (b.dataPtr i.val) exactLen := by
  unfold checkOwnedMagic at h; rw [bind_ok_iff] at h; rcases h with ⟨_, _, hOwn, hMag⟩
  obtain ⟨rfl, a, hGet, hO, hSz, hSv⟩ := b.lift_checkOwned hnd (by omega) hOwn
  have hOr : b.acct i = a := by unfold acct Chain.acctOrEmpty; rw [hGet]
  obtain ⟨rfl, hM⟩ := b.lift_checkMagic hnd (by rw [hOr, hSz]; exact hGe4) hMag
  rw [hOr] at hM; exact ⟨rfl, a, hGet, hO, hSz, hM, hSv⟩

theorem lift_disj_data {i j : Fin k} (hne : i ≠ j)
    (hndi : b.nonDup i = true) (hndj : b.nonDup j = true) {szI szJ : UInt64}
    (hI : szI.toNat ≤ (b.acct i).data.size) (hJ : szJ.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.dataPtr i.val) szI (b.dataPtr j.val) szJ := by
  have hd := b.disj_data hne hndi hndj
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hSzJ : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hL1 : szI.toNat ≤ (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease).toNat := by
    rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hL2 : szJ.toNat ≤ (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat := by
    rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  unfold spansDisjoint at hd ⊢; rcases hd with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem data_disj_keyPtr {i j : Fin k} (hndi : b.nonDup i = true) (hndj : b.nonDup j = true)
    {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val + off) 32 (AccountView.keyPtr (b.slotPtr j.val)) 32 ∧
    (AccountView.keyPtr (b.slotPtr j.val)).toNat + 32 ≤ 2 ^ 64 := by
  have hI := b.slot_info hndi; have hJ := b.slot_info hndj
  have hKI := keyPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have hDI : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hDO : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨?_, by omega⟩; unfold spansDisjoint; rw [hDO, hKI, h32]
  by_cases hEq : i = j
  · subst hEq; right; omega
  · rcases serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
      (fun he => hEq (Fin.ext he)) (b.hNonDup i hndi) (b.hNonDup j hndj) with h | h
    · left; change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr j.val).toNat at h; omega
    · right; change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr i.val).toNat at h; omega

theorem lift_requireKeyEq_data_key {i j : Fin k} (hndj : b.nonDup j = true)
    {off err : UInt64} {s' : SvmState}
    (h : requireKeyEq (b.dataPtr i.val + off) (AccountView.keyPtr (b.slotPtr j.val)) err b.sPre = .ok () s') :
    readPubkey b.sPre (b.dataPtr i.val + off) = b.key j ∧ s' = b.sPre := by
  rcases (requireKeyEq_ok_iff _ _ err b.sPre s').mp h with ⟨hEq, rfl⟩
  exact ⟨hEq.trans (b.lift_read_keyPtr hndj), rfl⟩

theorem keyPtr_spanValid {i : Fin k} (hnd : b.nonDup i = true) :
    SpanValid (AccountView.keyPtr (b.slotPtr i.val)) 32 := by
  have hI := b.slot_info hnd; have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hKI := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩

theorem inFieldSpan_sub_dirty {i : Fin k} (hnd : b.nonDup i = true) {dirty : List Nat} (hi : i.val ∈ dirty)
    {sz off len x : UInt64} (hSv : SpanValid (b.dataPtr i.val) sz) (hSz : sz.toNat ≤ (b.acct i).data.size)
    (hFit : off.toNat + len.toNat ≤ sz.toNat) (hx : inFieldSpans (b.dataPtr i.val) [⟨off, len⟩] x) :
    b.inDirtyDataSlots dirty x := by
  rcases hx with ⟨g, hg, hx⟩; cases List.mem_singleton.mp hg
  exact ⟨i, hi, hnd, by have hIn := hSv.inSpan_sub hFit hx; unfold inSpan at hIn; unfold inSpanNat; have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega⟩

theorem dirty_of_structWrites {s1 s2 : SvmState} {i : Fin k} (hnd : b.nonDup i = true) {dirty : List Nat}
    (hi : i.val ∈ dirty) {sz : UInt64} (hSv : SpanValid (b.dataPtr i.val) sz) (hSz : sz.toNat ≤ (b.acct i).data.size)
    {allowed : List FieldSpan} (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hW : StructMemWrites (b.dataPtr i.val) allowed s1 s2) : MemStackOr s1 s2 (b.inDirtyDataSlots dirty) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => ⟨i, hi, hnd, by
    have hIn := hSv.inSpan_sub (hFit g hg) hx; unfold inSpan at hIn; unfold inSpanNat
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega⟩) hW

theorem dirty_of_fieldWrite {s1 s2 : SvmState} {i : Fin k} (hnd : b.nonDup i = true) {dirty : List Nat}
    (hi : i.val ∈ dirty) {sz off len : UInt64} (hSv : SpanValid (b.dataPtr i.val) sz) (hSz : sz.toNat ≤ (b.acct i).data.size)
    (hFit : off.toNat + len.toNat ≤ sz.toNat) (hW : StructMemWrites (b.dataPtr i.val) [⟨off, len⟩] s1 s2) :
    MemStackOr s1 s2 (b.inDirtyDataSlots dirty) :=
  MemStackOr.weaken (fun _ => b.inFieldSpan_sub_dirty hnd hi hSv hSz hFit) hW

end TxSlotBundle

theorem spansDisjoint_sub_left {b1 l1 o1 w1 b2 l2 : UInt64} (hv : SpanValid b1 l1)
    (hfit : o1.toNat + w1.toNat ≤ l1.toNat) (hd : spansDisjoint b1 l1 b2 l2) :
    spansDisjoint (b1 + o1) w1 b2 l2 := by
  have ⟨hAdd, _, _⟩ := hv.field_noWrap hfit; unfold spansDisjoint at hd ⊢; rw [hAdd]
  rcases hd with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem readPubkey_eq_of_memStackOr_span {s1 s2 : SvmState} {pk base sz : Ptr}
    (hvPk : SpanValid pk 32) (hDisj : spansDisjoint pk 32 base sz)
    (hMem : MemStackOr s1 s2 (inSpan base sz)) : readPubkey s2 pk = readPubkey s1 pk := by
  have h := hMem.readPubkey_outside hvPk (off := 0) (by decide)
    (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj) (by rwa [u64_add_0] at hx))
  rwa [u64_add_0] at h

theorem readPubkey_eq_of_structWrites_disj {s1 s2 : SvmState} {pk base sz : Ptr}
    {allowed : List FieldSpan} (hvPk : SpanValid pk 32) (hv : SpanValid base sz)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat) (hDisj : spansDisjoint pk 32 base sz)
    (hW : StructMemWrites base allowed s1 s2) : readPubkey s2 pk = readPubkey s1 pk := by
  have h := (accUnch_of_structWrites_disj hvPk hv hFit hDisj hW).readPubkey hvPk (off := 0) (by decide)
  rw [u64_add_0] at h; exact h.symm

/-! ### 3. `unpack1..unpack4` Bundle Lifters -/

private theorem nonDup_of_specs {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {k : Nat}
    (hk : k ≤ (txAccSpecs c metas signers).length)
    (hAll : ∀ j : Nat, (hj : j < k) → ((txAccSpecs c metas signers)[j]'(by
      rw [txAccSpecs_length] at hk ⊢; exact Nat.lt_of_lt_of_le hj hk)).isDup = false) :
    ∃ b : TxSlotBundle c metas signers ix progId k, (∀ i, b.nonDup i = true) :=
  ⟨mkStrictBundle hB (by rw [txAccSpecs_length] at hk; exact hk) (fun i => hAll i.val i.isLt), fun _ => rfl⟩

theorem unpack1_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack1 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 1, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, m0⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict1_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0); exact ⟨rfl, b, hnd, rfl, rfl, rfl⟩

theorem unpack2_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack2 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 2, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, m0, m1⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict2_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl⟩

theorem unpack3_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack3 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 3, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, m0, m1, m2⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict3_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack4_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack4 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 4, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict4_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack5_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 a4 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack5 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 5, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict5_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack6_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack6 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 6, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ a5 = b.slotPtr 5 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict6_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack7_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack7 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, a6, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 7, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ a5 = b.slotPtr 5 ∧ a6 = b.slotPtr 6 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5, m6⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict7_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5 | 6, _ => m6); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack8_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack8 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 8, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ a5 = b.slotPtr 5 ∧ a6 = b.slotPtr 6 ∧ a7 = b.slotPtr 7 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5, m6, m7⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict8_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5 | 6, _ => m6 | 7, _ => m7); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3b. Selective Non-Dup / `resolveDup` Bundle Builders & `parse1..parse8` Lifters -/

def mkCanonBundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (hB : AgaveTxBounds c metas signers ix) (hLen : k ≤ metas.length) :
    TxSlotBundle c metas signers ix progId k :=
  ⟨hB, hLen,
   fun i => !((txAccSpecs c metas signers)[i.val]'(by rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt hLen)).isDup,
   fun i h => by simp at h; exact h⟩

theorem lift_requireNonDup_canon {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (hB : AgaveTxBounds c metas signers ix) (hLen : k ≤ metas.length)
    (i : Fin k) {err : UInt64} {s' : SvmState}
    (h : requireNonDup ((mkCanonBundle (progId := progId) hB hLen).slotPtr i.val) err
           (mkCanonBundle (progId := progId) hB hLen).sPre = .ok () s') :
    s' = (mkCanonBundle (progId := progId) hB hLen).sPre ∧
    (mkCanonBundle (progId := progId) hB hLen).nonDup i = true := by
  obtain ⟨hMark, rfl⟩ := (requireNonDup_ok_iff _ err _ s').mp h
  have hnd := nonDup_of_marker_on_validInput (mkCanonBundle (progId := progId) hB hLen).validInput
    (by rw [TxSlotBundle.specs, txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt hLen) hMark
  exact ⟨rfl, by simp only [mkCanonBundle, Bool.not_eq_true']; exact hnd⟩

theorem lift_resolveDup_canon {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (hB : AgaveTxBounds c metas signers ix) (hLen : k ≤ metas.length)
    (j prev : Fin k) {err : UInt64} {res : AccountView} {s' : SvmState}
    (h : AccountView.resolveDup
           ((mkCanonBundle (progId := progId) hB hLen).slotPtr j.val)
           (UInt8.ofNat prev.val)
           ((mkCanonBundle (progId := progId) hB hLen).slotPtr prev.val)
           err (mkCanonBundle (progId := progId) hB hLen).sPre = .ok res s') :
    s' = (mkCanonBundle (progId := progId) hB hLen).sPre ∧
    ∃ idx : Fin k,
      (idx.val = j.val ∨ idx.val = prev.val) ∧
      res = (mkCanonBundle (progId := progId) hB hLen).slotPtr idx.val ∧
      (mkCanonBundle (progId := progId) hB hLen).nonDup idx = true ∧
      (mkCanonBundle (progId := progId) hB hLen).key idx =
        (mkCanonBundle (progId := progId) hB hLen).key j := by
  obtain ⟨hs', idxNat, _, hCases, hRes, hndIdx, hKeyEq⟩ :=
    resolveDup_txAccSpecs_ok hB rfl
      (Nat.lt_of_lt_of_le j.isLt hLen) (Nat.lt_of_lt_of_le prev.isLt hLen) h
  have hidxK : idxNat < k := by
    rcases hCases with rfl | rfl
    · exact j.isLt
    · exact prev.isLt
  refine ⟨hs', ⟨idxNat, hidxK⟩, hCases, hRes, by simp [mkCanonBundle, hndIdx], hKeyEq⟩

theorem parse1_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse1 ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ hLen : 1 ≤ metas.length,
      a0 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 0 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO (mkCanonBundle (progId := progId) hB hLen).specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = (mkCanonBundle (progId := progId) hB hLen).progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parse1_ok h
  exact ⟨rfl, by rw [txAccSpecs_length] at hL; exact hL, rfl, rfl, rfl⟩

theorem parse2_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 a1 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse2 ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, a1, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ hLen : 2 ≤ metas.length,
      a0 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 0 ∧
      a1 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 1 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO (mkCanonBundle (progId := progId) hB hLen).specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = (mkCanonBundle (progId := progId) hB hLen).progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parse2_ok h
  exact ⟨rfl, by rw [txAccSpecs_length] at hL; exact hL, rfl, rfl, rfl, rfl⟩

theorem parse3_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 a1 a2 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse3 ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ hLen : 3 ≤ metas.length,
      a0 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 0 ∧
      a1 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 1 ∧
      a2 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 2 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO (mkCanonBundle (progId := progId) hB hLen).specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = (mkCanonBundle (progId := progId) hB hLen).progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parse3_ok h
  exact ⟨rfl, by rw [txAccSpecs_length] at hL; exact hL, rfl, rfl, rfl, rfl, rfl⟩

theorem parse4_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 a1 a2 a3 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse4 ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ hLen : 4 ≤ metas.length,
      a0 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 0 ∧
      a1 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 1 ∧
      a2 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 2 ∧
      a3 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 3 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO (mkCanonBundle (progId := progId) hB hLen).specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = (mkCanonBundle (progId := progId) hB hLen).progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parse4_ok h
  exact ⟨rfl, by rw [txAccSpecs_length] at hL; exact hL, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parse5_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 a1 a2 a3 a4 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse5 ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ hLen : 5 ≤ metas.length,
      a0 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 0 ∧
      a1 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 1 ∧
      a2 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 2 ∧
      a3 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 3 ∧
      a4 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 4 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO (mkCanonBundle (progId := progId) hB hLen).specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = (mkCanonBundle (progId := progId) hB hLen).progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parse5_ok h
  exact ⟨rfl, by rw [txAccSpecs_length] at hL; exact hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parse6_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 a1 a2 a3 a4 a5 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse6 ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ hLen : 6 ≤ metas.length,
      a0 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 0 ∧
      a1 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 1 ∧
      a2 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 2 ∧
      a3 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 3 ∧
      a4 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 4 ∧
      a5 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 5 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO (mkCanonBundle (progId := progId) hB hLen).specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = (mkCanonBundle (progId := progId) hB hLen).progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parse6_ok h
  exact ⟨rfl, by rw [txAccSpecs_length] at hL; exact hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parse7_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse7 ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, a6, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ hLen : 7 ≤ metas.length,
      a0 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 0 ∧
      a1 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 1 ∧
      a2 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 2 ∧
      a3 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 3 ∧
      a4 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 4 ∧
      a5 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 5 ∧
      a6 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 6 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO (mkCanonBundle (progId := progId) hB hLen).specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = (mkCanonBundle (progId := progId) hB hLen).progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parse7_ok h
  exact ⟨rfl, by rw [txAccSpecs_length] at hL; exact hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem parse8_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : Input.parse8 ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ hLen : 8 ≤ metas.length,
      a0 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 0 ∧
      a1 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 1 ∧
      a2 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 2 ∧
      a3 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 3 ∧
      a4 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 4 ∧
      a5 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 5 ∧
      a6 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 6 ∧
      a7 = (mkCanonBundle (progId := progId) hB hLen).slotPtr 7 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO (mkCanonBundle (progId := progId) hB hLen).specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = (mkCanonBundle (progId := progId) hB hLen).progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parse8_ok h
  exact ⟨rfl, by rw [txAccSpecs_length] at hL; exact hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 4. Declarative `svm_accounts` Macro & Elaborator -/

syntax svmSlotErr := &"err" colGt term:arg
syntax svmSlotValAndErr := term:arg (colGt svmSlotErr)?
syntax svmSlotAttr := ident (colGt (svmSlotErr <|> svmSlotValAndErr))?
syntax svmSlotDecl := optional("|") ident ":" sepBy1(svmSlotAttr, ",")
syntax svmDupErrParen := "(" &"dupErr" ":=" term ")"
syntax svmDupErrBare  := &"dupErr" ":=" term:arg
syntax svmDupErrOpt   := svmDupErrParen <|> svmDupErrBare
syntax (name := svmAccountsCmd) (docComment)? "svm_accounts " ident (colGt svmDupErrOpt)? " where " (colGt svmSlotDecl)+ : command

section Meta
open Lean Elab Command

private structure SlotSpec where
  name : Name
  isSigner : Bool := false
  signerErr? : Option Term := none
  isWrt : Bool := false
  wrtErr? : Option Term := none
  isExec : Bool := false
  execErr? : Option Term := none
  ownedSz? : Option Term := none
  magic? : Option Term := none
  isUninit : Bool := false
  magicErr? : Option Term := none
  dupOfRef? : Option Term := none
  dupOf? : Option Nat := none
  dupErr? : Option Term := none
  deriving Inhabited

private def mkAP (s : String) : Ident := mkIdent (Name.mkSimple s)
private def mkAF (f : Name) (sfx : String) : Ident := mkAP (f.toString ++ sfx)

private def parseOptErr (opt : Syntax) : Option Term :=
  if opt.isNone then none else some ⟨opt[0][1]⟩

private def parseDupErrOpt (opt : Syntax) : CommandElabM Term := do
  if opt.isNone then `(LeanSVM.Err.invalidAccountData)
  else
    let node := opt[0][0]
    if node.isOfKind ``svmDupErrParen then pure ⟨node[3]⟩
    else if node.isOfKind ``svmDupErrBare then pure ⟨node[2]⟩
    else throwErrorAt opt "invalid `dupErr` option"

private def parseSlotAttrs (slotName : Name) (attrs : Array Syntax) : CommandElabM SlotSpec := do
  let mut sp : SlotSpec := { name := slotName }
  for a in attrs do
    let attrName := a[0].getId.toString
    let (arg?, err?) : Option Term × Option Term :=
      if a[1].isNone then (none, none)
      else
        let tail := a[1][0]
        if tail.isOfKind ``svmSlotErr then (none, some ⟨tail[1]⟩)
        else (some ⟨tail[0]⟩, parseOptErr tail[1])
    match attrName with
    | "readonly" | "readOnly" | "any" => pure ()
    | "signer"     => sp := { sp with isSigner := true, signerErr? := err? }
    | "writable"   => sp := { sp with isWrt := true, wrtErr? := err? }
    | "executable" => sp := { sp with isExec := true, execErr? := err? }
    | "uninit"     => sp := { sp with magic? := some (Syntax.mkNumLit "0"), isUninit := true, magicErr? := err? }
    | "owned" =>
      match arg? with
      | some sz => sp := { sp with ownedSz? := some sz }
      | none    => throwErrorAt a "`owned` needs size"
    | "magic" =>
      match arg? with
      | some mg => sp := { sp with magic? := some mg, isUninit := false, magicErr? := err? }
      | none    => throwErrorAt a "`magic` needs magic"
    | "dup_of" =>
      match arg? with
      | some ref => sp := { sp with dupOfRef? := some ref, dupErr? := err? }
      | none     => throwErrorAt a "`dup_of` needs target slot index or name"
    | s => throwErrorAt a s!"unknown attribute `{s}`"
  if sp.magic?.isSome && sp.ownedSz?.isNone then
    throwError "`magic`/`uninit` requires `owned <size>`"
  pure sp

private def resolveDupRefs (rawSlots : Array SlotSpec) : CommandElabM (Array SlotSpec) := do
  let mut resolved : Array SlotSpec := #[]
  for idx in [0 : rawSlots.size] do
    let sp := rawSlots[idx]!
    match sp.dupOfRef? with
    | none => resolved := resolved.push sp
    | some ref =>
      let prevIdx ←
        match ref.raw.isNatLit? with
        | some n => pure n
        | none =>
          if ref.raw.isIdent then
            let target := ref.raw.getId
            let found := (Array.range idx).findSome? fun j =>
              if resolved[j]!.name == target then some j else none
            match found with
            | some j => pure j
            | none => throwErrorAt ref s!"`dup_of {target}` must refer to an earlier slot"
          else throwErrorAt ref "`dup_of` requires a numeric index or earlier slot name"
      if prevIdx >= idx then
        throwErrorAt ref s!"`dup_of {prevIdx}` must refer strictly to an earlier slot (< {idx})"
      if resolved[prevIdx]!.dupOf?.isSome then
        throwErrorAt ref s!"`dup_of {prevIdx}` cannot chain onto another `dup_of` slot"
      resolved := resolved.push { sp with dupOf? := some prevIdx }
  pure resolved

private def mkTupleL : List Ident → CommandElabM Term | [] => `(Unit) | [x] => pure (x : Term) | x :: xs => do `(($x, $(← mkTupleL xs)))
private def mkTuplePat : List Ident → CommandElabM (TSyntax `rcasesPat) | [] => `(rcasesPat| _) | [x] => `(rcasesPat| $x:ident) | x :: xs => do `(rcasesPat| ⟨$x:ident, $(← mkTuplePat xs)⟩)
private def mkRflPat : Nat → CommandElabM (TSyntax `rcasesPat)
  | 0 | 1 => `(rcasesPat| $(mkAP "rfl"):ident)
  | n + 1 => do `(rcasesPat| ⟨$(mkAP "rfl"):ident, $(← mkRflPat n)⟩)

private def pushSlotCheckStmts (sp : SlotSpec) (ai pidId : Ident)
    (chkStmts : Array (TSyntax `Lean.Parser.Term.doSeqItem)) :
    CommandElabM (Array (TSyntax `Lean.Parser.Term.doSeqItem)) := do
  let mut stmts := chkStmts
  if sp.isSigner then
    stmts := stmts.push <| ← match sp.signerErr? with
      | some e => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkSigner $ai $e)
      | none   => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkSigner $ai)
  if sp.isWrt then
    stmts := stmts.push <| ← match sp.wrtErr? with
      | some e => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkWritable $ai $e)
      | none   => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkWritable $ai)
  if sp.isExec then
    stmts := stmts.push <| ← match sp.execErr? with
      | some e => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkExecutable $ai $e)
      | none   => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkExecutable $ai)
  match sp.ownedSz?, sp.magic?, sp.isUninit with
  | some sz, _, true =>
    stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkOwned $ai $pidId $sz))
    stmts := stmts.push <| ← match sp.magicErr? with
      | some e => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkUninitErr $ai $e)
      | none   => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkUninit $ai)
  | some sz, some mg, false =>
    stmts := stmts.push <| ← match sp.magicErr? with
      | some e => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkOwnedMagic $ai $pidId $sz $mg $e)
      | none   => `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkOwnedMagic $ai $pidId $sz $mg)
  | some sz, none, false =>
    stmts := stmts.push (← `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkOwned $ai $pidId $sz))
  | _, _, _ => pure ()
  pure stmts

private def peelSlotChecks (sp : SlotSpec) (idx : Nat) (bId hRestId hChkId rflId : Ident)
    (slotFin hndExpr : Term) (hKeyEq? : Option Ident)
    (bArgs : Array Term) (peelTacs : Array (TSyntax `tactic)) :
    CommandElabM (Array Term × Array (TSyntax `tactic)) := do
  let mut args := bArgs; let mut tacs := peelTacs
  let step ← `(tactic| obtain ⟨_, _, $hChkId:ident, $hRestId:ident⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $hRestId)
  let rwKeyIfDup (hHyp : Ident) : CommandElabM (Array (TSyntax `tactic)) := do
    match hKeyEq? with
    | some hk => pure #[← `(tactic| rw [$hk:ident] at $hHyp:ident)]
    | none    => pure #[]
  if sp.isSigner then
    let hSg := mkAP s!"hSg{idx}"; args := args.push hSg
    tacs := tacs ++ #[step, ← `(tactic| obtain ⟨$hSg:ident, $rflId:ident⟩ := ($bId).lift_checkSigner $hndExpr $hChkId)]
      ++ (← rwKeyIfDup hSg)
  if sp.isWrt then
    let hWr := mkAP s!"hWr{idx}"; args := args.push hWr
    tacs := tacs ++ #[step, ← `(tactic| obtain ⟨$hWr:ident, $rflId:ident⟩ := ($bId).lift_checkWritable $hndExpr $hChkId)]
      ++ (← rwKeyIfDup hWr)
  if sp.isExec then
    let hEx := mkAP s!"hEx{idx}"; args := args.push hEx
    tacs := tacs ++ #[step, ← `(tactic| obtain ⟨$hEx:ident, $rflId:ident⟩ := ($bId).lift_checkExecutable $hndExpr $hChkId)]
    if let some hk := hKeyEq? then
      let iLit : Term := Syntax.mkNumLit (toString idx)
      tacs := tacs.push (← `(tactic| have $hEx:ident : (($bId).acct ⟨$iLit, by decide⟩).executable = true := by simpa [LeanSVM.Verify.TxSlotBundle.acct, $hk:ident] using $hEx:ident))
  if let some sz := sp.ownedSz? then
    let ac := mkAP s!"ac{idx}"; let hs := mkAP s!"hSo{idx}"; let ho := mkAP s!"hOw{idx}"
    let hsz := mkAP s!"hSz{idx}"; let hsv := mkAP s!"hSv{idx}"
    if sp.isUninit then
      let hmg := mkAP s!"hMg{idx}"; let hOr := mkAP s!"hOr{idx}"; args := args ++ #[ac, hs, ho, hsz, hsv, hmg]
      let uninitTac ← match sp.magicErr? with
        | some _ => `(tactic| obtain ⟨$rflId:ident, $hmg:ident⟩ := ($bId).lift_checkUninit_err $hndExpr (by rw [$hOr:ident, $hsz:ident]; decide) $hChkId)
        | none   => `(tactic| obtain ⟨$rflId:ident, $hmg:ident⟩ := ($bId).lift_checkMagic $hndExpr (by rw [$hOr:ident, $hsz:ident]; decide) $hChkId)
      tacs := tacs ++ #[step,
        ← `(tactic| obtain ⟨$rflId:ident, $ac:ident, $hs:ident, $ho:ident, $hsz:ident, $hsv:ident⟩ := ($bId).lift_checkOwned (exactLen := $sz) $hndExpr (by decide) $hChkId),
        step,
        ← `(tactic| have $hOr:ident : ($bId).acct $slotFin = $ac := by unfold LeanSVM.Verify.TxSlotBundle.acct LeanSVM.Verify.Chain.acctOrEmpty; rw [$hs:ident]),
        uninitTac,
        ← `(tactic| rw [$hOr:ident] at $hmg:ident)] ++ (← rwKeyIfDup hs)
    else if sp.magic?.isSome then
      let hmg := mkAP s!"hMg{idx}"; args := args ++ #[ac, hs, ho, hsz, hsv, hmg]
      tacs := tacs ++ #[step,
        ← `(tactic| obtain ⟨$rflId:ident, $ac:ident, $hs:ident, $ho:ident, $hsz:ident, $hmg:ident, $hsv:ident⟩ := ($bId).lift_checkOwnedMagic (exactLen := $sz) $hndExpr (by decide) $hChkId)]
        ++ (← rwKeyIfDup hs)
    else
      args := args ++ #[ac, hs, ho, hsz, hsv]
      tacs := tacs ++ #[step,
        ← `(tactic| obtain ⟨$rflId:ident, $ac:ident, $hs:ident, $ho:ident, $hsz:ident, $hsv:ident⟩ := ($bId).lift_checkOwned (exactLen := $sz) $hndExpr (by decide) $hChkId)]
        ++ (← rwKeyIfDup hs)
  pure (args, tacs)

@[command_elab svmAccountsCmd] def elabSvmAccounts : CommandElab := fun stx => do
  let accsId : Ident := ⟨stx[2]⟩; let dupErr ← parseDupErrOpt stx[3]; let decls := stx[5].getArgs; let k := decls.size
  if k == 0 || k > 8 then throwErrorAt stx s!"svm_accounts supports 1..8 slots (got {k})"
  let rawSlots ← decls.mapM fun d => parseSlotAttrs d[1].getId d[3].getSepArgs
  let slots ← resolveDupRefs rawSlots
  let hasDup := slots.any fun sp => sp.dupOf?.isSome
  let aIds := (Array.range k).map fun i => mkAP s!"a{i}"; let ixId := mkAP "ixS"; let pidId := mkAP "pid"; let inId := mkAP "input"
  let pat ← mkTupleL (aIds.toList ++ [ixId, pidId]); let mut retTy ← `(LeanSVM.ByteSlice × LeanSVM.Ptr)
  for _ in [0:k] do retTy ← `(LeanSVM.AccountView × $retTy)
  let mut chkStmts : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[]
  if !hasDup then
    chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| let $pat:term ← ($(mkIdent (`LeanSVM.Verify ++ Name.mkSimple s!"unpack{k}")) $inId $dupErr)))
  else
    chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| let $pat:term ← ($(mkIdent (`LeanSVM.Input ++ Name.mkSimple s!"parse{k}")) $inId)))
    for idx in [0:k] do
      let sp := slots[idx]!; let ai := aIds[idx]!
      match sp.dupOf? with
      | none => chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| LeanSVM.requireNonDup $ai $dupErr))
      | some prevIdx =>
        let pLit : Term := Syntax.mkNumLit (toString prevIdx); let sErr := sp.dupErr?.getD dupErr
        chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| let $ai:ident ← LeanSVM.AccountView.resolveDup $ai (UInt8.ofNat $pLit) $(aIds[prevIdx]!) $sErr))
  for idx in [0:k] do
    chkStmts ← pushSlotCheckStmts slots[idx]! aIds[idx]! pidId chkStmts
  chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| return $pat)); elabCommand (← `(command| namespace $accsId))
  let unpackId := mkAP "unpack"; let bundleId := mkAP "Bundle"; let kLit : Term := Syntax.mkNumLit (toString k)
  elabCommand (← `(command| @[inline] def $unpackId ($inId : LeanSVM.Ptr) : LeanSVM.SolanaM $retTy := do $[$chkStmts]*))
  let cId := mkAP "c"; let mId := mkAP "metas"; let sgId := mkAP "signers"; let ixArgId := mkAP "ix"; let progId := mkAP "progId"; let txId := mkAP "tx"; let ndId := mkAP "allNonDup"
  let mkSB := fun (nm : Ident) (ty : Term) => `(Lean.Parser.Command.structSimpleBinder| $nm:ident : $ty)
  let mut bFields := #[← mkSB txId (← `(LeanSVM.Verify.TxSlotBundle $cId $mId $sgId $ixArgId $progId $kLit))]
  if !hasDup then
    bFields := bFields.push (← mkSB ndId (← `(∀ i : Fin $kLit, LeanSVM.Verify.TxSlotBundle.nonDup $txId i = true)))
  else
    for idx in [0:k] do
      let sp := slots[idx]!; let iLit : Term := Syntax.mkNumLit (toString idx); let finT ← `(⟨$iLit, by decide⟩)
      match sp.dupOf? with
      | none => bFields := bFields.push (← mkSB (mkAF sp.name "_nonDup") (← `(LeanSVM.Verify.TxSlotBundle.nonDup $txId $finT = true)))
      | some prevIdx =>
        let pLit : Term := Syntax.mkNumLit (toString prevIdx); let cIdNm := mkAF sp.name "Canon"
        bFields := bFields ++ #[
          ← mkSB cIdNm (← `(Fin $kLit)),
          ← mkSB (mkAF sp.name "_canon_cases") (← `(($cIdNm).val = $iLit ∨ ($cIdNm).val = $pLit)),
          ← mkSB (mkAF sp.name "_canon_nonDup") (← `(LeanSVM.Verify.TxSlotBundle.nonDup $txId $cIdNm = true)),
          ← mkSB (mkAF sp.name "_canon_key") (← `(LeanSVM.Verify.TxSlotBundle.key $txId $cIdNm = LeanSVM.Verify.TxSlotBundle.key $txId $finT))]
  for idx in [0:k] do
    let sp := slots[idx]!; let iLit : Term := Syntax.mkNumLit (toString idx); let finT ← `(⟨$iLit, by decide⟩)
    let dataIdxT : Term ← if sp.dupOf?.isSome then `(($(mkAF sp.name "Canon")).val) else pure iLit
    if sp.isSigner then bFields := bFields.push (← mkSB (mkAF sp.name "_signer") (← `(LeanSVM.Verify.TxSlotBundle.key $txId $finT ∈ $sgId)))
    if sp.isWrt then bFields := bFields.push (← mkSB (mkAF sp.name "_writable") (← `(LeanSVM.Verify.metaIsWritable $mId (LeanSVM.Verify.TxSlotBundle.key $txId $finT) = true)))
    if sp.isExec then bFields := bFields.push (← mkSB (mkAF sp.name "_isExecutable") (← `(LeanSVM.Verify.ChainAcct.executable (($cId).acctOrEmpty (LeanSVM.Verify.TxSlotBundle.key $txId $finT)) = true)))
    if let some sz := sp.ownedSz? then
      let ac := mkAF sp.name "Acct"
      bFields := bFields ++ #[← mkSB ac (← `(LeanSVM.Verify.ChainAcct)), ← mkSB (mkAF sp.name "_some") (← `(($cId).accts (LeanSVM.Verify.TxSlotBundle.key $txId $finT) = some $ac)), ← mkSB (mkAF sp.name "_owner") (← `(LeanSVM.Verify.ChainAcct.owner $ac = $progId)), ← mkSB (mkAF sp.name "_size") (← `((LeanSVM.Verify.ChainAcct.data $ac).size = ($sz).toNat)), ← mkSB (mkAF sp.name "_spanValid") (← `(LeanSVM.Verify.SpanValid (LeanSVM.Verify.TxSlotBundle.dataPtr $txId $dataIdxT) $sz))]
      if let some mg := sp.magic? then bFields := bFields.push (← mkSB (mkAF sp.name "_magic") (← `(LeanSVM.Verify.byteArrayReadU32 (LeanSVM.Verify.ChainAcct.data $ac) 0 = $mg)))
  elabCommand (← `(command| structure $bundleId ($cId : LeanSVM.Verify.Chain) ($mId : List LeanSVM.Verify.TxAccMeta) ($sgId : List LeanSVM.Verify.Pubkey) ($ixArgId : ByteArray) ($progId : LeanSVM.Verify.Pubkey) where $[$bFields]*))
  elabCommand (← `(command| namespace $bundleId)); let uId := mkAP "u"
  for idx in [0:k] do
    let sp := slots[idx]!; let iLit : Term := Syntax.mkNumLit (toString idx)
    let slotIdxT : Term ← if sp.dupOf?.isSome then `(($(uId).$(mkAF sp.name "Canon")).val) else pure iLit
    elabCommand (← `(command| def $(mkAF sp.name "Ptr") {c m sg ix p} ($uId : $bundleId c m sg ix p) : LeanSVM.Ptr := ($uId).tx.slotPtr $slotIdxT))
    elabCommand (← `(command| def $(mkAF sp.name "Data") {c m sg ix p} ($uId : $bundleId c m sg ix p) : LeanSVM.Ptr := ($uId).tx.dataPtr $slotIdxT))
    elabCommand (← `(command| def $(mkAF sp.name "Key") {c m sg ix p} ($uId : $bundleId c m sg ix p) : LeanSVM.Verify.Pubkey := ($uId).tx.key ⟨$iLit, by decide⟩))
    if sp.isExec then
      elabCommand (← `(command| abbrev $(mkAF sp.name "_executable") {c m sg ix p} ($uId : $bundleId c m sg ix p) := ($uId).$(mkAF sp.name "_isExecutable")))
  if !hasDup then
    elabCommand (← `(command| theorem $(mkAP "disj_data") {c m sg ix p} ($uId : $bundleId c m sg ix p) {$(mkAP "i") $(mkAP "j") : Fin $kLit} (hne : $(mkAP "i") ≠ $(mkAP "j")) {$(mkAP "szI") $(mkAP "szJ") : UInt64} (hI : ($(mkAP "szI")).toNat ≤ (($uId).tx.acct $(mkAP "i")).data.size) (hJ : ($(mkAP "szJ")).toNat ≤ (($uId).tx.acct $(mkAP "j")).data.size) : LeanSVM.Verify.spansDisjoint (($uId).tx.dataPtr ($(mkAP "i")).val) $(mkAP "szI") (($uId).tx.dataPtr ($(mkAP "j")).val) $(mkAP "szJ") := ($uId).tx.lift_disj_data hne (($uId).allNonDup $(mkAP "i")) (($uId).allNonDup $(mkAP "j")) hI hJ))
  else
    elabCommand (← `(command| theorem $(mkAP "disj_data") {c m sg ix p} ($uId : $bundleId c m sg ix p) {$(mkAP "i") $(mkAP "j") : Fin $kLit} (hne : $(mkAP "i") ≠ $(mkAP "j")) (hndi : ($uId).tx.nonDup $(mkAP "i") = true) (hndj : ($uId).tx.nonDup $(mkAP "j") = true) {$(mkAP "szI") $(mkAP "szJ") : UInt64} (hI : ($(mkAP "szI")).toNat ≤ (($uId).tx.acct $(mkAP "i")).data.size) (hJ : ($(mkAP "szJ")).toNat ≤ (($uId).tx.acct $(mkAP "j")).data.size) : LeanSVM.Verify.spansDisjoint (($uId).tx.dataPtr ($(mkAP "i")).val) $(mkAP "szI") (($uId).tx.dataPtr ($(mkAP "j")).val) $(mkAP "szJ") := ($uId).tx.lift_disj_data hne hndi hndj hI hJ))
  elabCommand (← `(command| theorem $(mkAP "commit_untouched") {c m sg ix p} ($uId : $bundleId c m sg ix p) {s0 sPost : LeanSVM.SvmState} (hs0 : s0.mem = ($uId).tx.sPre.mem) {dirty : List Nat} (hFrame : LeanSVM.Verify.MemStackOr s0 sPost (($uId).tx.inDirtyDataSlots dirty)) {key : LeanSVM.Verify.Pubkey} (hNotDirty : ∀ i : Fin $kLit, ($uId).tx.key i = key → i.val ∉ dirty) (hNotNew : c.accts key = none → LeanSVM.Verify.metaIsWritable m key = false) : (LeanSVM.Verify.commitTx c m sg sPost).accts key = c.accts key := ($uId).tx.commitTx_untouched_of_memStackOr hs0 (hFrame.weaken fun _ => ($uId).tx.inDirtyDataSlots_sub_inDirtySlots) (fun i _ => hNotDirty i) hNotNew))
  elabCommand (← `(command| end $bundleId))
  let hBId := mkAP "hB"; let hId := mkAP "h"; let s'Id := mkAP "s'"; let bId := mkAP "b"; let hndId := mkAP "hnd"; let hRestId := mkAP "hRest"; let hChkId := mkAP "hChk"; let hLenId := mkAP "hLen"
  let eqTerms ← (Array.range k).mapM fun idx => do
    let ai : Ident := aIds[idx]!; let sp := slots[idx]!
    if sp.dupOf?.isSome then `($ai = ($uId).$(mkAF sp.name "Ptr"))
    else `($ai = ($uId).tx.slotPtr $(Syntax.mkNumLit (toString idx)))
  let eqConj ← eqTerms.foldrM (init := ← `($ixId = { ptr := LeanSVM.Verify.afterAccsPtr LeanSVM.ACC_MEM_LO ($uId).tx.specs + 8, len := UInt64.ofNat ($ixArgId).size } ∧ $pidId = ($uId).tx.progIdPtr)) fun e acc => `($e ∧ $acc)
  let bPat ← mkTuplePat ((Array.range (k + 2)).map fun i => mkAP s!"r{i}").toList
  let rflId := mkAP "rfl"; let hTupId := mkAP "hTup"; let hParseId := mkAP "hParse"
  let introTerms : Array Term := (aIds ++ #[ixId, pidId, s'Id, hId]).map fun (i : Ident) => (i : Term)
  let mut peelTacs : Array (TSyntax `tactic) := #[
    ← `(tactic| intro $[$introTerms]*), ← `(tactic| unfold $unpackId at $hId:ident),
    ← `(tactic| obtain ⟨$bPat, _, $hParseId:ident, $hRestId:ident⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $hId)]
  let mut bArgs : Array Term := #[]
  if !hasDup then
    let mut obtPat ← `(rcasesPat| $rflId:ident)
    for _ in [0 : k + 1] do obtPat ← `(rcasesPat| ⟨$rflId:ident, $obtPat⟩)
    obtPat ← `(rcasesPat| ⟨$rflId:ident, ⟨$bId:ident, ⟨$hndId:ident, $obtPat⟩⟩⟩)
    let unpackLft := mkIdent (`LeanSVM.Verify ++ Name.mkSimple s!"unpack{k}_bundle")
    peelTacs := peelTacs ++ #[
      ← `(tactic| obtain $obtPat := $unpackLft $hBId $hParseId),
      ← `(tactic| dsimp only at $hRestId:ident)]
    bArgs := #[hndId]
    for idx in [0:k] do
      let iLit : Term := Syntax.mkNumLit (toString idx)
      let slotFin ← `(⟨$iLit, by decide⟩)
      let hndExpr ← `(($hndId $slotFin))
      (bArgs, peelTacs) ← peelSlotChecks slots[idx]! idx bId hRestId hChkId rflId slotFin hndExpr none bArgs peelTacs
  else
    let mut obtPat ← `(rcasesPat| $rflId:ident)
    for _ in [0 : k + 1] do obtPat ← `(rcasesPat| ⟨$rflId:ident, $obtPat⟩)
    obtPat ← `(rcasesPat| ⟨$rflId:ident, ⟨$hLenId:ident, $obtPat⟩⟩)
    let parseLft := mkIdent (`LeanSVM.Verify ++ Name.mkSimple s!"parse{k}_bundle")
    peelTacs := peelTacs ++ #[
      ← `(tactic| obtain $obtPat := $parseLft $hBId $hParseId),
      ← `(tactic| dsimp only at $hRestId:ident),
      ← `(tactic| let $bId:ident := LeanSVM.Verify.mkCanonBundle (progId := $progId) $hBId $hLenId)]
    let mut slotCtx : Array (Term × Term × Option Ident) := #[]
    for idx in [0:k] do
      let sp := slots[idx]!; let iLit : Term := Syntax.mkNumLit (toString idx)
      match sp.dupOf? with
      | none =>
        let hNd := mkAP s!"hNd{idx}"; bArgs := bArgs.push hNd
        peelTacs := peelTacs ++ #[
          ← `(tactic| obtain ⟨_, _, $hChkId:ident, $hRestId:ident⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $hRestId),
          ← `(tactic| obtain ⟨$rflId:ident, $hNd:ident⟩ := LeanSVM.Verify.lift_requireNonDup_canon $hBId $hLenId ⟨$iLit, by decide⟩ $hChkId)]
        slotCtx := slotCtx.push (← `(⟨$iLit, by decide⟩), hNd, none)
      | some prevIdx =>
        let pLit : Term := Syntax.mkNumLit (toString prevIdx)
        let rDup := mkAP s!"rDup{idx}"; let idxVar := mkAP s!"idx{idx}"; let hCases := mkAP s!"hCases{idx}"; let hNd := mkAP s!"hNd{idx}"; let hKey := mkAP s!"hKey{idx}"
        bArgs := bArgs ++ #[idxVar, hCases, hNd, hKey]
        peelTacs := peelTacs ++ #[
          ← `(tactic| obtain ⟨$rDup:ident, _, $hChkId:ident, $hRestId:ident⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $hRestId),
          ← `(tactic| obtain ⟨$rflId:ident, $idxVar:ident, $hCases:ident, $rflId:ident, $hNd:ident, $hKey:ident⟩ := LeanSVM.Verify.lift_resolveDup_canon $hBId $hLenId ⟨$iLit, by decide⟩ ⟨$pLit, by decide⟩ $hChkId)]
        slotCtx := slotCtx.push (idxVar, hNd, some hKey)
    for idx in [0:k] do
      let (slotFin, hndExpr, hKeyEq?) := slotCtx[idx]!
      (bArgs, peelTacs) ← peelSlotChecks slots[idx]! idx bId hRestId hChkId rflId slotFin hndExpr hKeyEq? bArgs peelTacs
  let tupPat ← mkRflPat (k + 2); let rfls := Array.replicate (k + 2) (← `(rfl))
  peelTacs := peelTacs ++ #[
    ← `(tactic| obtain ⟨$hTupId:ident, $rflId:ident⟩ := (LeanSVM.Verify.pure_ok_iff _ _ _ _).mp $hRestId),
    ← `(tactic| rcases $hTupId:ident with $tupPat), ← `(tactic| exact ⟨rfl, ⟨$bId, $[$bArgs],*⟩, $[$rfls],*⟩)]
  let mut thmTy ← `(∀ {$ixId : LeanSVM.ByteSlice} {$pidId : LeanSVM.Ptr} {$s'Id : LeanSVM.SvmState},
    $unpackId LeanSVM.ACC_MEM_LO (LeanSVM.Verify.serializeTx $cId $mId $sgId $ixArgId $progId) = .ok $pat $s'Id →
    $s'Id = LeanSVM.Verify.serializeTx $cId $mId $sgId $ixArgId $progId ∧ ∃ $uId:ident : $bundleId $cId $mId $sgId $ixArgId $progId, $eqConj)
  for id in aIds.reverse do thmTy ← `(∀ {$id : LeanSVM.AccountView}, $thmTy)
  elabCommand (← `(command| theorem $(mkAP "unpack_sound") {$cId : LeanSVM.Verify.Chain}
      {$mId : List LeanSVM.Verify.TxAccMeta} {$sgId : List LeanSVM.Verify.Pubkey} {$ixArgId : ByteArray} {$progId : LeanSVM.Verify.Pubkey}
      ($hBId : LeanSVM.Verify.AgaveTxBounds $cId $mId $sgId $ixArgId) : $thmTy := by $[$peelTacs]*))
  elabCommand (← `(command| end $accsId))

end Meta

/-! ### 5. Self-Contained Smoke Tests (Custom Errors, `executable`, `dup_of`, `TypedStruct` Bridges) -/

namespace TypedAccountsSmokeTest

private abbrev ERR_ALREADY_INIT : UInt64 := 4
private abbrev ERR_BAD_MAGIC    : UInt64 := 100
private abbrev ERR_BAD_EXEC     : UInt64 := 101
private abbrev ERR_ALIASED      : UInt64 := 109
private abbrev ERR_ADD_OVERFLOW : UInt64 := 110
private abbrev ERR_SAME_KEY     : UInt64 := 111
private abbrev SMOKE_MAGIC      : UInt32 := 0x58454450

svm_struct SmokeHeader where
  | magic   : u32    @ 0
  | counter : u64    @ 8
  | owner   : pubkey @ 16

private def smokeSlot : TypedArraySlot SmokeHeader := SmokeHeader.toTypedArraySlot

@[inline] private def bumpCounter (p d : Ptr) : SolanaM UInt64 :=
  SmokeHeader.add_counter p d ERR_ADD_OVERFLOW

@[inline] private def checkDistinctOwner (p other : Ptr) : SolanaM Unit :=
  SmokeHeader.require_ne_owner p other ERR_SAME_KEY

private theorem bumpCounter_spec (p d r : UInt64) (s s' : SvmState)
    (hv : SpanValid p SmokeHeader.size) (h : bumpCounter p d s = .ok r s') :
    let st := SmokeHeader.read s p
    SmokeHeader.read s' p = { st with counter := st.counter + d } ∧
    r = st.counter + d := by
  have ⟨hr, hR, _, _, _⟩ := SmokeHeader.read_after_add_counter p d r s s' hv h
  exact ⟨hr, hR⟩

private theorem checkDistinctOwner_iff (p other : Ptr) (s s' : SvmState) :
    checkDistinctOwner p other s = .ok () s' ↔
      (SmokeHeader.read s p).owner ≠ readPubkey s other ∧ s' = s :=
  SmokeHeader.require_ne_owner_ok_iff p other ERR_SAME_KEY s s'

svm_accounts InitSmokeAccs (dupErr := ERR_ALIASED) where
  | payer  : signer
  | target : writable, owned SmokeHeader.size, uninit err ERR_ALREADY_INIT

svm_accounts TradeSmokeAccs dupErr := ERR_ALIASED where
  | dex        : writable, owned SmokeHeader.size, magic SMOKE_MAGIC err ERR_BAD_MAGIC
  | ownerL     : signer
  | matcherPrg : executable err ERR_BAD_EXEC
  | ownerSRaw  : signer, dup_of 1

private theorem tradeSmoke_sound
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {a0 a1 a2 a3 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : TradeSmokeAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧
    ∃ u : TradeSmokeAccs.Bundle c metas signers ix progId,
      a0 = u.dexPtr ∧ a3 = u.ownerSRawPtr ∧
      u.dexAcct.owner = progId ∧ byteArrayReadU32 u.dexAcct.data 0 = SMOKE_MAGIC ∧
      (u.tx.acct ⟨2, by decide⟩).executable = true ∧
      u.ownerSRawKey ∈ signers := by
  obtain ⟨rfl, u, rfl, rfl, rfl, rfl, rfl, rfl⟩ := TradeSmokeAccs.unpack_sound hB h
  exact ⟨rfl, u, rfl, rfl, u.dex_owner, u.dex_magic, u.matcherPrg_executable, u.ownerSRaw_signer⟩

end TypedAccountsSmokeTest

end LeanSVM.Verify

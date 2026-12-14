/-
  Examples.TypedVault
  Certified 2-account + signer Solana Vault program using `svm_struct`, `svm_accounts`,
  and pure-record refinement (`LeanSVM.Verify.TypedStruct` & `TypedAccounts`).
  Accounts: 0. `user : [signer]`, 1. `vault : [writable, owned VaultState.size]`, 2. `receipt : [writable, owned UserReceipt.size]`
  Instructions: `0` Init, `1 + amt` Deposit, `2 + amt` Withdraw.
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify
namespace Examples.TypedVault

abbrev VAULT_MAGIC   : UInt32 := 0x5641554C
abbrev RECEIPT_MAGIC : UInt32 := 0x52435054

/-- Sequential auto-laid-out vault state (size 44: u32 @ 0, u64 @ 4, pubkey @ 12). -/
svm_struct VaultState where
  | magic         : u32
  | totalDeposits : u64
  | authority     : pubkey

/-- Explicit-offset user receipt (size 48: u32 @ 0, u64 @ 8, pubkey @ 16). -/
svm_struct UserReceipt where
  | magic   : u32    @ 0
  | balance : u64    @ 8
  | owner   : pubkey @ 16

/-- Declarative instruction account layout & security checks. -/
svm_accounts VaultAccs where
  | user    : signer
  | vault   : writable, owned VaultState.size
  | receipt : writable, owned UserReceipt.size

@[inline] def processInit (vp rp uk : Ptr) : SolanaM Unit := do
  VaultState.set_magic vp VAULT_MAGIC
  VaultState.set_totalDeposits vp 0
  VaultState.copy_authority vp uk
  UserReceipt.set_magic rp RECEIPT_MAGIC
  UserReceipt.set_balance rp 0
  UserReceipt.copy_owner rp uk

@[inline] def processDeposit (vp rp : Ptr) (amount : UInt64) : SolanaM Unit := do
  let _ ← VaultState.add_totalDeposits vp amount
  let _ ← UserReceipt.add_balance rp amount

@[inline] def processWithdraw (vp rp uk : Ptr) (amount : UInt64) : SolanaM Unit := do
  UserReceipt.require_owner rp uk Err.illegalOwner
  let _ ← UserReceipt.sub_balance rp amount Err.insufficientFunds
  let _ ← VaultState.sub_totalDeposits vp amount Err.insufficientFunds

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (user, vault, receipt, ix, _pid) ← VaultAccs.unpack input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  let vp := AccountView.dataPtr vault
  let rp := AccountView.dataPtr receipt
  let uk := AccountView.keyPtr user
  if op == 0 then
    checkUninit vault
    checkUninit receipt
    processInit vp rp uk
  else
    checkMagic vault VAULT_MAGIC
    checkMagic receipt RECEIPT_MAGIC
    SolanaM.require (ix.len >= 9) Err.invalidInstructionData
    let amount ← loadU64 ix.ptr 1
    if op == 1 then processDeposit vp rp amount
    else if op == 2 then processWithdraw vp rp uk amount
    else SolanaM.fail Err.invalidInstructionData

/-- A withdrawal checks the receipt owner and available balance. Even for aliased pointers,
all its writes stay within the two balance fields and preserve the stack budget. -/
theorem processWithdraw_body {vp rp uk amount : UInt64} {s t : SvmState} {n : Nat}
    (room : MathSpecs.StackRoom s n) (run : processWithdraw vp rp uk amount s = .ok () t) :
    (UserReceipt.read s rp).owner = readPubkey s uk ∧ amount.toNat ≤ (UserReceipt.read s rp).balance.toNat ∧
    MathSpecs.StackRoom t n ∧ MemStackOr s t (fun x =>
      SymExec.WSpan (rp + UserReceipt.balanceOff) 8 x ∨ SymExec.WSpan (vp + VaultState.totalDepositsOff) 8 x) := by
  unfold processWithdraw at run
  svm_peel_body run using room
  exact ⟨hkey, hsub, hroom, hmem⟩

/-- A successful vault instruction checked the three leading accounts. The serialized transaction
may contain additional metas, including duplicates of these accounts. -/
theorem entrypoint_account_prefix {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {s t : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size))
    (run : entrypoint ACC_MEM_LO s = .ok () t) :
    let specs := txAccSpecs c metas signers
    let slot := accPtr ACC_MEM_LO specs
    let pid := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
    3 ≤ metas.length ∧
    s.mem (slot 0) = ABI.nonDupMarker ∧ s.mem (slot 1) = ABI.nonDupMarker ∧ s.mem (slot 2) = ABI.nonDupMarker ∧
    s.readU8 (slot 0 + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (slot 1 + ABI.accIsWritableOffset) ≠ 0 ∧ s.readU8 (slot 2 + ABI.accIsWritableOffset) ≠ 0 ∧
    accOwner s (slot 1) = readPubkey s pid ∧ accOwner s (slot 2) = readPubkey s pid ∧
    s.readU64 (slot 1 + ABI.accDataLenOffset) = VaultState.size ∧
    s.readU64 (slot 2 + ABI.accDataLenOffset) = UserReceipt.size := by
  simp only [entrypoint, VaultAccs.unpack, unpack3, bind_assoc, pure_bind] at run
  svm_peel_prefix run with valid
  exact ⟨by simpa only [txAccSpecs_length] using h_count, h_nd_0, h_nd_1, h_nd_2,
    h_sig_0, h_wr_1, h_wr_2, h_own_1, h_own_2, h_len_1, h_len_2⟩

/-! ### 100% Byte-Free Pure-Record Verification (`0 sorry`, Zero Byte-Offset Arithmetic) -/

theorem processInit_spec {vp rp uk : UInt64} {s s' : SvmState}
    (hvV : SpanValid vp VaultState.size) (hvR : SpanValid rp UserReceipt.size) (hvUk : SpanValid uk 32)
    (hDisjVR : spansDisjoint vp VaultState.size rp UserReceipt.size)
    (hDisjVUk : spansDisjoint vp VaultState.size uk 32) (hDisjRUk : spansDisjoint rp UserReceipt.size uk 32)
    (h : processInit vp rp uk s = .ok () s') :
    VaultState.read s' vp = ⟨VAULT_MAGIC, 0, readPubkey s uk⟩ ∧ UserReceipt.read s' rp = ⟨RECEIPT_MAGIC, 0, readPubkey s uk⟩ ∧
    MemStackOr s s' (fun x => inFieldSpans vp VaultState.fieldSpans x ∨ inFieldSpans rp UserReceipt.fieldSpans x) := by
  unfold processInit at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, h1, h⟩; rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, h2, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s3, h3, h⟩; rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s4, h4, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s5, h5, h6⟩
  have ⟨hr1, hw1⟩ := VaultState.read_after_set_magic vp VAULT_MAGIC s s1 hvV h1
  have ⟨hr2, hw2⟩ := VaultState.read_after_set_totalDeposits vp 0 s1 s2 hvV h2
  have ⟨hr3, hw3⟩ := VaultState.read_after_copy_authority vp uk s2 s3 hvV (spansDisjoint_sub_left hvV (by decide) hDisjVUk) (Nat.le_of_lt hvUk.2) h3
  have ⟨hr4, hw4⟩ := UserReceipt.read_after_set_magic rp RECEIPT_MAGIC s3 s4 hvR h4
  have ⟨hr5, hw5⟩ := UserReceipt.read_after_set_balance rp 0 s4 s5 hvR h5
  have ⟨hr6, hw6⟩ := UserReceipt.read_after_copy_owner rp uk s5 s' hvR (spansDisjoint_sub_left hvR (by decide) hDisjRUk) (Nat.le_of_lt hvUk.2) h6
  have hWv := StructMemWrites.weaken (a2 := VaultState.fieldSpans) (by decide) (StructMemWrites.union (StructMemWrites.union hw1 hw2) hw3)
  have hWr := StructMemWrites.weaken (a2 := UserReceipt.fieldSpans) (by decide) (StructMemWrites.union (StructMemWrites.union hw4 hw5) hw6)
  have hUk2 := readPubkey_eq_of_structWrites_disj hvUk hvV VaultState.fieldSpans_fit (spansDisjoint_symm hDisjVUk) (StructMemWrites.weaken (a2 := VaultState.fieldSpans) (by decide) (StructMemWrites.union hw1 hw2))
  have hUk3 := readPubkey_eq_of_structWrites_disj hvUk hvV VaultState.fieldSpans_fit (spansDisjoint_symm hDisjVUk) hWv
  have hUk5 := readPubkey_eq_of_structWrites_disj hvUk hvR UserReceipt.fieldSpans_fit (spansDisjoint_symm hDisjRUk) (StructMemWrites.weaken (a2 := UserReceipt.fieldSpans) (by decide) (StructMemWrites.union hw4 hw5))
  have hV3 : VaultState.read s3 vp = ⟨VAULT_MAGIC, 0, readPubkey s uk⟩ := by rw [hr3, hr2, hr1, hUk2]
  exact ⟨(VaultState.read_eq_of_structMemWrites hvV hvR UserReceipt.fieldSpans_fit hDisjVR hWr).trans hV3, by rw [hr6, hr5, hr4, hUk5, hUk3], MemStackOr.trans hWv hWr⟩

theorem processDeposit_conserves {vp rp amount : UInt64} {s s' : SvmState}
    (hvV : SpanValid vp VaultState.size) (hvR : SpanValid rp UserReceipt.size)
    (hDisj : spansDisjoint vp VaultState.size rp UserReceipt.size) (h : processDeposit vp rp amount s = .ok () s') :
    let v0 := VaultState.read s vp; let v1 := VaultState.read s' vp
    let r0 := UserReceipt.read s rp; let r1 := UserReceipt.read s' rp
    v1 = { v0 with totalDeposits := v0.totalDeposits + amount } ∧ r1 = { r0 with balance := r0.balance + amount } ∧
    v1.totalDeposits.toNat = v0.totalDeposits.toNat + amount.toNat ∧ r1.balance.toNat = r0.balance.toNat + amount.toNat ∧
    v1.totalDeposits.toNat + r0.balance.toNat = v0.totalDeposits.toNat + r1.balance.toNat ∧
    MemStackOr s s' (fun x => inFieldSpans vp [⟨VaultState.totalDepositsOff, 8⟩] x ∨ inFieldSpans rp [⟨UserReceipt.balanceOff, 8⟩] x) := by
  unfold processDeposit at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, h1, h2⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h2 with ⟨_, s2, h2, hP⟩; obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hP
  have ⟨hv1, hRv, hvNat, _, hwV⟩ := VaultState.read_after_add_totalDeposits vp amount _ s s1 hvV h1
  have hR1 := UserReceipt.read_eq_of_structMemWrites hvR hvV VaultState.fieldSpans_fit (spansDisjoint_symm hDisj)
    (StructMemWrites.weaken (a2 := VaultState.fieldSpans) (by decide) hwV)
  have ⟨hr2, hRr, hrNat, _, hwR⟩ := UserReceipt.read_after_add_balance rp amount _ s1 s' hvR h2
  have hV2 := VaultState.read_eq_of_structMemWrites hvV hvR UserReceipt.fieldSpans_fit hDisj
    (StructMemWrites.weaken (a2 := UserReceipt.fieldSpans) (by decide) hwR)
  have hvn : (VaultState.read s' vp).totalDeposits.toNat = (VaultState.read s vp).totalDeposits.toNat + amount.toNat := by rw [hV2, hv1, ← hRv]; exact hvNat
  have hrn : (UserReceipt.read s' rp).balance.toNat = (UserReceipt.read s rp).balance.toNat + amount.toNat := by rw [hr2]; dsimp only; rw [← hRr, hrNat, hR1]
  exact ⟨by rw [hV2, hv1], by rw [hr2, hR1], hvn, hrn, by omega, MemStackOr.trans hwV hwR⟩

theorem processWithdraw_conserves_and_auth {vp rp uk amount : UInt64} {s s' : SvmState}
    (hvV : SpanValid vp VaultState.size) (hvR : SpanValid rp UserReceipt.size)
    (hDisj : spansDisjoint vp VaultState.size rp UserReceipt.size) (h : processWithdraw vp rp uk amount s = .ok () s') :
    let v0 := VaultState.read s vp; let v1 := VaultState.read s' vp
    let r0 := UserReceipt.read s rp; let r1 := UserReceipt.read s' rp
    r0.owner = readPubkey s uk ∧ amount.toNat ≤ r0.balance.toNat ∧ amount.toNat ≤ v0.totalDeposits.toNat ∧
    v1 = { v0 with totalDeposits := v0.totalDeposits - amount } ∧ r1 = { r0 with balance := r0.balance - amount } ∧
    v1.totalDeposits.toNat + amount.toNat = v0.totalDeposits.toNat ∧ r1.balance.toNat + amount.toNat = r0.balance.toNat ∧
    MemStackOr s s' (fun x => inFieldSpans vp [⟨VaultState.totalDepositsOff, 8⟩] x ∨ inFieldSpans rp [⟨UserReceipt.balanceOff, 8⟩] x) := by
  unfold processWithdraw at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s1, hAuth, h⟩; rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, hSubR, hSubV⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hSubV with ⟨_, s3, hSubV, hP⟩; obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hP
  obtain ⟨hOwn, hs1⟩ := (UserReceipt.require_owner_ok_iff rp uk Err.illegalOwner s s1).mp hAuth; subst hs1
  have ⟨hr1, hRr, hrNat, hrLe, hwR⟩ := UserReceipt.read_after_sub_balance rp amount Err.insufficientFunds _ s1 s2 hvR hSubR
  have hV1 := VaultState.read_eq_of_structMemWrites hvV hvR UserReceipt.fieldSpans_fit hDisj (StructMemWrites.weaken (a2 := UserReceipt.fieldSpans) (by decide) hwR)
  have ⟨hv2, hRv, hvNat, hvLe, hwV⟩ := VaultState.read_after_sub_totalDeposits vp amount Err.insufficientFunds _ s2 s' hvV hSubV
  have hR2 := UserReceipt.read_eq_of_structMemWrites hvR hvV VaultState.fieldSpans_fit (spansDisjoint_symm hDisj) (StructMemWrites.weaken (a2 := VaultState.fieldSpans) (by decide) hwV)
  have hvn : (VaultState.read s' vp).totalDeposits.toNat = (VaultState.read s1 vp).totalDeposits.toNat - amount.toNat := by rw [hv2]; dsimp only; rw [← hRv, hvNat, hV1]
  have hrn : (UserReceipt.read s' rp).balance.toNat = (UserReceipt.read s1 rp).balance.toNat - amount.toNat := by rw [hR2, hr1]; dsimp only; rw [← hRr, hrNat]
  rw [hV1] at hvLe
  exact ⟨hOwn, hrLe, hvLe, by rw [hv2, hV1], by rw [hR2, hr1], by omega, by omega, MemStackOr.weaken (fun _ => Or.symm) (MemStackOr.trans hwR hwV)⟩

private theorem peel_nonInit {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {opByte : UInt8} (hne0 : (opByte == 0) = false) (hFit : 1 ≤ ix.size)
    (hOp : byteArrayRead ix 0 = opByte) {sPost : SvmState}
    (h : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ u : VaultAccs.Bundle c metas signers ix progId,
      byteArrayReadU32 u.vaultAcct.data 0 = VAULT_MAGIC ∧ byteArrayReadU32 u.receiptAcct.data 0 = RECEIPT_MAGIC ∧
      (let amt := u.tx.sPre.readU64 (afterAccsPtr ACC_MEM_LO u.tx.specs + 8 + 1)
       if opByte == 1 then processDeposit u.vaultData u.receiptData amt u.tx.sPre = .ok () sPost
       else if opByte == 2 then processWithdraw u.vaultData u.receiptData (AccountView.keyPtr u.userPtr) amt u.tx.sPre = .ok () sPost else False) := by
  unfold entrypoint at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨u0, v0, r0, ixS, pid⟩, s1, hUnp, h⟩
  obtain ⟨rfl, u, rfl, rfl, rfl, rfl, rfl⟩ := VaultAccs.unpack_sound hB hUnp
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s2, hLen1, h⟩; obtain ⟨_, rfl⟩ := (require_ok_iff _ _ _ _ _).mp hLen1
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨op, s3, hLdOp, h⟩
  obtain ⟨hOpEq, hs3⟩ := (rawLoadU8_ok_iff _ _ u.tx.sPre s3).mp hLdOp; subst hs3; dsimp only at hOpEq
  have hOpB : op = opByte := by
    have hIx0 := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId hB 0 hFit
    rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at hIx0; rw [hOpEq, u64_add_0, ← hOp]; exact hIx0
  subst hOpB; simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s4, hMv, h⟩
  have hOrV : u.tx.acct ⟨1, by decide⟩ = u.vaultAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.vault_some]
  obtain ⟨hs4, hMagV⟩ := u.tx.lift_checkMagic (u.allNonDup ⟨1, by decide⟩) (by rw [hOrV, u.vault_size]; decide) hMv; subst hs4
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s5, hMr, h⟩
  have hOrR : u.tx.acct ⟨2, by decide⟩ = u.receiptAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.receipt_some]
  obtain ⟨hs5, hMagR⟩ := u.tx.lift_checkMagic (u.allNonDup ⟨2, by decide⟩) (by rw [hOrR, u.receipt_size]; decide) hMr; subst hs5
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨_, s6, hLen9, h⟩; obtain ⟨_, hs6⟩ := (require_ok_iff _ _ _ _ _).mp hLen9; subst hs6
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨amt, s7, hLdAmt, h⟩
  obtain ⟨rfl, hs7⟩ := (rawLoadU64_ok_iff _ _ u.tx.sPre s7).mp hLdAmt; subst hs7; dsimp only
  rw [hOrV] at hMagV; rw [hOrR] at hMagR; refine ⟨u, hMagV, hMagR, ?_⟩
  by_cases h1 : (op == 1) = true
  · simp only [h1, ↓reduceIte] at h ⊢; exact h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases h2 : (op == 2) = true
    · simp only [h2, ↓reduceIte] at h ⊢; exact h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

private theorem commit_vault_receipt {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (u : VaultAccs.Bundle c metas signers ix progId) {sPost : SvmState}
    (hW : MemStackOr u.tx.sPre sPost (fun x => inFieldSpans u.vaultData [⟨VaultState.totalDepositsOff, 8⟩] x ∨
                                              inFieldSpans u.receiptData [⟨UserReceipt.balanceOff, 8⟩] x)) :
    ∃ v' r' : ChainAcct, (commitTx c metas signers sPost).accts u.vaultKey = some v' ∧
      (commitTx c metas signers sPost).accts u.receiptKey = some r' ∧
      VaultState.readBytes v'.data = VaultState.read sPost u.vaultData ∧
      UserReceipt.readBytes r'.data = UserReceipt.read sPost u.receiptData ∧
      VaultState.readBytes u.vaultAcct.data = VaultState.read u.tx.sPre u.vaultData ∧
      UserReceipt.readBytes u.receiptAcct.data = UserReceipt.read u.tx.sPre u.receiptData ∧
      (∀ k, k ≠ u.vaultKey → k ≠ u.receiptKey → (c.accts k = none → metaIsWritable metas k = false) → (commitTx c metas signers sPost).accts k = c.accts k) := by
  have hOrV : u.tx.acct ⟨1, by decide⟩ = u.vaultAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.vault_some]
  have hOrR : u.tx.acct ⟨2, by decide⟩ = u.receiptAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.receipt_some]
  have hFrame : MemStackOr u.tx.sPre sPost (u.tx.inDirtyDataSlots [1, 2]) := MemStackOr.weaken (fun _ hx => hx.elim
    (u.tx.inFieldSpan_sub_dirty (u.allNonDup ⟨1, by decide⟩) (by decide) u.vault_spanValid (by rw [hOrV, u.vault_size]; exact Nat.le_refl _) (by decide))
    (u.tx.inFieldSpan_sub_dirty (u.allNonDup ⟨2, by decide⟩) (by decide) u.receipt_spanValid (by rw [hOrR, u.receipt_size]; exact Nat.le_refl _) (by decide))) hW
  obtain ⟨v', hCv, _, _, _, hRbV⟩ := VaultState.readBytes_commitTx u.tx rfl hFrame (u.allNonDup ⟨1, by decide⟩) u.vault_some (by rw [u.vault_size]; exact Nat.le_refl _) u.vault_writable
  obtain ⟨r', hCr, _, _, _, hRbR⟩ := UserReceipt.readBytes_commitTx u.tx rfl hFrame (u.allNonDup ⟨2, by decide⟩) u.receipt_some (by rw [u.receipt_size]; exact Nat.le_refl _) u.receipt_writable
  have hPreV := (VaultState.readBytes_eq_read_pre u.tx (u.allNonDup ⟨1, by decide⟩) (by rw [hOrV, u.vault_size]; exact Nat.le_refl _)).symm
  have hPreR := (UserReceipt.readBytes_eq_read_pre u.tx (u.allNonDup ⟨2, by decide⟩) (by rw [hOrR, u.receipt_size]; exact Nat.le_refl _)).symm
  rw [hOrV] at hPreV; rw [hOrR] at hPreR
  dsimp only [VaultAccs.Bundle.vaultData, VaultAccs.Bundle.receiptData] at hRbV hRbR
  dsimp only at hPreV hPreR
  refine ⟨v', r', hCv, hCr, hRbV, hRbR, hPreV.symm, hPreR.symm, fun k hkV hkR hNN => u.commit_untouched rfl hFrame (fun i hi hm => ?_) hNN⟩
  rcases List.mem_cons.mp hm with h1 | h2
  · have : i = ⟨1, by decide⟩ := Fin.ext h1; subst this; exact hkV hi.symm
  · have : i = ⟨2, by decide⟩ := Fin.ext (List.mem_singleton.mp h2); subst this; exact hkR hi.symm

/-- Lift a successful deposit from the real entrypoint to both persistent records.
    The three-slot prefix may be followed by arbitrary transaction metas. -/
theorem entrypoint_deposit_commit_wire {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (bounds : AgaveTxBounds c metas signers ix)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 1)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c) :
    ∃ u : VaultAccs.Bundle c metas signers ix progId,
      let v := c'.acctOrEmpty u.vaultKey
      let r := c'.acctOrEmpty u.receiptKey
      let beforeV := VaultState.readBytes u.vaultAcct.data
      let beforeR := UserReceipt.readBytes u.receiptAcct.data
      let amount := u.tx.sPre.readU64 (afterAccsPtr ACC_MEM_LO u.tx.specs + 8 + 1)
      c'.accts u.vaultKey = some v ∧ c'.accts u.receiptKey = some r ∧
      VaultState.readBytes v.data = { beforeV with totalDeposits := beforeV.totalDeposits + amount } ∧
      UserReceipt.readBytes r.data = { beforeR with balance := beforeR.balance + amount } ∧
      v.lamports = u.vaultAcct.lamports ∧
      (∀ key, TxCommitAuto.CleanKey u.tx [1, 2] key →
        (c.accts key = none → metaIsWritable metas key = false) → c'.accts key = c.accts key) := by
  obtain ⟨post, run, _⟩ :=
    (TxCommitAuto.ChainWireEnv.of_execute (mkCanonBundle bounds (Nat.zero_le _)) exec changed).unpack
  obtain ⟨u, _, _, deposit⟩ := peel_nonInit bounds (by decide) room opcode run
  simp only [show ((1 : UInt8) == 1) = true from rfl, ↓reduceIte] at deposit
  let wire := TxCommitAuto.ChainWireEnv.of_run u.tx exec run
  let v : Fin 3 := ⟨1, by decide⟩
  let r : Fin 3 := ⟨2, by decide⟩
  have nv := u.allNonDup v
  have nr := u.allNonDup r
  have wv : metaIsWritable metas (u.tx.key v) = true := u.vault_writable
  have wr : metaIsWritable metas (u.tx.key r) = true := u.receipt_writable
  have oldV : u.tx.acct v = u.vaultAcct := TxCommitAuto.acctOrEmpty_eq u.vault_some
  have oldR : u.tx.acct r = u.receiptAcct := TxCommitAuto.acctOrEmpty_eq u.receipt_some
  have fitV : VaultState.size.toNat ≤ (u.tx.acct v).data.size := by
    rw [oldV, u.vault_size]
    exact Nat.le_refl _
  have fitR : UserReceipt.size.toNat ≤ (u.tx.acct r).data.size := by
    rw [oldR, u.receipt_size]
    exact Nat.le_refl _
  have disjoint := u.disj_data (i := v) (j := r) (szI := VaultState.size) (szJ := UserReceipt.size)
    (by decide) fitV fitR
  obtain ⟨readV, readR, _, _, _, writes⟩ :=
    processDeposit_conserves u.vault_spanValid u.receipt_spanValid disjoint deposit
  have frame : MemStackOr u.tx.sPre wire.post (u.tx.inDirtyDataSlots [1, 2]) :=
    writes.weaken fun _ hx => hx.elim
      (u.tx.inFieldSpan_sub_dirty nv (by decide) u.vault_spanValid fitV (by decide))
      (u.tx.inFieldSpan_sub_dirty nr (by decide) u.receipt_spanValid fitR (by decide))
  have preV := VaultState.readBytes_eq_read_pre u.tx nv fitV
  have preR := UserReceipt.readBytes_eq_read_pre u.tx nr fitR
  rw [oldV] at preV
  rw [oldR] at preR
  change VaultState.read post (u.tx.dataPtr v.val) = _ at readV
  change UserReceipt.read post (u.tx.dataPtr r.val) = _ at readR
  change _ = VaultState.read u.tx.sPre (u.tx.dataPtr v.val) at preV
  change _ = UserReceipt.read u.tx.sPre (u.tx.dataPtr r.val) at preR
  rw [← preV] at readV
  rw [← preR] at readR
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c'.accts (u.tx.key v) = some (c'.acctOrEmpty (u.tx.key v))
    svm_commit_wire with wire
  · change c'.accts (u.tx.key r) = some (c'.acctOrEmpty (u.tx.key r))
    svm_commit_wire with wire
  · change VaultState.readBytes (c'.acctOrEmpty (u.tx.key v)).data = _
    svm_commit_wire with wire
  · change UserReceipt.readBytes (c'.acctOrEmpty (u.tx.key r)).data = _
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (u.tx.key v)).lamports = _
    have oldLamports : (u.tx.acct v).lamports = u.vaultAcct.lamports := congrArg ChainAcct.lamports oldV
    svm_commit_wire with wire
  · intro key clean notNew
    svm_commit_wire with wire

theorem entrypoint_deposit_chain_conserves {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (hFit : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1) {sPost : SvmState}
    (h : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ u : VaultAccs.Bundle c metas signers ix progId, ∃ v' r' : ChainAcct,
      let amt := u.tx.sPre.readU64 (afterAccsPtr ACC_MEM_LO u.tx.specs + 8 + 1)
      (commitTx c metas signers sPost).accts u.vaultKey = some v' ∧ (commitTx c metas signers sPost).accts u.receiptKey = some r' ∧
      VaultState.readBytes v'.data = { VaultState.readBytes u.vaultAcct.data with totalDeposits := (VaultState.readBytes u.vaultAcct.data).totalDeposits + amt } ∧
      UserReceipt.readBytes r'.data = { UserReceipt.readBytes u.receiptAcct.data with balance := (UserReceipt.readBytes u.receiptAcct.data).balance + amt } ∧
      (VaultState.readBytes v'.data).totalDeposits.toNat + (UserReceipt.readBytes r'.data).balance.toNat =
        (VaultState.readBytes u.vaultAcct.data).totalDeposits.toNat + (UserReceipt.readBytes u.receiptAcct.data).balance.toNat + 2 * amt.toNat ∧
      (∀ k, k ≠ u.vaultKey → k ≠ u.receiptKey → (c.accts k = none → metaIsWritable metas k = false) → (commitTx c metas signers sPost).accts k = c.accts k) := by
  obtain ⟨u, _, _, hDep⟩ := peel_nonInit hB (by decide) hFit hOp h
  simp only [show ((1 : UInt8) == 1) = true from rfl, ↓reduceIte] at hDep
  have hOrV : u.tx.acct ⟨1, by decide⟩ = u.vaultAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.vault_some]
  have hOrR : u.tx.acct ⟨2, by decide⟩ = u.receiptAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.receipt_some]
  have hD := u.disj_data (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩) (szI := VaultState.size) (szJ := UserReceipt.size) (by decide) (by rw [hOrV, u.vault_size]; exact Nat.le_refl _) (by rw [hOrR, u.receipt_size]; exact Nat.le_refl _)
  have ⟨hvEq, hrEq, hvNat, hrNat, _, hW⟩ := processDeposit_conserves u.vault_spanValid u.receipt_spanValid hD hDep
  obtain ⟨v', r', hCv, hCr, hRbV, hRbR, hPreV, hPreR, hUnt⟩ := commit_vault_receipt u hW
  dsimp only [VaultAccs.Bundle.vaultData, VaultAccs.Bundle.receiptData] at hRbV hRbR hPreV hPreR
  refine ⟨u, v', r', hCv, hCr, ?_, ?_, ?_, hUnt⟩
  · rw [hRbV, hvEq, ← hPreV]
  · rw [hRbR, hrEq, ← hPreR]
  · rw [hRbV, hRbR, hvNat, hrNat, ← hPreV, ← hPreR]; generalize (u.tx.sPre.readU64 _) = a; omega

theorem entrypoint_withdraw_chain_sound {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (hFit : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2) {sPost : SvmState}
    (h : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ u : VaultAccs.Bundle c metas signers ix progId, ∃ v' r' : ChainAcct,
      let amt := u.tx.sPre.readU64 (afterAccsPtr ACC_MEM_LO u.tx.specs + 8 + 1)
      (UserReceipt.readBytes u.receiptAcct.data).owner ∈ signers ∧
      (commitTx c metas signers sPost).accts u.vaultKey = some v' ∧ (commitTx c metas signers sPost).accts u.receiptKey = some r' ∧
      (VaultState.readBytes v'.data).totalDeposits.toNat + amt.toNat = (VaultState.readBytes u.vaultAcct.data).totalDeposits.toNat ∧
      (UserReceipt.readBytes r'.data).balance.toNat + amt.toNat = (UserReceipt.readBytes u.receiptAcct.data).balance.toNat := by
  obtain ⟨u, _, _, hWdr⟩ := peel_nonInit hB (by decide) hFit hOp h
  simp only [show ((2 : UInt8) == 1) = false from rfl, show ((2 : UInt8) == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hWdr
  have hOrV : u.tx.acct ⟨1, by decide⟩ = u.vaultAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.vault_some]
  have hOrR : u.tx.acct ⟨2, by decide⟩ = u.receiptAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.receipt_some]
  have hD := u.disj_data (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩) (szI := VaultState.size) (szJ := UserReceipt.size) (by decide) (by rw [hOrV, u.vault_size]; exact Nat.le_refl _) (by rw [hOrR, u.receipt_size]; exact Nat.le_refl _)
  have ⟨hOwn, _, _, _, _, hvNat, hrNat, hW⟩ := processWithdraw_conserves_and_auth u.vault_spanValid u.receipt_spanValid hD hWdr
  obtain ⟨v', r', hCv, hCr, hRbV, hRbR, hPreV, hPreR, _⟩ := commit_vault_receipt u hW
  dsimp only [VaultAccs.Bundle.vaultData, VaultAccs.Bundle.receiptData] at hRbV hRbR hPreV hPreR
  have hK := u.tx.lift_read_keyPtr (u.allNonDup ⟨0, by decide⟩); dsimp only at hK
  have hAuthKey : (UserReceipt.readBytes u.receiptAcct.data).owner = u.userKey := by dsimp only [VaultAccs.Bundle.userPtr, VaultAccs.Bundle.userKey] at hOwn ⊢; rw [hPreR, hOwn]; exact hK
  exact ⟨u, v', r', hAuthKey ▸ u.user_signer, hCv, hCr, by rw [hRbV, hvNat, ← hPreV], by rw [hRbR, hrNat, ← hPreR]⟩

/-! ### Agave deposit and withdrawal with committed readback -/

private theorem wire_balance_instruction
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {s t : SvmState}
    {curve : IsOffCurvePda} {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    (env : AgaveTxEnv c metas signers ix progId s 0)
    (signed : ∀ key ∈ signers, allowed key ∧ ¬ curve key)
    (fits : 1 ≤ ix.size) (op : byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2)
    (run : entrypoint ACC_MEM_LO s = .ok () t) :
    ProgramAgaveStep progId entrypoint curve pda allowed inbound guard c (commitTx c metas signers t) signers ∧
    9 ≤ ix.size := by
  have entryRun := run
  have hTag : s.readU8 (env.toTxEnv.ixSlice.ptr + 0) = byteArrayRead ix 0 := by
    change s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = _
    rw [env.hSer, serializeTxWithCpi_default]
    have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId env.hBounds 0 (by omega)
    rwa [show UInt64.ofNat 0 = 0 from rfl] at hByte
  simp only [entrypoint, VaultAccs.unpack, unpack3, bind_assoc, pure_bind] at run
  rcases op with tag | tag <;> rw [tag] at hTag <;>
    svm_wire_handler run with env
      using [@checkMagic, @processDeposit, @processWithdraw, @UserReceipt.require_owner] closing
      refine ⟨env.target_step signed entryRun, ?_⟩
      have hLen : (9 : UInt64) ≤ UInt64.ofNat ix.size := hreq
      have hIxFits := env.hBounds.2.2
      have hSize : ix.size < 2 ^ 64 := by omega
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSize] at hLen
      exact hLen

private theorem read_balance_amount
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (u : VaultAccs.Bundle c metas signers ix progId) (fits : 9 ≤ ix.size) :
    u.tx.sPre.readU64 (afterAccsPtr ACC_MEM_LO u.tx.specs + 8 + 1) = byteArrayReadU64 ix 1 := by
  have read := serializeTx_ix_readU64 (progId := progId) u.tx.hB (AccMemUnchanged.refl _ _ _) (off := 1) fits
  rwa [show UInt64.ofNat 1 = 1 from rfl] at read

/-- A successful deposit commits the encoded amount to both ledgers and frames every other existing account. -/
theorem entrypoint_deposit_agave_step
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {s t : SvmState}
    {curve : IsOffCurvePda} {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    (env : AgaveTxEnv c metas signers ix progId s 0)
    (signed : ∀ key ∈ signers, allowed key ∧ ¬ curve key)
    (fits : 1 ≤ ix.size) (tag : byteArrayRead ix 0 = 1)
    (run : entrypoint ACC_MEM_LO s = .ok () t) :
    let c' := commitTx c metas signers t
    ProgramAgaveStep progId entrypoint curve pda allowed inbound guard c c' signers ∧
    ∃ u : VaultAccs.Bundle c metas signers ix progId, ∃ v' r' : ChainAcct,
      let amount := byteArrayReadU64 ix 1
      let vault := VaultState.readBytes u.vaultAcct.data
      let receipt := UserReceipt.readBytes u.receiptAcct.data
      let vault' := VaultState.readBytes v'.data
      let receipt' := UserReceipt.readBytes r'.data
      c'.accts u.vaultKey = some v' ∧ c'.accts u.receiptKey = some r' ∧
      vault' = { vault with totalDeposits := vault.totalDeposits + amount } ∧
      receipt' = { receipt with balance := receipt.balance + amount } ∧
      vault'.totalDeposits.toNat + receipt'.balance.toNat =
        vault.totalDeposits.toNat + receipt.balance.toNat + 2 * amount.toNat ∧
      (∀ k, k ≠ u.vaultKey → k ≠ u.receiptKey → c.accts k ≠ none → c'.accts k = c.accts k) := by
  obtain ⟨step, hSize⟩ := wire_balance_instruction env signed fits (Or.inl tag) run
  have hRun := (env.hSer.trans (serializeTxWithCpi_default ..)) ▸ run
  obtain ⟨u, v', r', hVault, hReceipt, hv, hr, hTotal, hClean⟩ :=
    entrypoint_deposit_chain_conserves env.hBounds fits tag hRun
  have hAmount := read_balance_amount u hSize
  exact ⟨step, u, v', r', hVault, hReceipt, hAmount ▸ hv, hAmount ▸ hr, hAmount ▸ hTotal,
    fun k hv hr hp => hClean k hv hr fun hn => (hp hn).elim⟩

/-- A successful withdrawal is authorized by the receipt owner and debits both committed ledgers exactly. -/
theorem entrypoint_withdraw_agave_step
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {s t : SvmState}
    {curve : IsOffCurvePda} {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    (env : AgaveTxEnv c metas signers ix progId s 0)
    (signed : ∀ key ∈ signers, allowed key ∧ ¬ curve key)
    (fits : 1 ≤ ix.size) (tag : byteArrayRead ix 0 = 2)
    (run : entrypoint ACC_MEM_LO s = .ok () t) :
    let c' := commitTx c metas signers t
    let amount := (byteArrayReadU64 ix 1).toNat
    ProgramAgaveStep progId entrypoint curve pda allowed inbound guard c c' signers ∧
    ∃ u : VaultAccs.Bundle c metas signers ix progId, ∃ v' r' : ChainAcct,
      (UserReceipt.readBytes u.receiptAcct.data).owner ∈ signers ∧
      c'.accts u.vaultKey = some v' ∧ c'.accts u.receiptKey = some r' ∧
      (VaultState.readBytes v'.data).totalDeposits.toNat + amount =
        (VaultState.readBytes u.vaultAcct.data).totalDeposits.toNat ∧
      (UserReceipt.readBytes r'.data).balance.toNat + amount =
        (UserReceipt.readBytes u.receiptAcct.data).balance.toNat := by
  obtain ⟨step, hSize⟩ := wire_balance_instruction env signed fits (Or.inr tag) run
  have hRun := (env.hSer.trans (serializeTxWithCpi_default ..)) ▸ run
  obtain ⟨u, v', r', hOwner, hVault, hReceipt, hv, hr⟩ :=
    entrypoint_withdraw_chain_sound env.hBounds fits tag hRun
  have hAmount := read_balance_amount u hSize
  exact ⟨step, u, v', r', hOwner, hVault, hReceipt, hAmount ▸ hv, hAmount ▸ hr⟩

/-! ### Typed getter peeling tests -/

section GetterPeelTests

open LeanSVM.Verify.SvmPeel

private example (p : Ptr) :
    PureOp (UserReceipt.get_magic p) ∧ PureOp (UserReceipt.get_balance p) ∧
      PureOp (UserReceipt.get_owner p) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

private example (p : Ptr) (s s' : SvmState) (next : Pubkey → SolanaM Unit)
    (h : (UserReceipt.get_owner p >>= next) s = .ok () s') :
    next (UserReceipt.read s p).owner s = .ok () s' := by
  svm_peel h
  simp_all only [UserReceipt.get_owner_ok_iff, and_true]

private example (p : Ptr) (limit : UInt64) (s s' : SvmState) (next : Pubkey → SolanaM Unit)
    (h : (do
      let balance ← UserReceipt.get_balance p
      SolanaM.require (balance ≤ limit) Err.invalidAccountData
      let owner ← UserReceipt.get_owner p
      next owner) s = .ok () s') :
    (UserReceipt.read s p).balance ≤ limit ∧ next (UserReceipt.read s p).owner s = .ok () s' := by
  svm_peel_all h
  refine ⟨hg, ?_⟩
  simp_all only [UserReceipt.get_owner_ok_iff, and_true]

end GetterPeelTests

/-! ### Constructive Liveness (`ConstructiveAuto` + `TxForward` + `AgaveAuto`) -/

namespace Live

open ConstructiveAuto TxForward TxCommitFrame TxBuilderAuto FrameAuto WireAuto

private def userKey : Pubkey := ⟨1, 0, 0, 0⟩
private def vaultKey : Pubkey := ⟨2, 0, 0, 0⟩
private def receiptKey : Pubkey := ⟨3, 0, 0, 0⟩
private def progKey : Pubkey := ⟨4, 0, 0, 0⟩
private def metas := mkMetas [(userKey, false), (vaultKey, true), (receiptKey, true)]
private def signers := [userKey]
private def userSlot : Fin metas.length := ⟨0, by decide⟩
private def vaultSlot : Fin metas.length := ⟨1, by decide⟩
private def receiptSlot : Fin metas.length := ⟨2, by decide⟩

/-- Fresh initialized accounts (`total = receipt = 0`, receipt owned by `userKey`) or funded ones (`total = 5`). -/
private def vaultBytes (total : UInt8) : ByteArray :=
  ⟨#[0x4C, 0x55, 0x41, 0x56, total] ++ Array.replicate 39 0⟩
private def receiptBytes (balance : UInt8) : ByteArray :=
  ⟨#[0x54, 0x50, 0x43, 0x52, 0, 0, 0, 0, balance] ++ Array.replicate 7 0 ++ #[1] ++ Array.replicate 31 0⟩

private def genesis (total : UInt8) : Chain :=
  putChainAcct (putChainAcct (putChainAcct { accts := fun _ => none }
    (mkChainAcct userKey Pubkey.zero 1 ByteArray.empty))
    (mkChainAcct vaultKey progKey 1 (vaultBytes total)))
    (mkChainAcct receiptKey progKey 1 (receiptBytes total))

private abbrev Step :=
  ProgramAgaveStep progKey entrypoint (fun _ => False) (fun _ => False) (· = userKey)
    (fun _ => False) (fun _ => True)

private theorem metaKeys : (metas.map TxAccMeta.key).Nodup := by
  apply mkMetas_nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
  decide

private theorem present (total : UInt8) : ∀ m ∈ metas, (genesis total).accts m.key ≠ none := by
  intro m hm
  change m ∈ [⟨userKey, false⟩, ⟨vaultKey, true⟩, ⟨receiptKey, true⟩] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    simp [genesis, putChainAcct, mkChainAcct, userKey, vaultKey, receiptKey]

private theorem sizes (total : UInt8) (m : TxAccMeta) (hm : m ∈ metas) :
    ((genesis total).acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
  change m ∈ [⟨userKey, false⟩, ⟨vaultKey, true⟩, ⟨receiptKey, true⟩] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    simp [genesis, Chain.acctOrEmpty, putChainAcct, mkChainAcct, userKey, vaultKey, receiptKey,
      vaultBytes, receiptBytes, MAX_PERMITTED_DATA_LENGTH, ByteArray.size, Array.size_append]

private def bundle (total op : UInt8) :
    TxSlotBundle (genesis total) metas signers (mkIxU8U64 op 3) progKey metas.length :=
  mkBundle metaKeys (by decide) (by simp [PACKET_DATA_SIZE]) (sizes total)

/-- **Constructive liveness + safety (deposit)**: a signed `Deposit 3` against freshly initialized accounts is
    *constructed* (`svm_tx_step` runs the real `entrypoint` through `VaultAccs.unpack`, `checkMagic`, `add_*`, and
    the Agave commit) as a `ProgramAgaveStep`; the committed vault and receipt both read `3`, and the
    signer's account is untouched. -/
theorem deposit_live :
    ∃ c', Step (genesis 0) c' signers ∧
      (VaultState.readBytes (c'.acctOrEmpty vaultKey).data).totalDeposits = 3 ∧
      (UserReceipt.readBytes (c'.acctOrEmpty receiptKey).data).balance = 3 ∧
      c'.accts userKey = (genesis 0).accts userKey := by
  let b := bundle 0 1
  have hCover : CommitCoverage b [vaultSlot, receiptSlot] := commitCoverage_of_present (present 0)
  have hSign : ∀ k ∈ signers, k = userKey ∧ ¬ False := by simp [signers]
  have hClean : userKey ∉ dirtyKeys b [vaultSlot, receiptSlot] := by
    change userKey ∉ [vaultKey, receiptKey]
    decide
  svm_tx_step b dirty [vaultSlot, receiptSlot]

/-- **Constructive liveness + safety (withdraw)**: the receipt owner withdrawing `3` of `5` leaves both
    ledgers at `2`. -/
theorem withdraw_live :
    ∃ c', Step (genesis 5) c' signers ∧
      (VaultState.readBytes (c'.acctOrEmpty vaultKey).data).totalDeposits = 2 ∧
      (UserReceipt.readBytes (c'.acctOrEmpty receiptKey).data).balance = 2 ∧
      c'.accts userKey = (genesis 5).accts userKey := by
  let b := bundle 5 2
  have hCover : CommitCoverage b [vaultSlot, receiptSlot] := commitCoverage_of_present (present 5)
  have hSign : ∀ k ∈ signers, k = userKey ∧ ¬ False := by simp [signers]
  have hClean : userKey ∉ dirtyKeys b [vaultSlot, receiptSlot] := by
    change userKey ∉ [vaultKey, receiptKey]
    decide
  svm_tx_step b dirty [vaultSlot, receiptSlot]
end Live

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "Examples.TypedVault.")

end Examples.TypedVault

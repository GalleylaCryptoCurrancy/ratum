/-
  Examples.TypedPerpPool
  Certified Mini-Percolator Perpetual Pool using ALL 5 Typed DSL modules together:
    - `TypedStruct`: `PoolHdr` (64B) + `PositionSlot` (32B)
    - `TypedAccounts`: 6-account `PoolAccs` (`signer`, `writable`/`owned`, `readOnly`)
    - `TypedArray`: `ArrayView` / `arraySnapshot` over 16 fixed-stride `PositionSlot`s
    - `TypedCpi`: SPL Token `TransferChecked` CPI isolation & balance conservation
    - `TypedProgram`: `TypedStructArray`, `readIx*`, `svm_dispatch`, `u64CountLoop_inv`
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify
namespace Examples.TypedPerpPool

abbrev POOL_MAGIC : UInt32 := 0x50455250 -- "PERP"
abbrev NUM_SLOTS  : UInt64 := 16

svm_struct PoolHdr where
  | magic         : u32    @ 0
  | admin         : pubkey @ 8
  | totalDeposits : u64    @ 40
  | totalLocked   : u64    @ 48
  | feeBps        : u64    @ 56

svm_struct PositionSlot where
  | active       : u8  @ 0
  | side         : u8  @ 1
  | qty          : u64 @ 8
  | lockedMargin : u64 @ 16
  | entryPrice   : u64 @ 24

abbrev POOL_SIZE : UInt64 := 576 -- PoolHdr.size (64) + 16 * PositionSlot.size (32)

def poolLayout : TypedStructArray PoolHdr PositionSlot where
  hdr := svm_codec PoolHdr
  elem := svm_codec PositionSlot
  stride := PositionSlot.size
  count := NUM_SLOTS
  hElemFit := by decide
  hTotNW := by decide

svm_accounts PoolAccs where
  | user     : signer
  | pool     : writable, owned POOL_SIZE
  | userAta  : writable
  | vaultAta : writable
  | mint     : readOnly
  | tokProg  : readOnly

@[inline] def processInit (pp uk : Ptr) (feeBps : UInt64) : SolanaM Unit := do
  PoolHdr.set_magic pp POOL_MAGIC
  PoolHdr.copy_admin pp uk
  PoolHdr.set_totalDeposits pp 0
  PoolHdr.set_totalLocked pp 0
  PoolHdr.set_feeBps pp feeBps

@[inline] def processDeposit (tokProg userAta mint vaultAta user : AccountView)
    (pp amt : UInt64) (dec : UInt8) : SolanaM Unit := do
  let _ ← PoolHdr.add_totalDeposits pp amt
  CPI.tokenTransferChecked tokProg userAta mint vaultAta user amt dec

@[inline] def processOpenSlot (pp idx : Ptr) (side : UInt8) (qty margin price : UInt64) : SolanaM Unit := do
  let sp := pp + PoolHdr.size + idx * PositionSlot.size
  let curActive ← PositionSlot.get_active sp
  SolanaM.require (curActive == 0) Err.accountAlreadyInitialized
  let newLocked ← PoolHdr.add_totalLocked pp margin
  let dep ← PoolHdr.get_totalDeposits pp
  SolanaM.require (newLocked <= dep) Err.insufficientFunds
  PositionSlot.set_active sp 1
  PositionSlot.set_side sp side
  PositionSlot.set_qty sp qty
  PositionSlot.set_lockedMargin sp margin
  PositionSlot.set_entryPrice sp price

def sumLockedLoop (arrBase idx acc : UInt64) : SolanaM UInt64 := do
  if h : idx < NUM_SLOTS then
    let sp := arrBase + idx * PositionSlot.size
    let act ← PositionSlot.get_active sp
    let nextAcc ←
      if act == 1 then
        let m ← PositionSlot.get_lockedMargin sp
        checkedAdd64 acc m
      else
        pure acc
    sumLockedLoop arrBase (idx + 1) nextAcc
  else
    pure acc
termination_by NUM_SLOTS.toNat - idx.toNat
decreasing_by
  have := u64_succ_toNat h; have := UInt64.lt_iff_toNat_lt.mp h; omega

@[inline] def armInit (user pool : AccountView) (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  checkUninit pool
  let feeBps ← readIxU64 ix 1
  processInit (AccountView.dataPtr pool) (AccountView.keyPtr user) feeBps

@[inline] def armDeposit (user pool userAta vaultAta mint tokProg : AccountView) (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  checkMagic pool POOL_MAGIC
  CPI.checkTokenProg tokProg
  let sameAta ← pubkeyEq (AccountView.keyPtr userAta) (AccountView.keyPtr vaultAta)
  SolanaM.require (!sameAta) Err.invalidArgument
  let amt ← readIxU64 ix 1
  let dec ← readIxU8 ix 9
  processDeposit tokProg userAta mint vaultAta user (AccountView.dataPtr pool) amt dec

@[inline] def armOpenSlot (user pool : AccountView) (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  checkMagic pool POOL_MAGIC
  let pp := AccountView.dataPtr pool
  PoolHdr.require_admin pp (AccountView.keyPtr user) Err.illegalOwner
  let idx ← readIxU8 ix 1; let side ← readIxU8 ix 2
  let qty ← readIxU64 ix 3; let margin ← readIxU64 ix 11; let price ← readIxU64 ix 19
  SolanaM.require (idx.toUInt64 < NUM_SLOTS) Err.invalidArgument
  SolanaM.require (side <= 1) Err.invalidArgument
  processOpenSlot pp idx.toUInt64 side qty margin price

@[inline] def armSumCheck (pool : AccountView) : SolanaM Unit := do
  checkMagic pool POOL_MAGIC
  let pp := AccountView.dataPtr pool
  let total ← sumLockedLoop (pp + PoolHdr.size) 0 0
  let locked ← PoolHdr.get_totalLocked pp
  SolanaM.require (total == locked) Err.invalidAccountData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (user, pool, userAta, vaultAta, mint, tokProg, ix, _pid) ← PoolAccs.unpack input
  let op ← readIxTag ix
  svm_dispatch op with
    | 0 => armInit user pool ix
    | 1 => armDeposit user pool userAta vaultAta mint tokProg ix
    | 2 => armOpenSlot user pool ix
    | 3 => armSumCheck pool

/-! ### 100% Byte-Free Pure-Record Verification (`0 sorry`, Zero Byte-Offset Arithmetic) -/

theorem processInit_spec {pp uk feeBps : UInt64} {s s' : SvmState}
    (hv : SpanValid pp PoolHdr.size) (hvUk : SpanValid uk 32)
    (hDisj : spansDisjoint pp PoolHdr.size uk 32)
    (h : processInit pp uk feeBps s = .ok () s') :
    PoolHdr.read s' pp = ⟨POOL_MAGIC, readPubkey s uk, 0, 0, feeBps⟩ ∧
    StructMemWrites pp PoolHdr.fieldSpans s s' := by
  unfold processInit at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, h1, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s2, h2, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s3, h3, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s4, h4, h5⟩
  have ⟨hr1, hw1⟩ := PoolHdr.read_after_set_magic pp POOL_MAGIC s s1 hv h1
  have ⟨hr2, hw2⟩ := PoolHdr.read_after_copy_admin pp uk s1 s2 hv
    (spansDisjoint_sub_left hv (by decide) hDisj) (Nat.le_of_lt hvUk.2) h2
  have ⟨hr3, hw3⟩ := PoolHdr.read_after_set_totalDeposits pp 0 s2 s3 hv h3
  have ⟨hr4, hw4⟩ := PoolHdr.read_after_set_totalLocked pp 0 s3 s4 hv h4
  have ⟨hr5, hw5⟩ := PoolHdr.read_after_set_feeBps pp feeBps s4 s' hv h5
  have hUk := readPubkey_eq_of_structWrites_disj hvUk hv PoolHdr.fieldSpans_fit (spansDisjoint_symm hDisj)
    (StructMemWrites.weaken (a2 := PoolHdr.fieldSpans) (by decide) hw1)
  have hW : StructMemWrites pp PoolHdr.fieldSpans s s' := StructMemWrites.weaken (by decide)
    (StructMemWrites.union (StructMemWrites.union (StructMemWrites.union (StructMemWrites.union hw1 hw2) hw3) hw4) hw5)
  exact ⟨by rw [hr5, hr4, hr3, hr2, hr1, hUk], hW⟩

theorem processOpenSlot_spec {pp idx : Ptr} {side : UInt8} {qty margin price : UInt64} {s s' : SvmState}
    (hv : SpanValid pp poolLayout.totalSize) (hIdx : idx.toNat < NUM_SLOTS.toNat)
    (h : processOpenSlot pp idx side qty margin price s = .ok () s') :
    let hdr0 := poolLayout.readHdr s pp; let hdr1 := poolLayout.readHdr s' pp
    (poolLayout.readSlot s pp idx).active = 0 ∧ hdr0.totalLocked.toNat + margin.toNat < 2 ^ 64 ∧
    hdr1 = { hdr0 with totalLocked := hdr0.totalLocked + margin } ∧
    hdr1.totalLocked.toNat ≤ hdr1.totalDeposits.toNat ∧
    poolLayout.readSlot s' pp idx = ⟨1, side, qty, margin, price⟩ ∧
    (∀ j : UInt64, j.toNat < NUM_SLOTS.toNat → j ≠ idx → poolLayout.readSlot s' pp j = poolLayout.readSlot s pp j) ∧
    poolLayout.slotList s' pp = (poolLayout.slotList s pp).set idx.toNat ⟨1, side, qty, margin, price⟩ ∧
    poolLayout.WritesWithinLayout pp s s' := by
  have hf := poolLayout.frame_of_spanValid hv; have hSpV := poolLayout.slot_spanValid hf hIdx
  unfold processOpenSlot at h
  rcases (bind_ok_iff ..).mp h with ⟨act, s1, hAct, ha⟩; obtain ⟨hActEq, rfl⟩ := (PositionSlot.get_active_ok_iff ..).mp hAct
  rcases (bind_ok_iff ..).mp ha with ⟨_, s2, hReq0, hb⟩; obtain ⟨hAct0, hs2⟩ := (require_ok_iff ..).mp hReq0; rw [hs2] at hb
  rcases (bind_ok_iff ..).mp hb with ⟨newL, s3, hAdd, hc⟩
  have ⟨hrH, hNewL, _, hNoOv, hwH⟩ := PoolHdr.read_after_add_totalLocked pp margin newL s1 s3 hf.hdr_spanValid hAdd
  rcases (bind_ok_iff ..).mp hc with ⟨dep, s4, hDep, hd⟩; obtain ⟨hDepEq, hs4⟩ := (PoolHdr.get_totalDeposits_ok_iff ..).mp hDep; rw [hs4] at hd
  rcases (bind_ok_iff ..).mp hd with ⟨_, s5, hLe, he⟩; obtain ⟨hLeOk, hs5⟩ := (require_ok_iff ..).mp hLe; rw [hs5] at he
  rcases (bind_ok_iff ..).mp he with ⟨_, s6, hw1, hf1⟩; rcases (bind_ok_iff ..).mp hf1 with ⟨_, s7, hw2, hg1⟩
  rcases (bind_ok_iff ..).mp hg1 with ⟨_, s8, hw3, hh1⟩; rcases (bind_ok_iff ..).mp hh1 with ⟨_, s9, hw4, hw5⟩
  have ⟨hr1, hws1⟩ := PositionSlot.read_after_set_active _ 1 s3 s6 hSpV hw1
  have ⟨hr2, hws2⟩ := PositionSlot.read_after_set_side _ side s6 s7 hSpV hw2
  have ⟨hr3, hws3⟩ := PositionSlot.read_after_set_qty _ qty s7 s8 hSpV hw3
  have ⟨hr4, hws4⟩ := PositionSlot.read_after_set_lockedMargin _ margin s8 s9 hSpV hw4
  have ⟨hr5, hws5⟩ := PositionSlot.read_after_set_entryPrice _ price s9 s' hSpV hw5
  have hWs : StructMemWrites (poolLayout.slotPtr pp idx) PositionSlot.fieldSpans s3 s' := StructMemWrites.weaken (by decide)
    (StructMemWrites.union (StructMemWrites.union (StructMemWrites.union (StructMemWrites.union hws1 hws2) hws3) hws4) hws5)
  have hwH' : StructMemWrites pp PoolHdr.fieldSpans s1 s3 := StructMemWrites.weaken (by decide) hwH
  have hHdrKeep := poolLayout.header_read_after_slot_write hf hIdx (fun g hg => PositionSlot.fieldSpans_fit g hg) hWs
  have hSlotKeep : ∀ j : UInt64, j.toNat < NUM_SLOTS.toNat → j ≠ idx →
      poolLayout.readSlot s' pp j = poolLayout.readSlot s1 pp j := fun j hj hne =>
    (poolLayout.slot_read_after_other_slot_write hf hIdx hj hne.symm (fun g hg => PositionSlot.fieldSpans_fit g hg) hWs).trans
      (poolLayout.slot_read_after_header_write hf hj (fun g hg => PoolHdr.fieldSpans_fit g hg) hwH')
  have hHdrPost : poolLayout.readHdr s' pp = { poolLayout.readHdr s1 pp with totalLocked := (poolLayout.readHdr s1 pp).totalLocked + margin } :=
    hHdrKeep.trans hrH
  have hSol : (poolLayout.readHdr s' pp).totalLocked.toNat ≤ (poolLayout.readHdr s' pp).totalDeposits.toNat := by
    have hLeN := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLeOk)
    have hDep1 : dep = (PoolHdr.read s1 pp).totalDeposits := by rw [hDepEq, hrH]
    rw [hHdrPost]; change ((PoolHdr.read s1 pp).totalLocked + margin).toNat ≤ (PoolHdr.read s1 pp).totalDeposits.toNat
    rw [← hNewL, ← hDep1]; exact hLeN
  have hSlotSelf : poolLayout.readSlot s' pp idx = ⟨1, side, qty, margin, price⟩ := by
    change PositionSlot.read s' (poolLayout.slotPtr pp idx) = _; rw [hr5, hr4, hr3, hr2, hr1]
  have hWs' : StructMemWrites (poolLayout.slotPtr pp (UInt64.ofNat idx.toNat)) PositionSlot.fieldSpans s3 s' := by
    simpa [UInt64.ofNat_toNat] using hWs
  have hList : poolLayout.slotList s' pp = (poolLayout.slotList s1 pp).set idx.toNat ⟨1, side, qty, margin, price⟩ := by
    rw [poolLayout.slotList_after_slot_write hIdx hf (fun g hg => PositionSlot.fieldSpans_fit g hg) hWs',
        ← hSlotSelf, poolLayout.slotList_after_header_write hf (fun g hg => PoolHdr.fieldSpans_fit g hg) hwH', UInt64.ofNat_toNat]
  have hMem : poolLayout.WritesWithinLayout pp s1 s' := (MemStackOr.trans
    (poolLayout.memStackOr_of_hdrWrite hf (fun g hg => PoolHdr.fieldSpans_fit g hg) hwH')
    (poolLayout.memStackOr_of_slotWrite hf hIdx (fun g hg => PositionSlot.fieldSpans_fit g hg) hWs)).weaken
      (fun _ hx => hx.elim id id)
  exact ⟨hActEq.symm.trans (beq_iff_eq.mp (of_decide_eq_true hAct0)), hNoOv, hHdrPost, hSol, hSlotSelf, hSlotKeep, hList, hMem⟩

def slotLockedNat (sl : PositionSlot) : Nat :=
  if sl.active == 1 then sl.lockedMargin.toNat else 0

private theorem sumLockedLoop_lt (base : Ptr) :
    ∀ i acc, i < NUM_SLOTS →
      sumLockedLoop base i acc = (do
        let slot := base + i * PositionSlot.size
        let active ← PositionSlot.get_active slot
        if active == 1 then
          let margin ← PositionSlot.get_lockedMargin slot
          checkedAdd64 acc margin
        else pure acc) >>= fun next => sumLockedLoop base (i + 1) next := by
  intro i acc hi
  conv => lhs; rw [sumLockedLoop]
  simp only [hi, ↓reduceDIte, bind_assoc]
  congr 1
  funext active
  split <;> simp only [*, bind_assoc, pure_bind]

private theorem sumLockedLoop_ge (base : Ptr) :
    ∀ i acc, ¬ i < NUM_SLOTS → sumLockedLoop base i acc = pure acc := by
  svm_loop_eqs sumLockedLoop

theorem sumLockedLoop_spec (pp : Ptr) {s s' : SvmState} {total : UInt64}
    (h : sumLockedLoop (pp + PoolHdr.size) 0 0 s = .ok total s') :
    s' = s ∧
    total.toNat = ((List.finRange NUM_SLOTS.toNat).map fun j =>
      slotLockedNat (poolLayout.readSlot s pp (UInt64.ofNat j.val))).sum := by
  let slots := (List.finRange NUM_SLOTS.toNat).map fun j =>
    slotLockedNat (poolLayout.readSlot s pp (UInt64.ofNat j.val))
  svm_loop_inv (sumLockedLoop_lt (pp + PoolHdr.size)) (sumLockedLoop_ge (pp + PoolHdr.size))
    (fun i acc st => st = s ∧ acc.toNat = (slots.take i.toNat).sum)
    (fun acc st => st = s ∧ acc.toNat = slots.sum)
  · rintro i acc st next st' hi ⟨hState, hAcc⟩ hStep
    subst st
    obtain ⟨act, mid, hAct, hStep⟩ := (bind_ok_iff ..).mp hStep
    obtain ⟨hAct, hMid⟩ := (PositionSlot.get_active_ok_iff ..).mp hAct
    subst mid act
    have hiNat : i.toNat < slots.length := by simpa [slots] using UInt64.lt_iff_toNat_lt.mp hi
    have hSlot : slots[i.toNat] = slotLockedNat (poolLayout.readSlot s pp i) := by
      simp [slots, UInt64.ofNat_toNat]
    have hNext : st' = s ∧ next.toNat = acc.toNat + slots[i.toNat] := by
      rw [hSlot]
      change _ ∧ _ = _ + slotLockedNat (PositionSlot.read s (pp + PoolHdr.size + i * PositionSlot.size))
      unfold slotLockedNat
      split at hStep <;> rename_i hActive
      · rw [ite_eq_left hActive]
        obtain ⟨margin, mid, hMargin, hAdd⟩ := (bind_ok_iff ..).mp hStep
        obtain ⟨hMargin, hMid⟩ := (PositionSlot.get_lockedMargin_ok_iff ..).mp hMargin
        subst mid margin
        obtain ⟨hState, _, _, hValue⟩ := checkedAdd64_toNat hAdd
        exact ⟨hState, hValue⟩
      · rw [ite_eq_right hActive]
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hStep
        exact ⟨rfl, (Nat.add_zero _).symm⟩
    rw [LoopAuto.idx_succ_toNat hi, List.take_succ_eq_append_getElem hiNat,
      List.sum_append, List.sum_singleton, ← hAcc]
    exact hNext
  · rintro acc st result st' ⟨hState, hAcc⟩ hFin
    subst st
    obtain ⟨hResult, hPost⟩ := (pure_ok_iff ..).mp hFin
    have hLength : slots.length ≤ NUM_SLOTS.toNat := by simp [slots]
    rw [List.take_of_length_le hLength] at hAcc
    exact ⟨hPost, (congrArg UInt64.toNat hResult).trans hAcc⟩

private theorem peel_entrypoint {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {sPost : SvmState}
    (h : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ u : PoolAccs.Bundle c metas signers ix progId,
      let ixS : LeanSVM.ByteSlice := { ptr := afterAccsPtr ACC_MEM_LO u.tx.specs + 8, len := UInt64.ofNat ix.size }
      dispatch4 (byteArrayRead ix 0) 0 1 2 3 (armInit u.userPtr u.poolPtr ixS)
        (armDeposit u.userPtr u.poolPtr u.userAtaPtr u.vaultAtaPtr u.mintPtr u.tokProgPtr ixS)
        (armOpenSlot u.userPtr u.poolPtr ixS) (armSumCheck u.poolPtr)
        Err.invalidInstructionData u.tx.sPre = .ok () sPost := by
  unfold entrypoint at h
  rcases (bind_ok_iff ..).mp h with ⟨⟨u0, p0, ua0, va0, m0, t0, ixS, pid⟩, s1, hUnp, h⟩
  obtain ⟨rfl, u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := PoolAccs.unpack_sound hB hUnp
  rcases (bind_ok_iff ..).mp h with ⟨op, s2, hTag, h⟩
  obtain ⟨hs2, _, hOpEq⟩ := readIxTag_bundle u.tx hTag; rw [hs2, hOpEq] at h; exact ⟨u, h⟩

theorem entrypoint_deposit_chain_conserves
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (hB : AgaveTxBounds c metas signers ix) (hOp : byteArrayRead ix 0 = 1)
    {mUser mVault mMint : TxAccMeta} {userAtaAcct vaultAtaAcct : ChainAcct}
    (hM2 : metas[2]? = some mUser) (hUserAta : c.accts mUser.key = some userAtaAcct)
    (hUserInit : userAtaAcct.isInitSplTokenV1) (hUserDel0 : userAtaAcct.splDelegateOpt = 0)
    (hUserNonNat : userAtaAcct.splIsNative = 0)
    (hM3 : metas[3]? = some mVault) (hVaultAta : c.accts mVault.key = some vaultAtaAcct)
    (hVaultInit : vaultAtaAcct.isInitSplTokenV1)
    (hM4 : metas[4]? = some mMint) (hMintSz : 82 ≤ (c.acctOrEmpty mMint.key).data.size)
    (hHand : (serializeTx c metas signers ix progId).cpiHandler = hCpi) {sPost : SvmState}
    (h : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ u : PoolAccs.Bundle c metas signers ix progId, let amt := byteArrayReadU64 ix 1
      10 ≤ ix.size ∧ u.userKey ∈ signers ∧ u.userAtaKey ≠ u.vaultAtaKey ∧ u.tokProgKey = splTokenProgId ∧
      (∃ pool', (commitTx c metas signers sPost).accts u.poolKey = some pool' ∧
        poolLayout.readHdrBytes pool'.data =
          { poolLayout.readHdrBytes u.poolAcct.data with totalDeposits := (poolLayout.readHdrBytes u.poolAcct.data).totalDeposits + amt } ∧
        poolLayout.slotListBytes pool'.data = poolLayout.slotListBytes u.poolAcct.data) ∧
      (∃ ua', (commitTx c metas signers sPost).accts u.userAtaKey = some ua' ∧
        amt.toNat ≤ userAtaAcct.splAmount.toNat ∧ ua'.splAmount = userAtaAcct.splAmount - amt) ∧
      (∃ va', (commitTx c metas signers sPost).accts u.vaultAtaKey = some va' ∧
        vaultAtaAcct.splAmount.toNat + amt.toNat < 2 ^ 64 ∧ va'.splAmount = vaultAtaAcct.splAmount + amt) ∧
      (∀ k a, k ≠ u.poolKey → k ≠ u.userAtaKey → k ≠ u.vaultAtaKey → c.accts k = some a →
        (commitTx c metas signers sPost).accts k = some a) := by
  obtain ⟨u, hDisp⟩ := peel_entrypoint hB h; rw [hOp] at hDisp
  have hArm := dispatch4_arm1 (by decide) hDisp; unfold armDeposit at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨_, s1, hMag, hArm⟩
  have hOrP : u.tx.acct ⟨1, by decide⟩ = u.poolAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.pool_some]
  obtain ⟨hs1, _⟩ := u.tx.lift_checkMagic (u.allNonDup ⟨1, by decide⟩) (by rw [hOrP, u.pool_size]; decide) hMag; rw [hs1] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨_, s2, hTok, hArm⟩
  obtain ⟨hTokId, hs2⟩ := u.tx.lift_checkTokenProg (u.allNonDup ⟨5, by decide⟩) hTok; rw [hs2] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨sameAta, s3, hEqAta, hArm⟩
  obtain ⟨hs3, hEqIff⟩ := u.tx.lift_pubkeyEq_keys (u.allNonDup ⟨2, by decide⟩) (u.allNonDup ⟨3, by decide⟩) hEqAta; rw [hs3] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨_, s4, hReqNe, hArm⟩
  obtain ⟨hNotSame, hs4⟩ := (require_ok_iff ..).mp hReqNe; rw [hs4] at hArm
  have hNeKeys : u.userAtaKey ≠ u.vaultAtaKey := fun heq => by have ht := hEqIff.mpr heq; rw [ht] at hNotSame; cases hNotSame
  rcases (bind_ok_iff ..).mp hArm with ⟨amt, s5, hAmt, hArm⟩
  obtain ⟨hs5, _, hAmtEq⟩ := readIxU64_pre u.tx (by decide) hAmt; rw [hs5] at hArm
  rw [show (1 : UInt64).toNat = 1 from rfl] at hAmtEq
  rcases (bind_ok_iff ..).mp hArm with ⟨dec, s6, hDec, hDep⟩
  obtain ⟨hs6, hFit10, _⟩ := readIxU8_pre u.tx (by decide) hDec; rw [hs6] at hDep
  unfold processDeposit at hDep; rcases (bind_ok_iff ..).mp hDep with ⟨newDep, sMid, hAdd, hCpiOk⟩
  have hf := poolLayout.frame_of_spanValid u.pool_spanValid
  have ⟨hrHdr, _, _, _, hwHdr⟩ := PoolHdr.read_after_add_totalDeposits u.poolData amt newDep u.tx.sPre sMid hf.hdr_spanValid hAdd
  have hSlotListMid := poolLayout.slotList_after_header_write hf (fun g hg => PoolHdr.fieldSpans_fit g hg)
    (StructMemWrites.weaken (by decide) hwHdr)
  rw [hAmtEq] at hrHdr
  have hPreMid : MemStackOr u.tx.sPre sMid (u.tx.inDirtyDataSlots [1]) :=
    hwHdr.to_memStackOr.weaken fun _ => u.tx.inFieldSpan_sub_dirty (u.allNonDup ⟨1, by decide⟩) (by decide)
      u.pool_spanValid (by rw [hOrP, u.pool_size]; decide) (by decide)
  have hsMidDef : sMid = u.tx.sPre.writeU64 (u.poolData + PoolHdr.totalDepositsOff) newDep := ((addU64At_ok_iff ..).mp hAdd).2.2.2
  have hK2 : u.userAtaKey = mUser.key := by
    have hEq := Option.some.inj ((List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) u.tx.hLen)).symm.trans hM2)
    simpa [PoolAccs.Bundle.userAtaKey, TxSlotBundle.key, TxSlotBundle.accMeta] using congrArg TxAccMeta.key hEq
  have hK3 : u.vaultAtaKey = mVault.key := by
    have hEq := Option.some.inj ((List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) u.tx.hLen)).symm.trans hM3)
    simpa [PoolAccs.Bundle.vaultAtaKey, TxSlotBundle.key, TxSlotBundle.accMeta] using congrArg TxAccMeta.key hEq
  have hK4 : u.tx.key ⟨4, by decide⟩ = mMint.key := by
    have hEq := Option.some.inj ((List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) u.tx.hLen)).symm.trans hM4)
    simpa [TxSlotBundle.key, TxSlotBundle.accMeta] using congrArg TxAccMeta.key hEq
  have hOrMint : u.tx.acct ⟨4, by decide⟩ = c.acctOrEmpty mMint.key := by unfold TxSlotBundle.acct; rw [hK4]
  have hBridge := splTransfer_bundle_structArray_commitTx poolLayout u.tx hPol
    (iTok := ⟨5, by decide⟩) (iSrc := ⟨2, by decide⟩) (iMint := ⟨4, by decide⟩)
    (iDst := ⟨3, by decide⟩) (iAuth := ⟨0, by decide⟩) (iTarget := ⟨1, by decide⟩)
    (u.allNonDup _) (u.allNonDup _) (u.allNonDup _) (u.allNonDup _) (u.allNonDup _) (u.allNonDup _)
    (by decide) (by decide) (by decide) hTokId u.pool_some u.pool_writable (by rw [u.pool_size]; decide)
    (hK2 ▸ hUserAta) (hK3 ▸ hVaultAta) hUserInit hVaultInit hUserDel0 hUserNonNat (hOrMint ▸ hMintSz)
    hPreMid (by decide) (by decide) (by decide) (by rw [hsMidDef]; exact hHand)
    (by rw [hsMidDef]; change 376 ≤ STACK_MEM_HI.toNat; decide)
    (by rw [hsMidDef]; change STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat; decide) hCpiOk
  have ⟨hPreHdr, _, hPreSlots⟩ := poolLayout.readBytes_pre u.tx (u.allNonDup ⟨1, by decide⟩) (by rw [hOrP, u.pool_size]; decide)
  rw [hOrP] at hPreHdr hPreSlots
  rcases hBridge with ⟨_, ⟨pool', hPC, _, _, _, hPH, hPL⟩, ⟨ua', hUC, _, _, _, _, _, _, _, _, hUL, hUA⟩, ⟨va', hVC, _, _, _, _, _, _, _, _, hVO, hVA⟩, hUnt⟩
  have hPH' : poolLayout.readHdrBytes pool'.data = PoolHdr.read sMid u.poolData := hPH
  have hPreHdr' : poolLayout.readHdrBytes u.poolAcct.data = PoolHdr.read u.tx.sPre u.poolData := hPreHdr
  rw [hAmtEq] at hUL hUA hVO hVA
  exact ⟨u, hFit10, u.user_signer, hNeKeys, hTokId,
    ⟨pool', hPC, by rw [hPH', hrHdr, ← hPreHdr'], by rw [hPL, hSlotListMid, ← hPreSlots]⟩,
    ⟨ua', hUC, hUL, hUA⟩, ⟨va', hVC, hVO, hVA⟩, hUnt⟩

-- Expose the SDK's shared transfer executor to symbolic execution.
local macro "transferCheckedExecutor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `LeanSVM.CPI `LeanSVM.CPI.cpiExecTransferChecked))

open DispatchAuto in
/-- A successful deposit checks the six-account prefix, invokes SPL Token without PDA seed groups,
    and commits the destination slot as an Agave transaction. -/
theorem entrypoint_deposit_agave_step
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {s t : SvmState}
    {curve : IsOffCurvePda} {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    (env : AgaveTxEnv c metas signers ix progId s 376)
    (signed : ∀ key ∈ signers, allowed key ∧ ¬ curve key)
    (fits : 1 ≤ ix.size) (tag : byteArrayRead ix 0 = 1)
    (run : entrypoint ACC_MEM_LO s = .ok () t) :
    let c' := commitTx c metas signers t
    ProgramAgaveStep progId entrypoint curve pda allowed inbound guard c c' signers ∧
    6 ≤ metas.length ∧ env.isSigner 0 = true ∧ env.dataLen 1 = POOL_SIZE ∧
    accKey s (env.slotPtr 5) = splTokenProgId ∧
    (∃ vault : Fin metas.length, vault.val = 3 ∧ c'.accts (env.key vault) =
      some (readChainAcctFromSlot t (env.key vault) (env.slotPtr 3) (env.acct vault).executable)) ∧
    ∃ call pre, CpiCallSpec call pre t 0 ∧ call.infosLen = 4 ∧ call.seedsLen = 0 ∧
      CpiCallSpec.programKey call pre = readPubkey pre (env.keyPtr 5) := by
  have entryRun := run
  have hTag : s.readU8 (env.toTxEnv.ixSlice.ptr + 0) = 1 := by
    change s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = 1
    rw [env.hSer, serializeTxWithCpi_default]
    have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId env.hBounds 0 (by omega)
    rwa [show UInt64.ofNat 0 = 0 from rfl, tag] at hByte
  simp only [entrypoint, PoolAccs.unpack, unpack6, readIxTag, bind_assoc, pure_bind] at run
  svm_tx_env env
  svm_peel_accounts run with env
  svm_peel_cpi run using
    [@dispatch4, @armDeposit, @checkMagic, @readIxU64, @readIxU8, @processDeposit,
      @CPI.tokenTransferChecked, transferCheckedExecutor, @CPI.writeMeta, @CPI.writeAccountInfo]
  have hReturn := SymExec.step_require run
  have hPost := ((pure_ok_iff ..).mp hReturn.2).2
  have hZero : cpi_rc = 0 := beq_iff_eq.mp hReturn.1
  let vault : Fin metas.length := ⟨3, by omega⟩
  have hWritable := env.writable_of_check (i := vault) (bne_iff_ne.mpr h_wr_3)
  exact ⟨env.target_step signed entryRun, h_count, bne_iff_ne.mpr h_sig_0, h_len_1, htokProg,
    ⟨vault, rfl, env.commit_writable vault t hWritable⟩,
    ⟨_, _, hPost ▸ hZero ▸ h_cpi, rfl, rfl, CpiCallSpec.programKey_of_header (by assumption)⟩⟩

theorem entrypoint_openSlot_chain_isolates
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (hOp : byteArrayRead ix 0 = 2) {sPost : SvmState}
    (h : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ u : PoolAccs.Bundle c metas signers ix progId,
      let idx := byteArrayRead ix 1; let side := byteArrayRead ix 2
      let qty := byteArrayReadU64 ix 3; let margin := byteArrayReadU64 ix 11; let price := byteArrayReadU64 ix 19
      27 ≤ ix.size ∧ idx.toNat < NUM_SLOTS.toNat ∧ side ≤ 1 ∧
      (poolLayout.readHdrBytes u.poolAcct.data).admin ∈ signers ∧
      (poolLayout.readSlotBytes u.poolAcct.data idx.toNat).active = 0 ∧
      (∃ pool', (commitTx c metas signers sPost).accts u.poolKey = some pool' ∧
        poolLayout.readHdrBytes pool'.data =
          { poolLayout.readHdrBytes u.poolAcct.data with totalLocked := (poolLayout.readHdrBytes u.poolAcct.data).totalLocked + margin } ∧
        (poolLayout.readHdrBytes pool'.data).totalLocked.toNat ≤ (poolLayout.readHdrBytes pool'.data).totalDeposits.toNat ∧
        poolLayout.slotListBytes pool'.data =
          (poolLayout.slotListBytes u.poolAcct.data).set idx.toNat ⟨1, side, qty, margin, price⟩ ∧
        (∀ j : Nat, j < NUM_SLOTS.toNat → j ≠ idx.toNat →
          poolLayout.readSlotBytes pool'.data j = poolLayout.readSlotBytes u.poolAcct.data j)) ∧
      (∀ k, k ≠ u.poolKey → (c.accts k = none → metaIsWritable metas k = false) →
        (commitTx c metas signers sPost).accts k = c.accts k) := by
  obtain ⟨u, hDisp⟩ := peel_entrypoint hB h; rw [hOp] at hDisp
  have hArm := dispatch4_arm2 (by decide) (by decide) hDisp; unfold armOpenSlot at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨_, s1, hMag, hArm⟩
  have hOrP : u.tx.acct ⟨1, by decide⟩ = u.poolAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.pool_some]
  obtain ⟨hs1, _⟩ := u.tx.lift_checkMagic (u.allNonDup ⟨1, by decide⟩) (by rw [hOrP, u.pool_size]; decide) hMag; rw [hs1] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨_, s2, hAdm, hArm⟩
  obtain ⟨hAdmEq, hs2⟩ := (PoolHdr.require_admin_ok_iff ..).mp hAdm; rw [hs2] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨idx, s3, hIdx, hArm⟩; obtain ⟨hs3, _, rfl⟩ := readIxU8_pre u.tx (by decide) hIdx; rw [hs3] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨side, s4, hSide, hArm⟩; obtain ⟨hs4, _, rfl⟩ := readIxU8_pre u.tx (by decide) hSide; rw [hs4] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨qty, s5, hQty, hArm⟩; obtain ⟨hs5, _, rfl⟩ := readIxU64_pre u.tx (by decide) hQty; rw [hs5] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨margin, s6, hMargin, hArm⟩; obtain ⟨hs6, _, rfl⟩ := readIxU64_pre u.tx (by decide) hMargin; rw [hs6] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨price, s7, hPrice, hArm⟩; obtain ⟨hs7, hFit27, rfl⟩ := readIxU64_pre u.tx (by decide) hPrice; rw [hs7] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨_, s8, hIdxLt, hArm⟩; obtain ⟨hIdxOk, hs8⟩ := (require_ok_iff ..).mp hIdxLt; rw [hs8] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨_, s9, hSideLe, hOpen⟩; obtain ⟨hSideOk, hs9⟩ := (require_ok_iff ..).mp hSideLe; rw [hs9] at hOpen
  have hIdxNat : (byteArrayRead ix 1).toUInt64.toNat < NUM_SLOTS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxOk)
  have hIdxU8 : (byteArrayRead ix 1).toNat < NUM_SLOTS.toNat := by simpa [UInt8.toNat_toUInt64] using hIdxNat
  have ⟨hAct0, _, hHdr1, hSol, _, hKeep, hList, hWr⟩ := processOpenSlot_spec u.pool_spanValid hIdxNat hOpen
  have hDirty := poolLayout.writesWithinLayout_dirty u.tx (u.allNonDup ⟨1, by decide⟩) (by rw [hOrP, u.pool_size]; decide) hWr
  obtain ⟨pool', hPC, _, _, _, hPostH, hPostSlots, hPostL⟩ :=
    poolLayout.readBytes_commitTx u.tx rfl hDirty (u.allNonDup ⟨1, by decide⟩) u.pool_some (by rw [u.pool_size]; decide) u.pool_writable
  have ⟨hPreH, hPreSlots, hPreL⟩ := poolLayout.readBytes_pre u.tx (u.allNonDup ⟨1, by decide⟩) (by rw [hOrP, u.pool_size]; decide)
  rw [hOrP] at hPreH hPreSlots hPreL
  have hAdmSign : (poolLayout.readHdrBytes u.poolAcct.data).admin ∈ signers := by
    have hK := u.tx.lift_read_keyPtr (u.allNonDup ⟨0, by decide⟩)
    have hPreH' : poolLayout.readHdrBytes u.poolAcct.data = PoolHdr.read u.tx.sPre u.poolData := hPreH
    have hAdm : (PoolHdr.read u.tx.sPre u.poolData).admin = u.userKey := by
      change (PoolHdr.read u.tx.sPre (AccountView.dataPtr u.poolPtr)).admin = readPubkey u.tx.sPre (AccountView.keyPtr (u.tx.slotPtr 0)) at hAdmEq
      exact hAdmEq.trans hK
    rw [hPreH', hAdm]; exact u.user_signer
  refine ⟨u, hFit27, hIdxU8, of_decide_eq_true hSideOk, hAdmSign,
    by rw [hPreSlots _ hIdxU8]; simpa [UInt8.toNat_toUInt64] using hAct0,
    ⟨pool', hPC, by rw [hPostH, hHdr1, ← hPreH]; rfl, by rw [hPostH]; exact hSol, by rw [hPostL, hList, ← hPreL]; rfl, ?_⟩, ?_⟩
  · intro j hj hne
    have hjU : (UInt64.ofNat j).toNat < NUM_SLOTS.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj NUM_SLOTS.toNat_lt)]; exact hj
    rw [hPostSlots j hj, hPreSlots j hj, hKeep (UInt64.ofNat j) hjU (fun heq => hne (by
      have := congrArg UInt64.toNat heq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj NUM_SLOTS.toNat_lt), UInt8.toNat_toUInt64] at this; exact this))]
  · exact fun k hk hNN => u.commit_untouched rfl hDirty (fun i hi hm => by
      have : i = ⟨1, by decide⟩ := Fin.ext (List.mem_singleton.mp hm); subst this; exact hk hi.symm) hNN

theorem entrypoint_sumCheck_chain_sound
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) (hOp : byteArrayRead ix 0 = 3) {sPost : SvmState}
    (h : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ u : PoolAccs.Bundle c metas signers ix progId, sPost = u.tx.sPre ∧
      ((List.finRange NUM_SLOTS.toNat).map fun j => slotLockedNat (poolLayout.readSlotBytes u.poolAcct.data j.val)).sum =
      (poolLayout.readHdrBytes u.poolAcct.data).totalLocked.toNat := by
  obtain ⟨u, hDisp⟩ := peel_entrypoint hB h; rw [hOp] at hDisp
  have hArm := dispatch4_arm3 (by decide) (by decide) (by decide) hDisp; unfold armSumCheck at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨_, s1, hMag, hArm⟩
  have hOrP : u.tx.acct ⟨1, by decide⟩ = u.poolAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [u.pool_some]
  obtain ⟨hs1, _⟩ := u.tx.lift_checkMagic (u.allNonDup ⟨1, by decide⟩) (by rw [hOrP, u.pool_size]; decide) hMag; rw [hs1] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨total, s2, hLoop, hArm⟩
  obtain ⟨hs2, hSum⟩ := sumLockedLoop_spec u.poolData hLoop; rw [hs2] at hArm
  rcases (bind_ok_iff ..).mp hArm with ⟨locked, s3, hLocked, hReq⟩
  obtain ⟨hLockedEq, hs3⟩ := (PoolHdr.get_totalLocked_ok_iff ..).mp hLocked; rw [hs3] at hReq
  obtain ⟨hEq, hsPost⟩ := (require_ok_iff ..).mp hReq
  have ⟨hPreH, hPreSlots, _⟩ := poolLayout.readBytes_pre u.tx (u.allNonDup ⟨1, by decide⟩) (by rw [hOrP, u.pool_size]; decide)
  rw [hOrP] at hPreH hPreSlots
  refine ⟨u, hsPost, ?_⟩
  have hPreH' : poolLayout.readHdrBytes u.poolAcct.data = PoolHdr.read u.tx.sPre u.poolData := hPreH
  have hLockedEq' : locked = (PoolHdr.read u.tx.sPre u.poolData).totalLocked := hLockedEq
  have hHdrEq : (poolLayout.readHdrBytes u.poolAcct.data).totalLocked.toNat = total.toNat := by
    rw [hPreH', ← hLockedEq', ← beq_iff_eq.mp hEq]
  have hListEq :
      ((List.finRange NUM_SLOTS.toNat).map fun j => slotLockedNat (poolLayout.readSlotBytes u.poolAcct.data j.val)) =
      ((List.finRange NUM_SLOTS.toNat).map fun j => slotLockedNat (poolLayout.readSlot u.tx.sPre u.poolData (UInt64.ofNat j.val))) :=
    List.map_congr_left fun j _ =>
      congrArg slotLockedNat (hPreSlots j.val j.isLt : poolLayout.readSlotBytes u.poolAcct.data j.val = poolLayout.readSlot u.tx.sPre u.poolData (UInt64.ofNat j.val))
  rw [hHdrEq, hSum, hListEq]

/-! ### Constructive Liveness (`ConstructiveAuto` + `StructUpdateAuto`) -/

open ConstructiveAuto in
/-- **Constructive liveness + solvency safety for `OpenSlot`**: on a valid pool whose slot `idx` is inactive
    and whose margin fits and is covered by the deposits, `processOpenSlot` is *constructed* (`svm_fwd_run`)
    to succeed; the slot reads back exactly as opened, `totalLocked` grows by `margin`, `totalDeposits` is
    untouched, and the pool stays solvent (`totalLocked ≤ totalDeposits`). -/
theorem processOpenSlot_live {pp idx : Ptr} {s : SvmState} (side : UInt8) (qty margin price : UInt64)
    (hv : SpanValid pp PoolHdr.size) (hSlot : SpanValid (pp + PoolHdr.size + idx * PositionSlot.size) PositionSlot.size)
    (hd : spansDisjoint pp PoolHdr.size (pp + PoolHdr.size + idx * PositionSlot.size) PositionSlot.size)
    (hAct : (s.readU8 (pp + PoolHdr.size + idx * PositionSlot.size + PositionSlot.activeOff) == 0) = true)
    (hFits : (PoolHdr.read s pp).totalLocked.toNat + margin.toNat < 2 ^ 64)
    (hSolv : (PoolHdr.read s pp).totalLocked + margin ≤ (PoolHdr.read s pp).totalDeposits) :
    ∃ t, processOpenSlot pp idx side qty margin price s = .ok () t ∧
      PositionSlot.read t (pp + PoolHdr.size + idx * PositionSlot.size) = ⟨1, side, qty, margin, price⟩ ∧
      (PoolHdr.read t pp).totalLocked = (PoolHdr.read s pp).totalLocked + margin ∧
      (PoolHdr.read t pp).totalDeposits = (PoolHdr.read s pp).totalDeposits ∧
      (PoolHdr.read t pp).totalLocked ≤ (PoolHdr.read t pp).totalDeposits := by
  have f1 := (hv.field_noWrap (off := PoolHdr.totalLockedOff) (w := 8) (by decide)).2.1
  have f2 := (hv.field_noWrap (off := PoolHdr.totalDepositsOff) (w := 8) (by decide)).2.1
  have g1 := (hSlot.field_noWrap (off := PositionSlot.activeOff) (w := 1) (by decide)).2.1
  have g2 := (hSlot.field_noWrap (off := PositionSlot.sideOff) (w := 1) (by decide)).2.1
  have g3 := (hSlot.field_noWrap (off := PositionSlot.qtyOff) (w := 8) (by decide)).2.1
  have g4 := (hSlot.field_noWrap (off := PositionSlot.lockedMarginOff) (w := 8) (by decide)).2.1
  have g5 := (hSlot.field_noWrap (off := PositionSlot.entryPriceOff) (w := 8) (by decide)).2.1
  have core : ∃ t, processOpenSlot pp idx side qty margin price s = .ok () t ∧
      PositionSlot.read t (pp + PoolHdr.size + idx * PositionSlot.size) = ⟨1, side, qty, margin, price⟩ ∧
      (PoolHdr.read t pp).totalLocked = (PoolHdr.read s pp).totalLocked + margin ∧
      (PoolHdr.read t pp).totalDeposits = (PoolHdr.read s pp).totalDeposits := by
    unfold processOpenSlot
    svm_fwd_run
    svm_pres_close
  obtain ⟨t, hrun, hslot, hl, hdep⟩ := core
  exact ⟨t, hrun, hslot, hl, hdep, by rw [hl, hdep]; exact hSolv⟩

/-! ### Multi-Account Step Frames (`AccountFrameAuto`) -/

open AccountFrameAuto in
/-- **Account frame for `OpenSlot`**: the header phase and the slot phase of `processOpenSlot`
    compose (`svm_step_compose`) into one stack-free `StepFrame` over the pool header and the
    opened slot. Refining the pool account of a pairwise-disjoint account list into these two
    regions shows that the user and vault token balances (SPL `amount`, offset 64) are unchanged. -/
theorem processOpenSlot_account_frame {pp idx ua va : Ptr} {side : UInt8} {qty margin price : UInt64}
    {s s' : SvmState} (hv : SpanValid pp POOL_SIZE) (hIdx : idx.toNat < NUM_SLOTS.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAccts : DisjointSpans [(pp, POOL_SIZE), (ua, 165), (va, 165)])
    (hvU : SpanValid ua 165) (hvV : SpanValid va 165)
    (h : processOpenSlot pp idx side qty margin price s = .ok () s') :
    let slot := pp + PoolHdr.size + idx * PositionSlot.size
    StepFrame (WallOf [(pp, PoolHdr.size), (slot, PositionSlot.size)]) 0 s s' ∧
      s'.readU64 (ua + 64) = s.readU64 (ua + 64) ∧ s'.readU64 (va + 64) = s.readU64 (va + 64) := by
  intro slot
  have hf := poolLayout.frame_of_spanValid hv
  have hvH : SpanValid pp PoolHdr.size := poolLayout.hdr_spanValid hf
  have hvS : SpanValid slot PositionSlot.size := poolLayout.slot_spanValid hf hIdx
  have hHS : spansDisjoint pp PoolHdr.size slot PositionSlot.size := poolLayout.hdr_disj_slot hf hIdx
  have hSlotAt : slot.toNat = pp.toNat + 64 + idx.toNat * 32 := hf.slotPtr_toNat hIdx
  unfold processOpenSlot at h
  svm_symexec h 5 with hHdr hHdrStack -- check the slot, lock the margin, check the deposits
  svm_symexec h with hSlot hSlotStack -- write the five slot fields
  have frame : StepFrame (WallOf [(pp, PoolHdr.size), (slot, PositionSlot.size)]) 0 s s' := by
    svm_step_compose
  have hRegions : DisjointSpans [(pp, PoolHdr.size), (slot, PositionSlot.size), (ua, 165), (va, 165)] :=
    hAccts.refine (ws := [(pp, PoolHdr.size), (slot, PositionSlot.size)]) (by svm_within)
      (by svm_disjoint_spans)
  have hU : AccMemUnchanged s s' ua 165 :=
    frame.unchanged_at hRegions (i := 2) (by simp) (by svm_wall_sub) hvU hHi
  have hV : AccMemUnchanged s s' va 165 :=
    frame.unchanged_at hRegions (i := 3) (by simp) (by svm_wall_sub) hvV hHi
  exact ⟨frame, (hU.readU64 hvU (by decide)).symm, (hV.readU64 hvV (by decide)).symm⟩

/-! ### Constructive Multi-Transaction Agave Trace (`ConstructiveChainAuto`) -/

namespace ChainShowcase

open ConstructiveChainAuto TxCommitFrame

/-- The six `PoolAccs` metas: signer, pool, the two token accounts, mint and the token program. -/
def poolMetas (user pool userAta vaultAta mint : Pubkey) : List TxAccMeta :=
  [⟨user, false⟩, ⟨pool, true⟩, ⟨userAta, true⟩, ⟨vaultAta, true⟩, ⟨mint, false⟩,
    ⟨splTokenProgId, false⟩]

variable {c : Chain} {user pool userAta vaultAta mint pid : Pubkey} {ix : ByteArray}

local notation "M" => poolMetas user pool userAta vaultAta mint
local macro "slot!" : term => `(by simp [poolMetas])

/-- `processInit` runs from the serialized pre-state of an `Init` transaction. -/
private theorem init_handler (S : ChainTxSetup c M [user] ix pid)
    (size : (S.slots.acct ⟨1, slot!⟩).data.size = 576) :
    ∃ t, processInit (AccountView.dataPtr (S.slots.slotPtr 1)) (AccountView.keyPtr (S.slots.slotPtr 0))
      (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1)) S.slots.sPre = .ok () t := by
  have f₁ := S.facts 1 slot!
  have g₁ := f₁.field (off := PoolHdr.magicOff) (w := 4) (by rw [size]; decide)
  have g₂ := f₁.field (off := PoolHdr.adminOff) (w := 32) (by rw [size]; decide)
  have g₃ := f₁.field (off := PoolHdr.totalDepositsOff) (w := 8) (by rw [size]; decide)
  have g₄ := f₁.field (off := PoolHdr.totalLockedOff) (w := 8) (by rw [size]; decide)
  have g₅ := f₁.field (off := PoolHdr.feeBpsOff) (w := 8) (by rw [size]; decide)
  have key := Nat.le_of_lt (S.facts 0 slot!).keySpan.2
  have kd := S.key_data_disjoint (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne Nat.one_ne_zero)
    (off := PoolHdr.adminOff) (w := 32) (by rw [size]; decide)
  unfold processInit
  -- no dirty-slot footprint is needed here, so the slot pointers can be opaque too
  generalize TxSlotBundle.slotPtr (ChainTxSetup.slots S) 0 = a₀ at *
  generalize TxSlotBundle.slotPtr (ChainTxSetup.slots S) 1 = a₁ at *
  svm_chain_fwd S

/-- The `Init` arm of the real `entrypoint` runs `processInit` after its account and instruction checks. -/
private theorem init_entry (S : ChainTxSetup c M [user] ix pid) (tag : byteArrayRead ix 0 = 0)
    (packet : 9 ≤ ix.size) (owner : (S.slots.acct ⟨1, slot!⟩).owner = pid)
    (size : (S.slots.acct ⟨1, slot!⟩).data.size = 576)
    (uninit : byteArrayReadU32 (S.slots.acct ⟨1, slot!⟩).data 0 = 0)
    {t : SvmState} (run : processInit (AccountView.dataPtr (S.slots.slotPtr 1)) (AccountView.keyPtr (S.slots.slotPtr 0))
      (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1)) S.slots.sPre = .ok () t) :
    entrypoint ACC_MEM_LO S.slots.sPre = .ok () t := by
  have f₁ := S.facts 1 slot!
  have nd : ∀ j : Fin (poolMetas user pool userAta vaultAta mint).length, j.val < 6 → S.slots.nonDup j = true :=
    fun _ _ => rfl
  have hp := TxForward.fwd_unpack6 S.slots Err.invalidAccountData (by simp [poolMetas]) nd
  have sig := (S.facts 0 slot!).signer_ne (List.mem_singleton_self _)
  have w₁ := f₁.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)
  have w₂ := (S.facts 2 slot!).writable_ne (S.metaWritable ⟨2, slot!⟩ rfl)
  have w₃ := (S.facts 3 slot!).writable_ne (S.metaWritable ⟨3, slot!⟩ rfl)
  have own := f₁.owned owner
  have len : S.slots.sPre.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = POOL_SIZE := by
    rw [f₁.dataLen, size]; rfl
  have op := S.ixTag 0 (by change 0 < _; omega) tag
  have mag : S.slots.sPre.readU32 (AccountView.dataPtr (S.slots.slotPtr 1)) = 0 := by
    have r := f₁.readU32 0 (by rw [size]; decide)
    rw [u64_add_0] at r; exact r.trans uninit
  have m₁ : (1 : UInt64) ≤ (TxBuilderAuto.ixSlice S.slots).len :=
    UInt64.le_iff_toNat_le.mpr (by rw [S.ixLen]; change 1 ≤ _; omega)
  have m₉ : (1 : UInt64) + 8 ≤ (TxBuilderAuto.ixSlice S.slots).len :=
    UInt64.le_iff_toNat_le.mpr (by rw [S.ixLen]; change 9 ≤ _; omega)
  unfold entrypoint PoolAccs.unpack
  svm_chain_fwd S using [hp, run]
/-- A constructed `Init` transaction: the real `entrypoint` succeeds, writes only the pool's data, and
    the pool header reads back initialized with the caller as admin and the instruction's fee. -/
theorem init_step (S : ChainTxSetup c M [user] ix pid) (tag : byteArrayRead ix 0 = 0) (packet : 9 ≤ ix.size)
    (owner : (S.slots.acct ⟨1, slot!⟩).owner = pid) (size : (S.slots.acct ⟨1, slot!⟩).data.size = 576)
    (uninit : byteArrayReadU32 (S.slots.acct ⟨1, slot!⟩).data 0 = 0) :
    ∃ t, entrypoint ACC_MEM_LO S.slots.sPre = .ok () t ∧
      MemStackOr S.slots.sPre t (dirtyData S.slots [⟨1, slot!⟩]) ∧
      PoolHdr.read t (AccountView.dataPtr (S.slots.slotPtr 1)) =
        ⟨POOL_MAGIC, user, 0, 0, byteArrayReadU64 ix 1⟩ := by
  obtain ⟨t, run⟩ := init_handler S size
  have f₀ := S.facts 0 slot!
  have f₁ := S.facts 1 slot!
  have hDisj := S.key_data_disjoint (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩) (Fin.ne_of_val_ne Nat.one_ne_zero)
    (off := 0) (w := PoolHdr.size) (by rw [size]; decide)
  rw [u64_add_0] at hDisj
  have hv := f₁.spanValid (w := PoolHdr.size) (by rw [size]; decide)
  obtain ⟨post, writes⟩ := processInit_spec hv f₀.keySpan hDisj run
  refine ⟨t, init_entry S tag packet owner size uninit run,
    S.slots.dirty_of_structWrites (i := ⟨1, slot!⟩) rfl (List.mem_singleton_self _) hv (by rw [size]; decide)
      (fun g hg => PoolHdr.fieldSpans_fit g hg) writes, ?_⟩
  rw [post, show readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 0)) = user from f₀.key,
    S.ixWord 1 (by change 1 + 8 ≤ _; omega)]
  rfl

/-- **Two constructive `Init` transactions on two pools** (`ConstructiveChainAuto`): a
    `ProgramAgaveTrace` over the real `entrypoint`. The second transaction's preconditions come from
    the first one's frame (`view`), its `ChainTxSetup` reuses the committed `ChainDataBounded`, the
    first pool's committed header survives the second transaction, and a foreign account is preserved
    bit-for-bit across the whole trace. -/
theorem init_two_pools_trace {P : AgavePolicy} {c₀ : Chain} {poolA poolB foreign : Pubkey}
    {ixA ixB : ByteArray} {a b fa : ChainAcct} (hc : ChainDataBounded c₀)
    (keysA : ((poolMetas user poolA userAta vaultAta mint).map TxAccMeta.key).Nodup)
    (keysB : ((poolMetas user poolB userAta vaultAta mint).map TxAccMeta.key).Nodup) (hAB : poolA ≠ poolB)
    (signed : P.Signed [user]) (hA : c₀.accts poolA = some a) (hB : c₀.accts poolB = some b)
    (ownA : a.owner = pid) (ownB : b.owner = pid) (sizeA : a.data.size = 576) (sizeB : b.data.size = 576)
    (freshA : byteArrayReadU32 a.data 0 = 0) (freshB : byteArrayReadU32 b.data 0 = 0)
    (tagA : byteArrayRead ixA 0 = 0) (tagB : byteArrayRead ixB 0 = 0)
    (lenA : 9 ≤ ixA.size ∧ ixA.size ≤ PACKET_DATA_SIZE) (lenB : 9 ≤ ixB.size ∧ ixB.size ≤ PACKET_DATA_SIZE)
    (hForeign : c₀.accts foreign = some fa) (out : foreign ∉ [poolA, poolB]) :
    ∃ c₂, P.Trace pid entrypoint c₀ c₂ ∧ ConstructiveChainTrace P pid entrypoint [poolA, poolB] c₀ c₂ ∧
      c₂.accts foreign = some fa ∧
      PoolHdr.readBytes (c₂.acctOrEmpty poolA).data = ⟨POOL_MAGIC, user, 0, 0, byteArrayReadU64 ixA 1⟩ ∧
      PoolHdr.readBytes (c₂.acctOrEmpty poolB).data = ⟨POOL_MAGIC, user, 0, 0, byteArrayReadU64 ixB 1⟩ := by
  have count (p : Pubkey) : (poolMetas user p userAta vaultAta mint).length ≤ MAX_TX_ACCOUNTS := by
    change 6 ≤ 255; decide
  -- tx 1: `Init` on pool A
  let SA : ChainTxSetup c₀ (poolMetas user poolA userAta vaultAta mint) [user] ixA pid :=
    ⟨hc, count _, lenA.2, keysA⟩
  have eA : SA.slots.acct ⟨1, slot!⟩ = a := (SA.acct_eq _ poolA).trans (acctOrEmpty_of_lookup hA)
  obtain ⟨t₁, run₁, frame₁, hdr₁⟩ :=
    init_step SA tagA lenA.1 (by rw [eA]; exact ownA) (by rw [eA]; exact sizeA) (by rw [eA]; exact freshA)
  have p₁ := constructive_agave_step (P := P) SA signed run₁ frame₁ (by svm_slots_writable)
  -- tx 2: `Init` on pool B, whose account tx 1 left untouched
  let SB : ChainTxSetup _ (poolMetas user poolB userAta vaultAta mint) [user] ixB pid :=
    ⟨p₁.bounded, count _, lenB.2, keysB⟩
  have eB : SB.slots.acct ⟨1, slot!⟩ = b :=
    (SB.acct_eq _ poolB).trans ((p₁.view poolB (show poolB ∉ [poolA] by simpa using hAB.symm)).trans
      (acctOrEmpty_of_lookup hB))
  obtain ⟨t₂, run₂, frame₂, hdr₂⟩ :=
    init_step SB tagB lenB.1 (by rw [eB]; exact ownB) (by rw [eB]; exact sizeB) (by rw [eB]; exact freshB)
  have p₂ := constructive_agave_step (P := P) SB signed run₂ frame₂ (by svm_slots_writable)
  have tr := p₁.chain.trans p₂.chain
  have rA := p₁.readStruct (List.mem_singleton_self _) poolA (svm_codec PoolHdr) (by rw [eA, sizeA]; decide)
  have rB := p₂.readStruct (List.mem_singleton_self _) poolB (svm_codec PoolHdr) (by rw [eB, sizeB]; decide)
  refine ⟨_, tr.trace, tr, tr.lookup out hForeign, ?_, rB.trans hdr₂⟩
  rw [p₂.view poolA (show poolA ∉ [poolB] by simpa using hAB)]
  exact rA.trans hdr₁

end ChainShowcase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "Examples.TypedPerpPool.")

end Examples.TypedPerpPool

/-
  Examples.BondingCurve
  Solana Bonding Curve Token Launchpad (Pump-style virtual constant-product curve)
  written in Lean 4 with kernel-checked curve-invariant & solvency proofs!

  Features:
  - Virtual-reserve constant-product curve (`virtualSol * virtualTokens = k`)
  - Works with BOTH SPL Token AND SPL Token-2022 mints via PDA-signed `MintTo` & `Burn` CPIs!
  - Zero-CPI direct lamport refund on `Sell` (program owns curve PDA vault -> saves 1,000+ CUs!)
  - Configurable protocol fee bps + hard `maxSupply` cap + buyer/seller slippage protection

  Curve State Account Layout (96 bytes):
    [0]      initialized : u8
    [1]      bump        : u8   (PDA mint authority: ["curv", curve_key, bump])
    [2]      decimals    : u8
    [8..40]  mint        : Pubkey
    [40..48] virtualSol  : u64
    [48..56] virtualTok  : u64
    [56..64] realSol     : u64
    [64..72] supply      : u64  (circulating supply minted - burned)
    [72..80] maxSupply   : u64
    [80..88] feeBps      : u64
    [88..96] accruedFees : u64
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace Examples.BondingCurve

private abbrev tagCurv : UInt32 := 0x76727563 -- "curv" LE

private abbrev cInit   : UInt64 := 0
private abbrev cBump   : UInt64 := 1
private abbrev cDec    : UInt64 := 2
private abbrev cMint   : UInt64 := 8
private abbrev cVSol   : UInt64 := 40
private abbrev cVTok   : UInt64 := 48
private abbrev cRSol   : UInt64 := 56
private abbrev cSupply : UInt64 := 64
private abbrev cMaxSup : UInt64 := 72
private abbrev cFeeBps : UInt64 := 80
private abbrev cFees   : UInt64 := 88

/-- Pure bonding curve buy output formula (`tokensOut`). -/
def calcBuyTokens (vSol vTok lamportsIn feeBps : Nat) : Nat :=
  let fee := (lamportsIn * feeBps) / 10000
  let netSol := lamportsIn - fee
  (netSol * vTok) / (vSol + netSol)

/-- Pure bonding curve sell refund formula (`netSolOut`). -/
def calcSellSol (vSol vTok tokensIn feeBps : Nat) : Nat :=
  let gross := (tokensIn * vSol) / (vTok + tokensIn)
  let fee := (gross * feeBps) / 10000
  gross - fee

private abbrev cSize : UInt64 := 96

@[noinline] private def handleInitCurve (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 35) Err.invalidInstructionData
  let curve := a0
  let mint  ← AccountView.nextCursor curve
  SolanaM.require (← AccountView.isWritable curve) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen curve) == cSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 curve cInit) == 0) Err.accountAlreadyInitialized

  let bump   ← loadU8  ixPtr 1
  let dec    ← loadU8  ixPtr 2
  let vSol   ← loadU64 ixPtr 3
  let vTok   ← loadU64 ixPtr 11
  let maxSup ← loadU64 ixPtr 19
  let feeBps ← loadU64 ixPtr 27
  SolanaM.require (vSol > 0 && vTok > 0 && maxSup > 0 && feeBps <= 1000) Err.invalidArgument

  zeroWords (AccountView.dataPtr curve) 0 (cSize >>> 3)
  AccountView.writeDataU8  curve cInit 1
  AccountView.writeDataU8  curve cBump bump
  AccountView.writeDataU8  curve cDec dec
  pubkeyCopy (AccountView.dataPtr curve + cMint) (AccountView.keyPtr mint)
  AccountView.writeDataU64 curve cVSol vSol
  AccountView.writeDataU64 curve cVTok vTok
  AccountView.writeDataU64 curve cRSol 0
  AccountView.writeDataU64 curve cSupply 0
  AccountView.writeDataU64 curve cMaxSup maxSup
  AccountView.writeDataU64 curve cFeeBps feeBps
  AccountView.writeDataU64 curve cFees 0

@[noinline] private def handleBuy (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let buyer    := a0
  let curve    ← AccountView.nextCursor buyer
  let pdaAuth  ← AccountView.nextCursor curve
  let mint     ← AccountView.nextCursor pdaAuth
  let buyerAta ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor buyerAta
  let sysProg  ← AccountView.nextCursor tokProg

  SolanaM.require (← AccountView.isSigner buyer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable curve) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen curve) == cSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 curve cInit) == 1) Err.uninitializedAccount
  checkTokenOr2022Prog tokProg
  checkSystemProg sysProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cMint) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr buyer) (AccountView.keyPtr curve))) Err.invalidArgument

  let lamportsIn   ← loadU64 ixPtr 1
  let minTokensOut ← loadU64 ixPtr 9
  SolanaM.require (lamportsIn > 0) Err.invalidArgument

  let vSol   ← AccountView.readDataU64 curve cVSol
  let vTok   ← AccountView.readDataU64 curve cVTok
  let rSol   ← AccountView.readDataU64 curve cRSol
  let supply ← AccountView.readDataU64 curve cSupply
  let maxSup ← AccountView.readDataU64 curve cMaxSup
  let feeBps ← AccountView.readDataU64 curve cFeeBps
  let fees   ← AccountView.readDataU64 curve cFees

  let fee ← mulDiv64 lamportsIn feeBps 10000
  let netSol := lamportsIn - fee
  let newVSol ← checkedAdd64 vSol netSol
  let tokensOut ← mulDiv64 netSol vTok newVSol
  SolanaM.require (tokensOut >= minTokensOut && tokensOut > 0 && tokensOut < vTok) Err.invalidArgument

  let newSupply ← checkedAdd64 supply tokensOut
  SolanaM.require (newSupply <= maxSup) Err.invalidArgument

  systemTransfer sysProg buyer curve lamportsIn
  let bump ← AccountView.readDataU8 curve cBump
  tokenMintToSigned tokProg mint buyerAta pdaAuth tokensOut tagCurv (AccountView.keyPtr curve) bump

  let newRSol ← checkedAdd64 rSol netSol
  let newFees ← checkedAdd64 fees fee
  AccountView.writeDataU64 curve cVSol newVSol
  AccountView.writeDataU64 curve cVTok (vTok - tokensOut)
  AccountView.writeDataU64 curve cRSol newRSol
  AccountView.writeDataU64 curve cSupply newSupply
  AccountView.writeDataU64 curve cFees newFees

@[noinline] private def handleSell (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 17) Err.invalidInstructionData
  let seller    := a0
  let curve     ← AccountView.nextCursor seller
  let mint      ← AccountView.nextCursor curve
  let sellerAta ← AccountView.nextCursor mint
  let tokProg   ← AccountView.nextCursor sellerAta

  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable curve) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable seller) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen curve) == cSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 curve cInit) == 1) Err.uninitializedAccount
  checkTokenOr2022Prog tokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + cMint) (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr curve) (AccountView.keyPtr seller))) Err.invalidArgument

  let tokensIn       ← loadU64 ixPtr 1
  let minLamportsOut ← loadU64 ixPtr 9
  SolanaM.require (tokensIn > 0) Err.invalidArgument

  let vSol   ← AccountView.readDataU64 curve cVSol
  let vTok   ← AccountView.readDataU64 curve cVTok
  let rSol   ← AccountView.readDataU64 curve cRSol
  let supply ← AccountView.readDataU64 curve cSupply
  let feeBps ← AccountView.readDataU64 curve cFeeBps
  let fees   ← AccountView.readDataU64 curve cFees

  SolanaM.require (tokensIn <= supply) Err.insufficientFunds
  let newVTok ← checkedAdd64 vTok tokensIn
  let grossSol ← mulDiv64 tokensIn vSol newVTok
  let fee ← mulDiv64 grossSol feeBps 10000
  let netSol := grossSol - fee
  SolanaM.require (netSol >= minLamportsOut && netSol > 0 && grossSol <= rSol) Err.insufficientFunds

  tokenBurn tokProg sellerAta mint seller tokensIn

  let curveLam  ← AccountView.lamports curve
  let newCurLam ← checkedSub64 curveLam netSol Err.insufficientFunds
  let sellLam   ← AccountView.lamports seller
  let newSelLam ← checkedAdd64 sellLam netSol
  AccountView.setLamports curve newCurLam
  AccountView.setLamports seller newSelLam

  let newFees ← checkedAdd64 fees fee
  AccountView.writeDataU64 curve cVSol (vSol - grossSol)
  AccountView.writeDataU64 curve cVTok newVTok
  AccountView.writeDataU64 curve cRSol (rSol - grossSol)
  AccountView.writeDataU64 curve cSupply (supply - tokensIn)
  AccountView.writeDataU64 curve cFees newFees

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    handleInitCurve a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleBuy a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 5) Err.notEnoughAccountKeys
    handleSell a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification Theorems (Kernel-Checked, 0 `sorry`) -/

/-- Formal theorem: Buying on the bonding curve NEVER decreases the virtual invariant `k = vSol * vTok`! -/
theorem curve_buy_preserves_k (vSol vTok lamportsIn feeBps : Nat) :
    let fee := (lamportsIn * feeBps) / 10000
    let netSol := lamportsIn - fee
    let tokOut := calcBuyTokens vSol vTok lamportsIn feeBps
    (vSol + netSol) * (vTok - tokOut) ≥ vSol * vTok := by
  dsimp only [calcBuyTokens]
  let netSol := lamportsIn - (lamportsIn * feeBps) / 10000
  change (vSol + netSol) * (vTok - (netSol * vTok) / (vSol + netSol)) ≥ vSol * vTok
  by_cases hz : vSol + netSol = 0
  · have hv0 : vSol = 0 := by omega
    simp [hv0]
  · let out := (netSol * vTok) / (vSol + netSol)
    change (vSol + netSol) * (vTok - out) ≥ vSol * vTok
    have hmul : out * (vSol + netSol) ≤ netSol * vTok := Nat.div_mul_le_self (netSol * vTok) (vSol + netSol)
    rw [Nat.mul_sub_left_distrib]
    have hsub : (vSol + netSol) * out ≤ netSol * vTok := by simpa [Nat.mul_comm] using hmul
    have hexp : (vSol + netSol) * vTok = vSol * vTok + netSol * vTok := Nat.add_mul vSol netSol vTok
    omega

/-- Formal theorem: Selling NEVER returns more SOL than the virtual SOL reserve (`calcSellSol < vSol`). -/
theorem curve_sell_bounded_by_reserve (vSol vTok tokensIn feeBps : Nat)
    (hsol : vSol > 0) (htok : vTok > 0) :
    calcSellSol vSol vTok tokensIn feeBps < vSol := by
  dsimp only [calcSellSol]
  have hpos : 0 < vTok + tokensIn := by omega
  have hgross : (tokensIn * vSol) / (vTok + tokensIn) < vSol := by
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    have : tokensIn * vSol < (vTok + tokensIn) * vSol := by
      rw [Nat.add_mul]
      have : 0 < vTok * vSol := Nat.mul_pos htok hsol
      omega
    simpa [Nat.mul_comm] using this
  omega

section FormalVerification

open LeanSVM.Verify LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.TxCommitAuto

private theorem dataWord (account : AccountView) (offset : UInt64) :
    account + (ABI.accDataOffset + offset) = AccountView.dataPtr account + offset :=
  (UInt64.add_assoc ..).symm

private theorem wrapPrefix {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId n)
    {k : UInt64} {body : UInt64 → AccountView → Ptr → UInt64 → SolanaM Unit}
    (hRun : (SolanaM.require (UInt64.ofNat b.specs.length >= k) Err.notEnoughAccountKeys >>=
      fun _ => body (b.slotPtr 0) (b.ixSlice.ptr + b.ixSlice.len) b.ixSlice.ptr b.ixSlice.len)
      b.sPre = .ok () t) :
    (do
      let (cnt, a0, ixS, pid) ← Input.parseIxOnly ACC_MEM_LO
      SolanaM.require (cnt >= k) Err.notEnoughAccountKeys
      body a0 pid ixS.ptr ixS.len) b.sPre = .ok () t := by
  have hParse : Input.parseIxOnly ACC_MEM_LO b.sPre =
      .ok (UInt64.ofNat b.specs.length, b.slotPtr 0, b.ixSlice, b.ixSlice.ptr + b.ixSlice.len)
        b.sPre := by
    simpa only [TxSlotBundle.ixSlice, TxSlotBundle.slotPtr] using
      (DispatchAuto.AccountCursorChain.of_valid b.validInput).parse
  exact (bind_ok_iff ..).mpr ⟨_, _, hParse, hRun⟩

/-- Helper frame for `handleInitCurve` write phase (`zeroWords` + 10 field writes) composed with
    `AccountFrameAuto.svm_step_compose => h`. -/
private theorem initCurve_write_frame {curve mint : Ptr} {bump dec : UInt8}
    {vSol vTok maxSup feeBps : UInt64} {s t : SvmState}
    (hValid : SpanValid curve cSize) (hMint : SpanValid mint 32)
    (hdM : spansDisjoint curve cSize mint 32)
    (h : (do
      zeroWords curve 0 (cSize >>> 3)
      rawStoreU8 (curve + cInit) 1
      rawStoreU8 (curve + cBump) bump
      rawStoreU8 (curve + cDec) dec
      pubkeyCopy (curve + cMint) mint
      rawStoreU64 (curve + cVSol) vSol
      rawStoreU64 (curve + cVTok) vTok
      rawStoreU64 (curve + cRSol) 0
      rawStoreU64 (curve + cSupply) 0
      rawStoreU64 (curve + cMaxSup) maxSup
      rawStoreU64 (curve + cFeeBps) feeBps
      rawStoreU64 (curve + cFees) 0) s = .ok () t) :
    StepFrame (WallOf [(curve, cSize)]) 0 s t ∧
    t.readU8 (curve + cInit) = 1 ∧
    readPubkey t (curve + cMint) = readPubkey s mint ∧
    t.readU64 (curve + cVSol) = vSol ∧
    t.readU64 (curve + cVTok) = vTok ∧
    t.readU64 (curve + cRSol) = 0 ∧
    t.readU64 (curve + cSupply) = 0 ∧
    t.readU64 (curve + cFees) = 0 := by
  svm_symexec h 1 with hZero hZeroS
  rw [u64_add_0] at hZero
  have hZ : StepFrame (WallOf [(curve, cSize)]) 0 s s₁ :=
    (StepFrame.of_symexec hZero hZeroS).weaken (by svm_wall_sub)
  have hM1 : readPubkey s₁ mint = readPubkey s mint := by svm_frame_close
  have hCSz : cSize.toNat = 96 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hFit := hValid.2
  have hMOff : spansDisjoint (curve + cMint) 32 mint 32 := by
    have h1 : (curve + cMint).toNat = curve.toNat + 8 :=
      u64_add_toNat_noWrap (by change curve.toNat + 8 < _; omega)
    unfold spansDisjoint at hdM ⊢; omega
  svm_symexec h with hFields hFieldsS
  have hF : StepFrame (WallOf [(curve, cSize)]) 0 s₁ t :=
    (StepFrame.of_symexec hFields hFieldsS).weaken (by svm_wall_sub)
  svm_step_compose [hZ, hF] => hComp
  refine ⟨hComp.weaken (by svm_wall_sub), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · svm_frame_close
  · have : readPubkey t (curve + cMint) = readPubkey s₁ mint := by svm_frame_close
    exact this.trans hM1
  · svm_frame_close
  · svm_frame_close
  · svm_frame_close
  · svm_frame_close
  · svm_frame_close

/-- End-to-end `InitCurve` verification over `executeChainTxn` and `BondingCurve.entrypoint`:
    showcases `svm_peel_prefix`, `AccountFrameAuto` (`StepFrame` + `svm_step_compose => h`),
    and `TxCommitAuto` (`ChainWireEnv` + `svm_commit_wire`). -/
theorem entrypoint_initCurve_commit_wire
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 0)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c')
    (changed : c' ≠ c) :
    let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
    ∃ hLen : 2 ≤ metas.length,
      let curveSlot : Fin metas.length := ⟨0, by omega⟩
      let mintSlot : Fin metas.length := ⟨1, by omega⟩
      let curveAcct := c'.acctOrEmpty (b.key curveSlot)
      c'.accts (b.key curveSlot) = some curveAcct ∧
      byteArrayRead curveAcct.data 0 = 1 ∧
      byteArrayReadPubkey curveAcct.data 8 = b.key mintSlot ∧
      0 < (byteArrayReadU64 curveAcct.data 40).toNat ∧
      0 < (byteArrayReadU64 curveAcct.data 48).toNat ∧
      byteArrayReadU64 curveAcct.data 56 = 0 ∧
      byteArrayReadU64 curveAcct.data 64 = 0 ∧
      byteArrayReadU64 curveAcct.data 88 = 0 ∧
      curveAcct.lamports = (b.acct curveSlot).lamports ∧
      (∀ key, CleanKey b [0] key →
        (c.accts key = none → metaIsWritable metas key = false) →
        c'.accts key = c.accts key) := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  obtain ⟨post, run, _⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  let wire := ChainWireEnv.of_run b exec run
  svm_peel_prefix run with b
  have hOp : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = 0 := by
    have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 room
    simpa only [TxSlotBundle.sPre, TxSlotBundle.specs,
      show (0 : UInt64) = UInt64.ofNat 0 from rfl, opcode] using hByte
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  rw [hOp] at hBranch
  simp only [beq_self_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b hBranch
  unfold handleInitCurve at hBranch
  svm_peel_prefix hBranch with b
  have h2 : 2 ≤ metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  let curveSlot : Fin metas.length := ⟨0, by omega⟩
  let mintSlot : Fin metas.length := ⟨1, by omega⟩
  have ndC : b.nonDup curveSlot = true := rfl
  have ndM : b.nonDup mintSlot = true := rfl
  have wrC : metaIsWritable metas (b.key curveSlot) = true :=
    (b.slot_info ndC).2.2.2.2.2.2.2.2.1.mp h_wr_0
  have szC : (b.acct curveSlot).data.size = cSize.toNat := by
    have hNW0 := (b.slot_info ndC).2.1
    have hDL := (b.slot_info ndC).2.2.2.2.2.2.1
    change b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 0 + ABI.accDataLenOffset) = _ at hDL
    rw [h_len_0] at hDL
    have hNat := congrArg UInt64.toNat hDL
    have h96 : cSize.toNat = 96 := rfl
    have hLt : (b.acct curveSlot).data.size < 2 ^ 64 := by
      dsimp only [curveSlot] at hNW0 ⊢; omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hNat
    omega
  have fitC : cSize.toNat ≤ (wire.slots.acct curveSlot).data.size := Nat.le_of_eq szC.symm
  have hvC : SpanValid (b.dataPtr 0) cSize := by
    have hSV := (b.slot_spanValid ndC).1
    dsimp only [curveSlot] at szC hSV
    rw [szC] at hSV
    exact hSV
  have hvM : SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    have hSV := (b.slot_spanValid ndM).1
    have hNW := b.slot_info ndM
    dsimp only [mintSlot] at hNW hSV
    have hKP : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : (32 : UInt64).toNat = 32 := rfl
    exact ⟨by omega, by omega⟩
  have hdM : spansDisjoint (b.dataPtr 0) cSize (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    have hDisj := TxCommitFrame.slotDisjoint (b := b) (i := curveSlot) (j := mintSlot)
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 from by decide)) ndC ndM
    have hNW0 := b.slot_info ndC
    have hNW1 := b.slot_info ndM
    dsimp only [TxCommitFrame.SlotDisjoint, curveSlot, mintSlot] at hDisj hNW0 hNW1 szC
    have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    have hKP1 : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have : (32 : UInt64).toNat = 32 := rfl
    have : cSize.toNat = 96 := rfl
    unfold spansDisjoint
    rcases hDisj with h | h <;> omega
  svm_symexec hBranch 9
  have hVSolPos : (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 3)).toNat > 0 :=
    UInt64.lt_iff_toNat_lt.mp hreq_1.1.1.1
  have hVTokPos : (b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 11)).toNat > 0 :=
    UInt64.lt_iff_toNat_lt.mp hreq_1.1.1.2
  simp only [AccountView.writeDataU8, AccountView.writeDataU64, dataWord] at hBranch
  obtain ⟨hFrame, hInit, hMint, hVS, hVT, hRS, hSup, hFees⟩ :=
    initCurve_write_frame hvC hvM hdM hBranch
  have frame : StepFrame (b.inDirtyDataSlots [0]) 0 b.sPre wire.post := by
    refine hFrame.weaken fun x hx => hx.elim (fun hx => ?_) False.elim
    exact inDirtyDataSlots_of_field b (i := curveSlot) (by simp [curveSlot]) ndC (off := 0)
      (size := cSize) (by simpa only [UInt64.toNat_zero, Nat.zero_add] using fitC) x
      (by simpa only [u64_add_0] using hx)
  have hMKey : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = b.key mintSlot :=
    (b.slot_info ndM).2.2.2.1
  rw [hMKey] at hMint
  change wire.post.readU8 (b.dataPtr 0 + 0) = 1 at hInit
  change readPubkey wire.post (b.dataPtr 0 + 8) = b.key mintSlot at hMint
  have hVSPos : (wire.post.readU64 (b.dataPtr 0 + 40)).toNat > 0 := by
    change wire.post.readU64 (b.dataPtr 0 + 40) = _ at hVS
    rw [hVS]; exact hVSolPos
  have hVTPos : (wire.post.readU64 (b.dataPtr 0 + 48)).toNat > 0 := by
    change wire.post.readU64 (b.dataPtr 0 + 48) = _ at hVT
    rw [hVT]; exact hVTokPos
  change wire.post.readU64 (b.dataPtr 0 + 56) = 0 at hRS
  change wire.post.readU64 (b.dataPtr 0 + 64) = 0 at hSup
  change wire.post.readU64 (b.dataPtr 0 + 88) = 0 at hFees
  have h96 : cSize.toNat = 96 := rfl
  have fit0 : 0 < (wire.slots.acct curveSlot).data.size := by omega
  have fit8 : 8 + 32 ≤ (wire.slots.acct curveSlot).data.size := by omega
  have fit40 : 40 + 8 ≤ (wire.slots.acct curveSlot).data.size := by omega
  have fit48 : 48 + 8 ≤ (wire.slots.acct curveSlot).data.size := by omega
  have fit56 : 56 + 8 ≤ (wire.slots.acct curveSlot).data.size := by omega
  have fit64 : 64 + 8 ≤ (wire.slots.acct curveSlot).data.size := by omega
  have fit88 : 88 + 8 ≤ (wire.slots.acct curveSlot).data.size := by omega
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c'.accts (b.key curveSlot) = some (c'.acctOrEmpty (b.key curveSlot))
    svm_commit_wire with wire
  · change byteArrayRead (c'.acctOrEmpty (b.key curveSlot)).data 0 = 1
    svm_commit_wire with wire
  · change byteArrayReadPubkey (c'.acctOrEmpty (b.key curveSlot)).data 8 = b.key mintSlot
    svm_commit_wire with wire
  · have hEq : byteArrayReadU64 (c'.acctOrEmpty (b.key curveSlot)).data 40 =
        wire.post.readU64 (b.dataPtr 0 + 40) := by
      svm_commit_wire with wire
    rw [hEq]; exact hVSPos
  · have hEq : byteArrayReadU64 (c'.acctOrEmpty (b.key curveSlot)).data 48 =
        wire.post.readU64 (b.dataPtr 0 + 48) := by
      svm_commit_wire with wire
    rw [hEq]; exact hVTPos
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key curveSlot)).data 56 = 0
    svm_commit_wire with wire
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key curveSlot)).data 64 = 0
    svm_commit_wire with wire
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key curveSlot)).data 88 = 0
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (b.key curveSlot)).lamports = (b.acct curveSlot).lamports
    svm_commit_wire with wire
  · intro key clean notNew
    svm_commit_wire with wire

private theorem tokenBurn_stackSp {tp a m auth amt : AccountView} {s t : SvmState}
    (hRoom : 272 ≤ s.stackSp.toNat) (h : tokenBurn tp a m auth amt s = .ok () t) :
    t.stackSp.toNat ≤ s.stackSp.toNat := by
  have hAlign : ((272 + 7) &&& (0xFFFFFFFFFFFFFFF8 : UInt64)).toNat ≤ s.stackSp.toNat := by
    have h272 : ((272 + 7) &&& (0xFFFFFFFFFFFFFFF8 : UInt64)).toNat = 272 := rfl
    rw [h272]; exact hRoom
  unfold tokenBurn writeMeta writeAccountInfo writeInstruction at h
  svm_symexec h
  exact hframe.spLe

/-- Multi-account `Sell` verification (`op = 2`) over `BondingCurve.entrypoint`:
    showcases `AccountFrameAuto` (`DisjointSpans` + `WallOf` + `StepFrame` +
    `svm_step_compose => h` + `unchanged_at`) proving exact zero-CPI lamport conservation
    between curve PDA and seller, curve-reserve boundedness (`curve_sell_bounded_by_reserve`),
    and preservation of `mint` across the post-burn refund/state phase. -/
theorem entrypoint_sell_postBurn_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 2)
    (run : entrypoint ACC_MEM_LO
      (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () t) :
    let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
    5 ≤ metas.length ∧
      let curveLamPtr := b.slotPtr 1 + ABI.accLamportsOffset
      let sellerLamPtr := b.slotPtr 0 + ABI.accLamportsOffset
      let vSol0 := b.sPre.readU64 (b.dataPtr 1 + cVSol)
      let vTok0 := b.sPre.readU64 (b.dataPtr 1 + cVTok)
      let tokensIn := b.sPre.readU64 (b.ixSlice.ptr + 1)
      ∃ (sPreBurn sBurn : SvmState) (grossSol fee netSol : UInt64),
        tokenBurn (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 2) (b.slotPtr 0) tokensIn sPreBurn =
          .ok () sBurn ∧
        grossSol.toNat = (tokensIn.toNat * vSol0.toNat) / (vTok0.toNat + tokensIn.toNat) ∧
        netSol = grossSol - fee ∧
        (vSol0.toNat > 0 → vTok0.toNat > 0 → grossSol.toNat < vSol0.toNat) ∧
        t.readU64 curveLamPtr = sBurn.readU64 curveLamPtr - netSol ∧
        t.readU64 sellerLamPtr = sBurn.readU64 sellerLamPtr + netSol ∧
        (t.readU64 curveLamPtr).toNat + (t.readU64 sellerLamPtr).toNat =
          (sBurn.readU64 curveLamPtr).toNat + (sBurn.readU64 sellerLamPtr).toNat ∧
        t.readU64 (b.dataPtr 1 + cVSol) = vSol0 - grossSol ∧
        t.readU64 (b.dataPtr 1 + cVTok) = vTok0 + tokensIn ∧
        t.readU64 (b.dataPtr 1 + cSupply) = b.sPre.readU64 (b.dataPtr 1 + cSupply) - tokensIn ∧
        t.readU64 (b.dataPtr 1 + cFees) = b.sPre.readU64 (b.dataPtr 1 + cFees) + fee ∧
        StepFrame (WallOf [(curveLamPtr, 8), (sellerLamPtr, 8), (b.dataPtr 1, cSize)]) 0 sBurn t ∧
        AccMemUnchanged sBurn t (b.slotPtr 2) 88 := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  svm_peel_prefix run with b
  have hOp : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = 2 := by
    have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 room
    simpa only [TxSlotBundle.sPre, TxSlotBundle.specs,
      show (0 : UInt64) = UInt64.ofNat 0 from rfl, opcode] using hByte
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  rw [hOp] at hBranch
  simp only [show ((2 : UInt8) == 0) = false from rfl,
    show ((2 : UInt8) == 1) = false from rfl,
    show ((2 : UInt8) == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b hBranch
  unfold handleSell at hBranch
  svm_peel_prefix hBranch with b
  have h5 : 5 ≤ metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  let sellerSlot : Fin metas.length := ⟨0, by omega⟩
  let curveSlot : Fin metas.length := ⟨1, by omega⟩
  let mintSlot : Fin metas.length := ⟨2, by omega⟩
  have nd0 : b.nonDup sellerSlot = true := rfl
  have nd1 : b.nonDup curveSlot = true := rfl
  have nd2 : b.nonDup mintSlot = true := rfl
  have hStack0 : MathSpecs.StackRoom b.sPre 320 := by
    have hEq : b.sPre.stackSp = STACK_MEM_HI := rfl
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    exact ⟨by rw [hEq, hHi]; omega, StepFrame.sPre_stackHi⟩
  have hRoom8 : 8 ≤ b.sPre.stackSp.toNat := by have := hStack0.1; omega
  svm_symexec hBranch 18
  obtain ⟨grossSol, s₁, _, _, hGross, hSym1, hStk1, hBranch⟩ :=
    SymExec.step_mulDiv64 hRoom8 hBranch
  have hS1Room : MathSpecs.StackRoom s₁ 304 :=
    (StepFrame.of_symexec hSym1 hStk1).room_of_le hStack0 (by omega)
  have hRoom8' : 8 ≤ s₁.stackSp.toNat := by have := hS1Room.1; omega
  obtain ⟨fee, sPreBurn, _, _, _, hSym2, hStk2, hBranch⟩ :=
    SymExec.step_mulDiv64 hRoom8' hBranch
  have hPreBurnRoom : MathSpecs.StackRoom sPreBurn 296 :=
    (StepFrame.of_symexec hSym2 hStk2).room_of_le hS1Room (by omega)
  svm_symexec hBranch 1
  obtain ⟨⟨⟩, sBurn, hBurn, hTail⟩ := (bind_ok_iff ..).mp hBranch
  have hAcc0 : accPtr ACC_MEM_LO b.specs 0 = b.slotPtr 0 := rfl
  have hAcc1 : accPtr ACC_MEM_LO b.specs 1 = b.slotPtr 1 := rfl
  have hAcc2 : accPtr ACC_MEM_LO b.specs 2 = b.slotPtr 2 := rfl
  have hAcc3 : accPtr ACC_MEM_LO b.specs 3 = b.slotPtr 3 := rfl
  have hAcc4 : accPtr ACC_MEM_LO b.specs 4 = b.slotPtr 4 := rfl
  have hDP1Def : AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1) = b.dataPtr 1 := rfl
  have hDP1 : AccountView.dataPtr (b.slotPtr 1) = b.dataPtr 1 := rfl
  have hIxPtr : afterAccsPtr ACC_MEM_LO b.specs + 8 = b.ixSlice.ptr := rfl
  have hIxSlicePtr :
      ({ ptr := afterAccsPtr ACC_MEM_LO b.specs + 8,
         len := UInt64.ofNat ix.size } : LeanSVM.ByteSlice).ptr = b.ixSlice.ptr := rfl
  rw [hAcc0, hAcc2, hAcc3, hAcc4, hIxSlicePtr] at hBurn
  simp only [AccountView.setLamports, AccountView.writeDataU64, dataWord,
    hAcc0, hAcc1, hDP1, hIxPtr] at hTail
  have hCurSz : (b.acct curveSlot).data.size = cSize.toNat := by
    have hNW1 := (b.slot_info nd1).2.1
    have hDL := (b.slot_info nd1).2.2.2.2.2.2.1
    change b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 1 + ABI.accDataLenOffset) = _ at hDL
    have hEqLen : b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 1 + ABI.accDataLenOffset) = cSize := by
      assumption
    dsimp only [curveSlot] at hNW1 hDL
    rw [hEqLen] at hDL
    have hNat := congrArg UInt64.toNat hDL
    have h96 : cSize.toNat = 96 := rfl
    have hLt : (b.acct ⟨1, by omega⟩).data.size < 2 ^ 64 := by omega
    change 96 = (b.acct ⟨1, by omega⟩).data.size % 2 ^ 64 at hNat
    rw [Nat.mod_eq_of_lt hLt] at hNat
    exact hNat.symm
  have hInf0 := b.slot_info nd0
  have hInf1 := b.slot_info nd1
  have hInf2 := b.slot_info nd2
  dsimp only [sellerSlot, curveSlot, mintSlot] at hInf0 hInf1 hInf2 hCurSz
  have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h96 : cSize.toNat = 96 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hDP1B := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hDP1Eq : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := hDP1B
  have hLam1B : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 :=
    u64_add_toNat_noWrap (by omega)
  have hLam0B : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 :=
    u64_add_toNat_noWrap (by omega)
  have hvLam1 : SpanValid (b.slotPtr 1 + ABI.accLamportsOffset) 8 := ⟨by omega, by omega⟩
  have hvLam0 : SpanValid (b.slotPtr 0 + ABI.accLamportsOffset) 8 := ⟨by omega, by omega⟩
  have hvCurData : SpanValid (b.dataPtr 1) cSize := ⟨by omega, by omega⟩
  svm_symexec hTail 6 with hLamF hLamS
  svm_symexec hTail with hDataF hDataS
  have hLam : StepFrame (WallOf [(b.slotPtr 1 + ABI.accLamportsOffset, 8),
      (b.slotPtr 0 + ABI.accLamportsOffset, 8)]) 0 sBurn sBurn₂ :=
    (StepFrame.of_symexec hLamF hLamS).weaken (by svm_wall_sub)
  have hData : StepFrame (WallOf [(b.dataPtr 1, cSize)]) 0 sBurn₂ t :=
    (StepFrame.of_symexec hDataF hDataS).weaken (by svm_wall_sub)
  svm_step_compose [hLam, hData] => hTailFrame
  have hD10 := TxCommitFrame.slotDisjoint (b := b)
    (Fin.ne_of_val_ne (show (1 : Nat) ≠ 0 from by decide)) nd1 nd0
  have hD12 := TxCommitFrame.slotDisjoint (b := b)
    (Fin.ne_of_val_ne (show (1 : Nat) ≠ 2 from by decide)) nd1 nd2
  have hD02 := TxCommitFrame.slotDisjoint (b := b)
    (Fin.ne_of_val_ne (show (0 : Nat) ≠ 2 from by decide)) nd0 nd2
  dsimp only [TxCommitFrame.SlotDisjoint, sellerSlot, curveSlot, mintSlot] at hD10 hD12 hD02
  let rs : List AccRegion :=
    [(b.slotPtr 1 + ABI.accLamportsOffset, 8),
     (b.slotPtr 0 + ABI.accLamportsOffset, 8),
     (b.dataPtr 1, cSize),
     (b.slotPtr 2, 88)]
  have hDisj : DisjointSpans rs := by
    refine DisjointSpans.cons_of _ _ (DisjointSpans.from_cons _ _ _
      (by unfold spansDisjoint; dsimp only; rcases hD10 with h | h <;> omega)
      (DisjointSpans.from_cons _ _ _ (by unfold spansDisjoint; dsimp only; omega)
        (DisjointSpans.from_cons _ _ _
          (by unfold spansDisjoint; dsimp only; rcases hD12 with h | h <;> omega)
          (DisjointSpans.from_nil _)))) ?_
    refine DisjointSpans.cons_of _ _ (DisjointSpans.from_cons _ _ _
      (by unfold spansDisjoint; dsimp only; rcases hD10 with h | h <;> omega)
      (DisjointSpans.from_cons _ _ _
        (by unfold spansDisjoint; dsimp only; rcases hD02 with h | h <;> omega)
        (DisjointSpans.from_nil _))) ?_
    refine DisjointSpans.cons_of _ _ (DisjointSpans.from_cons _ _ _
      (by unfold spansDisjoint; dsimp only; rcases hD12 with h | h <;> omega)
      (DisjointSpans.from_nil _))
      (DisjointSpans.cons_of _ _ (DisjointSpans.from_nil _) List.Pairwise.nil)
  have hvMint : AccRegion.Valid (b.slotPtr 2, 88) := by
    dsimp only [AccRegion.Valid, SpanValid]
    exact ⟨by omega, by omega⟩
  have hBurnSp : sBurn.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have hTB := tokenBurn_stackSp (by have := hPreBurnRoom.1; omega) hBurn
    exact Nat.le_trans hTB hPreBurnRoom.2
  have hMintUnch : AccMemUnchanged sBurn t (b.slotPtr 2) 88 :=
    hTailFrame.unchanged_at hDisj (i := 3) (by dsimp only [rs, List.length]; omega)
      (by dsimp only [rs, List.eraseIdx]; svm_wall_sub) hvMint hBurnSp
  have hS2Sp : sBurn₂.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hLam.spLe hBurnSp
  have hCurveLamEq : t.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) =
      sBurn.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) - (grossSol - fee) := by
    have ht : t.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) =
        sBurn₂.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) := by
      refine hData.readU64_preserved (by omega) (by omega) fun a ha => ?_
      unfold WallOf inSpan at ha ⊢
      rintro (hW | hF)
      · dsimp only at hW; omega
      · exact hF
    have hs2 : sBurn₂.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) =
        sBurn.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) - (grossSol - fee) := by
      have hDisj01 : spansDisjoint (b.slotPtr 0 + ABI.accLamportsOffset) 8
          (b.slotPtr 1 + ABI.accLamportsOffset) 8 := by
        unfold spansDisjoint; rcases hD10 with h | h <;> omega
      rw [hsBurn₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisj01,
        hsBurn₁, readU64_writeU64_same']
    exact ht.trans hs2
  have hSellerLamEq : t.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) =
      sBurn.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) + (grossSol - fee) := by
    have ht : t.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) =
        sBurn₂.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) := by
      refine hData.readU64_preserved (by omega) (by omega) fun a ha => ?_
      unfold WallOf inSpan at ha ⊢
      rintro (hW | hF)
      · dsimp only at hW; rcases hD10 with h | h <;> omega
      · exact hF
    have hs2 : sBurn₂.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) =
        sBurn.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) + (grossSol - fee) := by
      rw [hsBurn₂, readU64_writeU64_same']
    exact ht.trans hs2
  have hLamCons : (t.readU64 (b.slotPtr 1 + ABI.accLamportsOffset)).toNat +
      (t.readU64 (b.slotPtr 0 + ABI.accLamportsOffset)).toNat =
      (sBurn.readU64 (b.slotPtr 1 + ABI.accLamportsOffset)).toNat +
      (sBurn.readU64 (b.slotPtr 0 + ABI.accLamportsOffset)).toNat := by
    rw [hCurveLamEq, hSellerLamEq, UInt64.toNat_sub_of_le _ _ hsub,
      u64_add_toNat_noWrap hadd_1]
    have hLeNat := UInt64.le_iff_toNat_le.mp hsub
    omega
  have hGrossNat : grossSol.toNat =
      ((b.sPre.readU64 (b.ixSlice.ptr + 1)).toNat *
        (b.sPre.readU64 (b.dataPtr 1 + cVSol)).toNat) /
      ((b.sPre.readU64 (b.dataPtr 1 + cVTok)).toNat +
        (b.sPre.readU64 (b.ixSlice.ptr + 1)).toNat) := by
    simp only [dataWord, hDP1Def, hIxPtr] at hGross hadd
    rw [hGross, u64_add_toNat_noWrap hadd]
  have hBounded : (b.sPre.readU64 (b.dataPtr 1 + cVSol)).toNat > 0 →
      (b.sPre.readU64 (b.dataPtr 1 + cVTok)).toNat > 0 →
      grossSol.toNat < (b.sPre.readU64 (b.dataPtr 1 + cVSol)).toNat := by
    intro hSolPos hTokPos
    rw [hGrossNat]
    simpa only [calcSellSol, Nat.mul_zero, Nat.zero_div, Nat.sub_zero] using
      curve_sell_bounded_by_reserve (b.sPre.readU64 (b.dataPtr 1 + cVSol)).toNat
        (b.sPre.readU64 (b.dataPtr 1 + cVTok)).toNat
        (b.sPre.readU64 (b.ixSlice.ptr + 1)).toNat 0 hSolPos hTokPos
  have hOffVS : (b.dataPtr 1 + cVSol).toNat = (b.slotPtr 1).toNat + 128 := by
    have : cVSol.toNat = 40 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDP1Eq, this]
  have hOffVT : (b.dataPtr 1 + cVTok).toNat = (b.slotPtr 1).toNat + 136 := by
    have : cVTok.toNat = 48 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDP1Eq, this]
  have hOffRS : (b.dataPtr 1 + cRSol).toNat = (b.slotPtr 1).toNat + 144 := by
    have : cRSol.toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDP1Eq, this]
  have hOffSup : (b.dataPtr 1 + cSupply).toNat = (b.slotPtr 1).toNat + 152 := by
    have : cSupply.toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDP1Eq, this]
  have hOffFees : (b.dataPtr 1 + cFees).toNat = (b.slotPtr 1).toNat + 176 := by
    have : cFees.toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDP1Eq, this]
  have hVSolEq : t.readU64 (b.dataPtr 1 + cVSol) =
      b.sPre.readU64 (b.dataPtr 1 + cVSol) - grossSol := by
    rw [hsBurn₂₅, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      hsBurn₂₄, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      hsBurn₂₃, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      hsBurn₂₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      hsBurn₂₁, readU64_writeU64_same']
  have hVTokEq : t.readU64 (b.dataPtr 1 + cVTok) =
      b.sPre.readU64 (b.dataPtr 1 + cVTok) + b.sPre.readU64 (b.ixSlice.ptr + 1) := by
    rw [hsBurn₂₅, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      hsBurn₂₄, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      hsBurn₂₃, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      hsBurn₂₂, readU64_writeU64_same']
  have hSupEq : t.readU64 (b.dataPtr 1 + cSupply) =
      b.sPre.readU64 (b.dataPtr 1 + cSupply) - b.sPre.readU64 (b.ixSlice.ptr + 1) := by
    rw [hsBurn₂₅, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
      hsBurn₂₄, readU64_writeU64_same']
  have hFeesEq : t.readU64 (b.dataPtr 1 + cFees) =
      b.sPre.readU64 (b.dataPtr 1 + cFees) + fee := by
    rw [hsBurn₂₅, readU64_writeU64_same']
  exact ⟨h5, sPreBurn, sBurn, grossSol, fee, grossSol - fee, hBurn, hGrossNat, rfl,
    hBounded, hCurveLamEq, hSellerLamEq, hLamCons, hVSolEq, hVTokEq, hSupEq, hFeesEq,
    hTailFrame, hMintUnch⟩

end FormalVerification

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.BondingCurve.")

end Examples.BondingCurve

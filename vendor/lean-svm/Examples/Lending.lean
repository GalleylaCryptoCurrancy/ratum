/-
  Examples.Lending
  Collateralized Solana Lending Protocol written in Lean 4 with kernel-checked LTV
  solvency and debt-reduction proofs.

  Features:
  - Dynamic slot-based borrow interest accrual via `sol_get_clock_sysvar`
  - Supports SPL Token and SPL Token-2022 collateral & borrow assets via `transfer_checked` CPI
  - PDA-signed vault withdrawals (`["lend", market_key, bump]`)
  - Full lifecycle: InitMarket, Deposit, Borrow (LTV-checked), Repay, Liquidate (with bonus!)

  Market State Layout (120 bytes):
    [0]       initialized : u8
    [1]       bump        : u8
    [2]       colDecimals : u8
    [3]       debtDecimals: u8
    [4..6]    maxLtvBps   : u16 (e.g. 7500 = 75%)
    [6..8]    liqBonusBps : u16 (e.g. 500 = 5%)
    [8..16]   ratePerSlot : u64 (1e9 scaled per slot)
    [16..24]  colPrice    : u64 (1e6 scaled: debt units per collateral unit)
    [24..32]  lastSlot    : u64
    [32..40]  totalDep    : u64
    [40..48]  totalBorrow : u64
    [48..56]  cumIndex    : u64 (1e9 scaled, starts at 1_000_000_000)
    [56..88]  colVault    : Pubkey
    [88..120] debtVault   : Pubkey

  Obligation State Layout (56 bytes):
    [0..32]   owner       : Pubkey
    [32..40]  collateral  : u64
    [40..48]  debtShares  : u64 (principal scaled at debtIndex)
    [48..56]  debtIndex   : u64
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace Examples.Lending

private abbrev tagLend   : UInt32 := 0x646e656c -- "lend" LE
private abbrev indexBase : UInt64 := 1000000000 -- 1e9
private abbrev priceBase : UInt64 := 1000000    -- 1e6

-- Market offsets (exact 128 bytes = 16 words)
private abbrev mSize     : UInt64 := 128
private abbrev mInit     : UInt64 := 0
private abbrev mBump     : UInt64 := 1
private abbrev mColDec   : UInt64 := 2
private abbrev mDebtDec  : UInt64 := 3
private abbrev mLtvBps   : UInt64 := 4
private abbrev mLiqBonus : UInt64 := 6
private abbrev mRate     : UInt64 := 8
private abbrev mPrice    : UInt64 := 16
private abbrev mLastSlot : UInt64 := 24
private abbrev mTotDep   : UInt64 := 32
private abbrev mTotBor   : UInt64 := 40
private abbrev mCumIdx   : UInt64 := 48
private abbrev mColVault : UInt64 := 56
private abbrev mDebtVault: UInt64 := 88

-- Obligation offsets (exact 64 bytes = 8 words; distinct size & magic from Market!)
private abbrev oSize     : UInt64 := 64
private abbrev oOwner    : UInt64 := 0
private abbrev oCol      : UInt64 := 32
private abbrev oDebt     : UInt64 := 40
private abbrev oIdx      : UInt64 := 48
private abbrev oMagic    : UInt64 := 56
private abbrev MAGIC_OBL : UInt8  := 2

@[noinline] private def checkMarket (market : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market mInit) == 1) Err.uninitializedAccount

@[noinline] private def checkObligation (obl : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable obl) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr obl) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen obl) == oSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 obl oMagic) == MAGIC_OBL) Err.uninitializedAccount

/-- Read current slot via `sol_get_clock_sysvar` (40B stack buffer, 0 heap). -/
@[inline] private def readCurrentSlot : SolanaM UInt64 := do
  let clkBuf ← stackAlloc 40
  let rc ← getClock clkBuf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 clkBuf 0

/-- Accrue global market interest from `lastSlot` to `curSlot` and return updated `cumIndex`. -/
@[inline] private def accrueInterest (market : AccountView) : SolanaM UInt64 := do
  let curSlot  ← readCurrentSlot
  let lastSlot ← AccountView.readDataU64 market mLastSlot
  let cumIdx   ← AccountView.readDataU64 market mCumIdx
  if curSlot > lastSlot then
    let dt   := curSlot - lastSlot
    let rate ← AccountView.readDataU64 market mRate
    let deltaIdx ← mulDiv64 cumIdx (dt * rate) indexBase
    let newIdx ← checkedAdd64 cumIdx deltaIdx
    AccountView.writeDataU64 market mCumIdx newIdx
    AccountView.writeDataU64 market mLastSlot curSlot
    return newIdx
  else
    return cumIdx

/-- Refresh an obligation's accrued debt against `curIdx`. -/
@[inline] private def refreshDebt (obl : AccountView) (curIdx : UInt64) : SolanaM UInt64 := do
  let debt ← AccountView.readDataU64 obl oDebt
  let oidx ← AccountView.readDataU64 obl oIdx
  if debt == 0 || oidx == 0 || curIdx <= oidx then
    AccountView.writeDataU64 obl oIdx curIdx
    return debt
  else
    let accrued ← mulDiv64 debt curIdx oidx
    AccountView.writeDataU64 obl oDebt accrued
    AccountView.writeDataU64 obl oIdx curIdx
    return accrued

/-- Pure health check predicate for formal verification: is `debt` within `maxLtvBps` of `colValue`? -/
def isHealthyNat (colAmount colPrice maxLtvBps debt : Nat) : Prop :=
  let colVal := (colAmount * colPrice) / 1000000
  let maxBorrow := (colVal * maxLtvBps) / 10000
  debt ≤ maxBorrow

@[noinline] private def handleInitMarket (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let market    := a0
  let colVault  ← AccountView.nextCursor market
  let debtVault ← AccountView.nextCursor colVault
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 market mInit) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr colVault) (AccountView.keyPtr debtVault))) Err.invalidArgument
  SolanaM.require (ixLen >= 24) Err.invalidInstructionData
  let bump     ← loadU8  ixPtr 1
  let colDec   ← loadU8  ixPtr 2
  let debtDec  ← loadU8  ixPtr 3
  let ltvBps   ← loadU16 ixPtr 4
  let liqBonus ← loadU16 ixPtr 6
  let rate     ← loadU64 ixPtr 8
  let price    ← loadU64 ixPtr 16
  SolanaM.require (ltvBps > 0 && ltvBps <= 9500) Err.invalidArgument
  let curSlot  ← readCurrentSlot
  zeroWords (AccountView.dataPtr market) 0 (mSize >>> 3)
  AccountView.writeDataU8  market mInit 1
  AccountView.writeDataU8  market mBump bump
  AccountView.writeDataU8  market mColDec colDec
  AccountView.writeDataU8  market mDebtDec debtDec
  storeU16 (AccountView.dataPtr market) mLtvBps ltvBps
  storeU16 (AccountView.dataPtr market) mLiqBonus liqBonus
  AccountView.writeDataU64 market mRate rate
  AccountView.writeDataU64 market mPrice price
  AccountView.writeDataU64 market mLastSlot curSlot
  AccountView.writeDataU64 market mTotDep 0
  AccountView.writeDataU64 market mTotBor 0
  AccountView.writeDataU64 market mCumIdx indexBase
  pubkeyCopy (AccountView.dataPtr market + mColVault) (AccountView.keyPtr colVault)
  pubkeyCopy (AccountView.dataPtr market + mDebtVault) (AccountView.keyPtr debtVault)

@[noinline] private def handleDeposit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let user       := a0
  let market     ← AccountView.nextCursor user
  let obl        ← AccountView.nextCursor market
  let colMint    ← AccountView.nextCursor obl
  let colVault   ← AccountView.nextCursor colMint
  let userCol    ← AccountView.nextCursor colVault
  let colTokProg ← AccountView.nextCursor userCol

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkMarket market progId
  SolanaM.require (← AccountView.isWritable obl) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr obl) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen obl) == oSize) Err.invalidAccountData
  checkTokenOr2022Prog colTokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mColVault) (AccountView.keyPtr colVault)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userCol) (AccountView.keyPtr colVault))) Err.invalidArgument

  let amount ← loadU64 ixPtr 1
  SolanaM.require (amount > 0) Err.invalidArgument

  let curIdx ← accrueInterest market
  let magic  ← AccountView.readDataU8 obl oMagic
  if magic == 0 then
    -- Zero ALL 64 bytes before writing fields so dirty buffers can never inflate `oCol` or `oDebt`!
    zeroWords (AccountView.dataPtr obl) 0 (oSize >>> 3)
    AccountView.writeDataU8  obl oMagic MAGIC_OBL
    pubkeyCopy (AccountView.dataPtr obl + oOwner) (AccountView.keyPtr user)
    AccountView.writeDataU64 obl oIdx curIdx
  else
    SolanaM.require (magic == MAGIC_OBL) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr obl + oOwner) (AccountView.keyPtr user)) Err.illegalOwner

  let colDec ← AccountView.readDataU8 market mColDec
  tokenTransferChecked colTokProg userCol colMint colVault user amount colDec

  let oldCol ← AccountView.readDataU64 obl oCol
  let newCol ← checkedAdd64 oldCol amount
  AccountView.writeDataU64 obl oCol newCol
  let oldTot ← AccountView.readDataU64 market mTotDep
  let newTot ← checkedAdd64 oldTot amount
  AccountView.writeDataU64 market mTotDep newTot

@[noinline] private def handleBorrow (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let user        := a0
  let market      ← AccountView.nextCursor user
  let pdaAuth     ← AccountView.nextCursor market
  let obl         ← AccountView.nextCursor pdaAuth
  let debtMint    ← AccountView.nextCursor obl
  let debtVault   ← AccountView.nextCursor debtMint
  let userDebt    ← AccountView.nextCursor debtVault
  let debtTokProg ← AccountView.nextCursor userDebt

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkMarket market progId
  checkObligation obl progId
  checkTokenOr2022Prog debtTokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr obl + oOwner) (AccountView.keyPtr user)) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mDebtVault) (AccountView.keyPtr debtVault)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userDebt) (AccountView.keyPtr debtVault))) Err.invalidArgument

  let amount ← loadU64 ixPtr 1
  SolanaM.require (amount > 0) Err.invalidArgument

  let curIdx  ← accrueInterest market
  let curDebt ← refreshDebt obl curIdx
  let newDebt ← checkedAdd64 curDebt amount

  let col    ← AccountView.readDataU64 obl oCol
  let price  ← AccountView.readDataU64 market mPrice
  let ltvBps ← loadU16 (AccountView.dataPtr market) mLtvBps
  let colVal ← mulDiv64 col price priceBase
  let maxBor ← mulDiv64 colVal ltvBps.toUInt64 10000
  SolanaM.require (newDebt <= maxBor) Err.insufficientFunds

  let bump    ← AccountView.readDataU8 market mBump
  let debtDec ← AccountView.readDataU8 market mDebtDec
  tokenTransferCheckedSigned debtTokProg debtVault debtMint userDebt pdaAuth amount debtDec tagLend (AccountView.keyPtr market) bump

  AccountView.writeDataU64 obl oDebt newDebt
  let totBor ← AccountView.readDataU64 market mTotBor
  let newTot ← checkedAdd64 totBor amount
  AccountView.writeDataU64 market mTotBor newTot

@[noinline] private def handleRepay (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let user        := a0
  let market      ← AccountView.nextCursor user
  let obl         ← AccountView.nextCursor market
  let debtMint    ← AccountView.nextCursor obl
  let debtVault   ← AccountView.nextCursor debtMint
  let userDebt    ← AccountView.nextCursor debtVault
  let debtTokProg ← AccountView.nextCursor userDebt

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkMarket market progId
  checkObligation obl progId
  checkTokenOr2022Prog debtTokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mDebtVault) (AccountView.keyPtr debtVault)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userDebt) (AccountView.keyPtr debtVault))) Err.invalidArgument

  let reqAmt ← loadU64 ixPtr 1
  SolanaM.require (reqAmt > 0) Err.invalidArgument

  let curIdx  ← accrueInterest market
  let curDebt ← refreshDebt obl curIdx
  let payAmt  := if reqAmt <= curDebt then reqAmt else curDebt
  SolanaM.require (payAmt > 0) Err.invalidArgument

  let debtDec ← AccountView.readDataU8 market mDebtDec
  tokenTransferChecked debtTokProg userDebt debtMint debtVault user payAmt debtDec

  AccountView.writeDataU64 obl oDebt (curDebt - payAmt)
  let totBor ← AccountView.readDataU64 market mTotBor
  let newTot := if totBor >= payAmt then totBor - payAmt else 0
  AccountView.writeDataU64 market mTotBor newTot

@[noinline] private def handleLiquidate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let liq         := a0
  let market      ← AccountView.nextCursor liq
  let pdaAuth     ← AccountView.nextCursor market
  let obl         ← AccountView.nextCursor pdaAuth
  let debtMint    ← AccountView.nextCursor obl
  let colMint     ← AccountView.nextCursor debtMint
  let debtVault   ← AccountView.nextCursor colMint
  let colVault    ← AccountView.nextCursor debtVault
  let liqDebt     ← AccountView.nextCursor colVault
  let liqCol      ← AccountView.nextCursor liqDebt
  let debtTokProg ← AccountView.nextCursor liqCol
  let colTokProg  ← AccountView.nextCursor debtTokProg

  SolanaM.require (← AccountView.isSigner liq) Err.missingRequiredSignature
  checkMarket market progId
  checkObligation obl progId
  checkTokenOr2022Prog debtTokProg
  checkTokenOr2022Prog colTokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mDebtVault) (AccountView.keyPtr debtVault)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mColVault) (AccountView.keyPtr colVault)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr liqDebt) (AccountView.keyPtr debtVault))) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr liqCol)  (AccountView.keyPtr colVault)))  Err.invalidArgument

  let repayAmt ← loadU64 ixPtr 1
  SolanaM.require (repayAmt > 0) Err.invalidArgument

  let curIdx  ← accrueInterest market
  let curDebt ← refreshDebt obl curIdx
  let col     ← AccountView.readDataU64 obl oCol
  let price   ← AccountView.readDataU64 market mPrice
  let ltvBps  ← loadU16 (AccountView.dataPtr market) mLtvBps
  let bonusBps← loadU16 (AccountView.dataPtr market) mLiqBonus

  let colVal ← mulDiv64 col price priceBase
  let maxBor ← mulDiv64 colVal ltvBps.toUInt64 10000
  SolanaM.require (curDebt > maxBor) Err.invalidArgument
  SolanaM.require (repayAmt <= curDebt) Err.invalidArgument

  let debtWithBonus ← mulDiv64 repayAmt (10000 + bonusBps.toUInt64) 10000
  let seizeRaw ← mulDiv64 debtWithBonus priceBase price
  let seizeCol := if seizeRaw <= col then seizeRaw else col

  let bump    ← AccountView.readDataU8 market mBump
  let debtDec ← AccountView.readDataU8 market mDebtDec
  let colDec  ← AccountView.readDataU8 market mColDec

  tokenTransferChecked debtTokProg liqDebt debtMint debtVault liq repayAmt debtDec
  tokenTransferCheckedSigned colTokProg colVault colMint liqCol pdaAuth seizeCol colDec tagLend (AccountView.keyPtr market) bump

  AccountView.writeDataU64 obl oDebt (curDebt - repayAmt)
  AccountView.writeDataU64 obl oCol (col - seizeCol)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleInitMarket a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleDeposit a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    handleBorrow a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleRepay a0 progId ix.ptr ix.len
  else if op == 4 then
    SolanaM.require (n >= 12) Err.notEnoughAccountKeys
    handleLiquidate a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification Theorems (Kernel-Checked, 0 `sorry`) -/

/-- Clamping the requested repayment to the current debt gives a non-increasing debt balance. -/
theorem lending_repay_monotone (curDebt reqAmt : Nat) :
    let payAmt := if reqAmt ≤ curDebt then reqAmt else curDebt
    curDebt - payAmt ≤ curDebt ∧ (reqAmt ≥ curDebt → curDebt - payAmt = 0) := by
  dsimp only
  split <;> omega

/-- A position satisfying `isHealthyNat` has debt at or below the rounded borrowing limit. -/
theorem lending_healthy_cannot_be_liquidated (colAmount colPrice maxLtvBps debt : Nat)
    (h : isHealthyNat colAmount colPrice maxLtvBps debt) :
    ¬ (debt > ((colAmount * colPrice) / 1000000 * maxLtvBps) / 10000) := by
  unfold isHealthyNat at h
  omega

section HandlerProofs

open LeanSVM.Verify

private theorem stepSerializedCursor {s t : SvmState} {input ixLen : UInt64} {accounts : List SerializedAccSpec}
    (valid : ValidSerializedInput s input accounts ixLen) {i : Nat} (hi : i < accounts.length)
    {next : AccountView → SolanaM Unit}
    (run : (AccountView.nextCursor (accPtr input accounts i) >>= next) s = .ok () t) :
    next (accPtr input accounts (i + 1)) s = .ok () t := by
  obtain ⟨acc, cursor, tail⟩ := SymExec.step_nextCursor run
  rw [valid.nextCursor_at hi] at cursor
  cases cursor
  exact tail

private theorem dataWord (account : AccountView) (offset : UInt64) :
    account + (ABI.accDataOffset + offset) = AccountView.dataPtr account + offset :=
  (UInt64.add_assoc ..).symm

private theorem stack_spent {s t : SvmState} {bytes : UInt64} (room : bytes.toNat ≤ s.stackSp.toNat)
    (step : t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - bytes) :
    s.stackSp.toNat ≤ t.stackSp.toNat + bytes.toNat := by
  rcases step with h | h
  · rw [h]; omega
  · rw [h, u64_sub_toNat_noWrap room]; omega

private theorem accrueInterest_stack {market : AccountView} {s t : SvmState} {idx : UInt64}
    (room : 48 ≤ s.stackSp.toNat) (run : accrueInterest market s = .ok idx t) :
    s.stackSp.toNat ≤ t.stackSp.toNat + 48 := by
  unfold accrueInterest at run
  obtain ⟨slot, clock, tick, run⟩ := (bind_ok_iff ..).mp run
  have clockRun : getClockSlot s = .ok slot clock := by
    simpa only [readCurrentSlot, getClockSlot, loadU64, UInt64.add_zero] using tick
  have sub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by change 40 ≤ _; omega)
  have nonzero : s.stackSp - 40 ≠ 0 := by
    intro eq
    rw [eq] at sub
    change 0 = s.stackSp.toNat - 40 at sub
    omega
  have clockSp := (getClockSlot_ok_spec slot s clock (by omega) nonzero clockRun).2.1
  have clockNat : clock.stackSp.toNat = s.stackSp.toNat - 40 := by
    exact (congrArg UInt64.toNat clockSp).trans sub
  iterate 2 replace run := PeelFrameAuto.bind_readDataU64_ok run
  split at run
  · replace run := PeelFrameAuto.bind_readDataU64_ok run
    obtain ⟨_, mid, mul, run⟩ := (bind_ok_iff ..).mp run
    have room8 : (8 : UInt64).toNat ≤ clock.stackSp.toNat := by change 8 ≤ _; omega
    have spent := stack_spent room8 (mulDiv64_ok_spec _ _ _ _ _ _ room8 mul).2.2.1
    replace run := (SymExec.step_checkedAdd64 run).2
    simp only [AccountView.writeDataU64, bind_ok_iff, rawStoreU64_ok_iff, pure_ok_iff] at run
    obtain ⟨⟨⟩, _, rfl, ⟨⟩, _, rfl, _, rfl⟩ := run
    change s.stackSp.toNat ≤ mid.stackSp.toNat + 48
    change clock.stackSp.toNat ≤ mid.stackSp.toNat + 8 at spent
    omega
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    omega

private theorem refreshDebt_spec {obl : AccountView} {idx debt : UInt64} {s t : SvmState}
    (run : refreshDebt obl idx s = .ok debt t) :
    (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
      ((AccountView.dataPtr obl).toNat + 56 ≤ 2 ^ 64 → t.readU64 (AccountView.dataPtr obl + oDebt) = debt) := by
  unfold refreshDebt at run
  iterate 2 replace run := PeelFrameAuto.bind_readDataU64_ok run
  split at run
  · simp only [AccountView.writeDataU64, bind_ok_iff, rawStoreU64_ok_iff, pure_ok_iff, dataWord] at run
    obtain ⟨⟨⟩, _, rfl, rfl, rfl⟩ := run
    refine ⟨Or.inl rfl, fun fit => ?_⟩
    rw [readU64_writeU64_field_disj _ _ _ _ _ (by decide) (by change _ + 40 + 8 ≤ _; omega) fit]
  · obtain ⟨q, mid, div, run⟩ := (bind_ok_iff ..).mp run
    simp only [AccountView.writeDataU64, bind_ok_iff, rawStoreU64_ok_iff, pure_ok_iff, dataWord] at run
    obtain ⟨⟨⟩, _, rfl, ⟨⟩, _, rfl, rfl, rfl⟩ := run
    constructor
    · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ div with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro fit
      rw [readU64_writeU64_field_disj _ _ _ _ _ (by decide) (by change _ + 40 + 8 ≤ _; omega) fit,
        readU64_writeU64_same']

private theorem serializedDataLen {s : SvmState} {input ixLen : UInt64} {accounts : List SerializedAccSpec}
    (valid : ValidSerializedInput s input accounts ixLen) {i : Nat} (hi : i < accounts.length)
    (nonDup : (accounts[i]'hi).isDup = false) :
    s.readU64 (accPtr input accounts i + ABI.accDataLenOffset) = (accounts[i]'hi).dataLen := by
  have slot := valid.slotsValid i hi
  simp only [ValidAccSlot, nonDup, Bool.false_eq_true, ↓reduceIte] at slot
  exact slot.2.2.2.2.2.2.2.1

/-- Successful repayment strictly reduces the refreshed debt, and clears it for a full repayment. -/
theorem handleRepay_debt_decreases {s t : SvmState} {input progId ixPtr ixLen : UInt64}
    {accounts : List SerializedAccSpec} (valid : ValidSerializedInput s input accounts ixLen)
    (count : 7 ≤ accounts.length)
    (marketSlot : (accounts[1]'(by omega)).isDup = false) (oblSlot : (accounts[2]'(by omega)).isDup = false)
    (run : handleRepay (accPtr input accounts 0) progId ixPtr ixLen s = .ok () t) :
    let market := accPtr input accounts 1
    let obl := accPtr input accounts 2
    let debtWord := AccountView.dataPtr obl + oDebt
    ∃ curIdx accrued curDebt refreshed,
      accrueInterest market s = .ok curIdx accrued ∧ refreshDebt obl curIdx accrued = .ok curDebt refreshed ∧
      refreshed.readU64 debtWord = curDebt ∧
      let reqAmt := s.readU64 (ixPtr + 1)
      let payAmt := if reqAmt ≤ curDebt then reqAmt else curDebt
      (t.readU64 debtWord).toNat = curDebt.toNat - payAmt.toNat ∧
      t.readU64 debtWord < refreshed.readU64 debtWord ∧ (curDebt ≤ reqAmt → t.readU64 debtWord = 0) := by
  dsimp only
  unfold handleRepay at run
  replace run := (SymExec.step_require run).2
  iterate 6 replace run := stepSerializedCursor valid (by omega) run
  simp only [checkMarket, checkObligation, bind_assoc] at run
  svm_symexec run
  have mLen := (serializedDataLen valid _ marketSlot).symm.trans
    (show s.readU64 (accPtr input accounts 1 + ABI.accDataLenOffset) = mSize by assumption)
  have oLen := (serializedDataLen valid _ oblSlot).symm.trans
    (show s.readU64 (accPtr input accounts 2 + ABI.accDataLenOffset) = oSize by assumption)
  obtain ⟨layout, mFit, oFit⟩ := valid.data_disjoint _ _ (by decide) marketSlot oblSlot
  rw [mLen, oLen] at layout
  rw [mLen] at mFit
  rw [oLen] at oFit
  let market := AccountView.dataPtr (accPtr input accounts 1)
  let obl := AccountView.dataPtr (accPtr input accounts 2)
  change market.toNat + (128 + 10240) < 2 ^ 64 at mFit
  change obl.toNat + (64 + 10240) < 2 ^ 64 at oFit
  have totalAddr : (market + mTotBor).toNat = market.toNat + 40 :=
    u64_add_toNat_noWrap (by change market.toNat + 40 < _; omega)
  have debtAddr : (obl + oDebt).toNat = obl.toNat + 40 :=
    u64_add_toNat_noWrap (by change obl.toNat + 40 < _; omega)
  have totalFit : (market + mTotBor).toNat + 8 ≤ 2 ^ 64 := by omega
  have debtFit : (obl + oDebt).toNat + 8 ≤ 2 ^ 64 := by omega
  change market.toNat + (128 + 10240) ≤ obl.toNat ∨ obl.toNat + (64 + 10240) ≤ market.toNat at layout
  have disjoint : spansDisjoint (market + mTotBor) 8 (obl + oDebt) 8 := by
    change (market + mTotBor).toNat + 8 ≤ (obl + oDebt).toNat ∨
      (obl + oDebt).toNat + 8 ≤ (market + mTotBor).toNat
    omega
  obtain ⟨curIdx, accrued, accrual, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨curDebt, refreshed, refresh, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨positive, run⟩ := SymExec.step_require run
  replace run := PeelFrameAuto.bind_readDataU8_ok run
  obtain ⟨⟨⟩, transferred, _, run⟩ := (bind_ok_iff ..).mp run
  simp only [AccountView.writeDataU64, AccountView.readDataU64] at run
  obtain ⟨written, word, _, _, run⟩ := SymExec.step_storeU64 run
  replace run := SymExec.step_loadU64 run
  have final := (rawStoreU64_ok_iff ..).mp run
  simp only [dataWord] at word final
  let reqAmt := s.readU64 (ixPtr + 1)
  let payAmt := if reqAmt ≤ curDebt then reqAmt else curDebt
  have post : t.readU64 (AccountView.dataPtr (accPtr input accounts 2) + oDebt) = curDebt - payAmt := by
    rw [final, readU64_writeU64_disjoint_span _ _ _ _ totalFit debtFit disjoint, word, readU64_writeU64_same']
  have payLe : payAmt ≤ curDebt := by
    dsimp only [payAmt]
    split <;> rename_i h
    · exact h
    · exact UInt64.le_refl _
  have payPos : 0 < payAmt.toNat := by
    exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true positive)
  have subNat := UInt64.toNat_sub_of_le _ _ payLe
  have refreshedDebt := (refreshDebt_spec refresh).2 (by change obl.toNat + 56 ≤ _; omega)
  refine ⟨curIdx, accrued, curDebt, refreshed, accrual, refresh, refreshedDebt, ?_, ?_, ?_⟩
  · rw [post, subNat]
  · rw [post, refreshedDebt, UInt64.lt_iff_toNat_lt, subNat]
    have := UInt64.le_iff_toNat_le.mp payLe
    omega
  · intro covers
    rw [post]
    apply UInt64.toNat_inj.mp
    rw [subNat]
    have hCovers := UInt64.le_iff_toNat_le.mp covers
    by_cases h : reqAmt ≤ curDebt
    · rw [show payAmt = reqAmt from ite_eq_left h]
      exact Nat.sub_eq_zero_of_le hCovers
    · rw [show payAmt = curDebt from ite_eq_right h, Nat.sub_self]
      rfl

/-- Successful liquidation requires debt above the computed LTV limit. With room for the clock and
four arithmetic scratch slots, the limit is exactly the floor used by `isHealthyNat`. -/
theorem handleLiquidate_requires_unhealthy {s t : SvmState} {input progId ixPtr ixLen : UInt64}
    {accounts : List SerializedAccSpec} (valid : ValidSerializedInput s input accounts ixLen)
    (count : 12 ≤ accounts.length)
    (run : handleLiquidate (accPtr input accounts 0) progId ixPtr ixLen s = .ok () t) :
    let market := accPtr input accounts 1
    let obl := accPtr input accounts 3
    ∃ curIdx accrued curDebt refreshed colVal valued maxBor checked,
      accrueInterest market s = .ok curIdx accrued ∧ refreshDebt obl curIdx accrued = .ok curDebt refreshed ∧
      let col := refreshed.readU64 (AccountView.dataPtr obl + oCol)
      let price := refreshed.readU64 (AccountView.dataPtr market + mPrice)
      let ltv := refreshed.readU16 (AccountView.dataPtr market + mLtvBps)
      mulDiv64 col price priceBase refreshed = .ok colVal valued ∧
      mulDiv64 colVal ltv.toUInt64 10000 valued = .ok maxBor checked ∧ curDebt > maxBor ∧
      (72 ≤ s.stackSp.toNat →
        maxBor.toNat = ((col.toNat * price.toNat) / 1000000 * ltv.toNat) / 10000 ∧
        ¬ isHealthyNat col.toNat price.toNat ltv.toNat curDebt.toNat) := by
  dsimp only
  unfold handleLiquidate at run
  replace run := (SymExec.step_require run).2
  iterate 11 replace run := stepSerializedCursor valid (by omega) run
  simp only [checkMarket, checkObligation, bind_assoc] at run
  svm_symexec run
  obtain ⟨curIdx, accrued, accrual, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨curDebt, refreshed, refresh, run⟩ := (bind_ok_iff ..).mp run
  iterate 2 replace run := PeelFrameAuto.bind_readDataU64_ok run
  iterate 2 replace run := SymExec.step_loadU16 run
  obtain ⟨colVal, valued, computeValue, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨maxBor, checked, computeMax, run⟩ := (bind_ok_iff ..).mp run
  simp only [dataWord] at computeValue
  have unhealthy := of_decide_eq_true (SymExec.step_require run).1
  refine ⟨curIdx, accrued, curDebt, refreshed, colVal, valued, maxBor, checked, accrual, refresh,
    computeValue, computeMax, unhealthy, ?_⟩
  intro room
  have accruedRoom := accrueInterest_stack (by omega) accrual
  have refreshedRoom : 16 ≤ refreshed.stackSp.toNat := by
    have spent := stack_spent (by change 8 ≤ _; omega) (refreshDebt_spec refresh).1
    change accrued.stackSp.toNat ≤ refreshed.stackSp.toNat + 8 at spent
    omega
  have valueSpec := mulDiv64_ok_spec _ _ _ _ _ _ (by omega) computeValue
  have valuedRoom : 8 ≤ valued.stackSp.toNat := by
    have spent := stack_spent (by change 8 ≤ _; omega) valueSpec.2.2.1
    change refreshed.stackSp.toNat ≤ valued.stackSp.toNat + 8 at spent
    omega
  have maxSpec := (mulDiv64_ok_spec _ _ _ _ _ _ valuedRoom computeMax).2.1
  rw [valueSpec.2.1] at maxSpec
  refine ⟨by simpa [priceBase] using maxSpec, fun healthy => ?_⟩
  have debtAbove := UInt64.lt_iff_toNat_lt.mp unhealthy
  rw [maxSpec] at debtAbove
  exact lending_healthy_cannot_be_liquidated _ _ _ _ healthy (by simpa [priceBase] using debtAbove)

end HandlerProofs

open LeanSVM.Verify LoopAuto in
private theorem zeroObligation_lt (p : Ptr) : ∀ (i : UInt64) (_ : Unit), i < 8 →
    zeroWords p (i * 8) (UInt64.ofNat (8 - i.toNat)) =
      storeU64 p (i * 8) 0 >>= fun _ => zeroWords p ((i + 1) * 8) (UInt64.ofNat (8 - (i + 1).toNat)) := by
  intro i _ hi
  have hiNat := UInt64.lt_iff_toNat_lt.mp hi
  change i.toNat < 8 at hiNat
  have hCount : (UInt64.ofNat (8 - i.toNat)).toNat = 8 - i.toNat :=
    UInt64.toNat_ofNat_of_lt (by change 8 - i.toNat < 2 ^ 64; omega)
  have hNonzero : (UInt64.ofNat (8 - i.toNat) == 0) = false := by
    refine Bool.eq_false_iff.mpr fun h => ?_
    have := congrArg UInt64.toNat (beq_iff_eq.mp h)
    change (UInt64.ofNat (8 - i.toNat)).toNat = 0 at this
    omega
  have hNext : UInt64.ofNat (8 - i.toNat) - 1 = UInt64.ofNat (8 - (i + 1).toNat) := by
    have hNextCount : (UInt64.ofNat (8 - (i + 1).toNat)).toNat = 8 - (i + 1).toNat :=
      UInt64.toNat_ofNat_of_lt (by change 8 - (i + 1).toNat < 2 ^ 64; omega)
    have hOne : (1 : UInt64) ≤ UInt64.ofNat (8 - i.toNat) := UInt64.le_iff_toNat_le.mpr (by
      change 1 ≤ (UInt64.ofNat (8 - i.toNat)).toNat
      omega)
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ hOne, hCount, hNextCount, idx_succ_toNat hi]
    change 8 - i.toNat - 1 = 8 - (i.toNat + 1)
    omega
  conv => lhs; rw [zeroWords]
  simp only [hNonzero, Bool.false_eq_true, ↓reduceDIte, hNext, UInt64.add_mul, UInt64.one_mul]

private theorem zeroObligation_ge (p : Ptr) : ∀ (i : UInt64) (_ : Unit), ¬ i < 8 →
    zeroWords p (i * 8) (UInt64.ofNat (8 - i.toNat)) = pure () := by
  intro i _ hi
  have hCount : 8 - i.toNat = 0 := by
    have h := fun h => hi (UInt64.lt_iff_toNat_lt.mpr h)
    change ¬ i.toNat < 8 at h
    omega
  rw [hCount, show UInt64.ofNat 0 = 0 from rfl]
  unfold zeroWords
  rfl

open LeanSVM.Verify LoopAuto in
/-- Zeroing a fresh obligation clears all eight words, regardless of their initial contents. -/
theorem zeroObligation_words (p : Ptr) {s t : SvmState} (fit : p.toNat + 64 < 2 ^ 64)
    (run : zeroWords p 0 (oSize >>> 3) s = .ok () t) :
    ∀ j : UInt64, j < 8 → t.readU64 (p + j * 8) = 0 := by
  have h : zeroWords p ((0 : UInt64) * 8) (UInt64.ofNat (8 - (0 : UInt64).toNat)) s = .ok () t := run
  have hSpan : p.toNat + (8 : UInt64).toNat * (8 : UInt64).toNat ≤ 2 ^ 64 := Nat.le_of_lt fit
  svm_loop_inv (zeroObligation_lt p) (zeroObligation_ge p)
    (fun i _ st => ∀ j : UInt64, j < i → st.readU64 (p + j * 8) = 0)
    (fun _ st => ∀ j : UInt64, j < 8 → st.readU64 (p + j * 8) = 0)
  · intro i _ st _ st' hi hZero hStore j hj
    obtain rfl := (storeU64_ok_iff ..).mp hStore
    have hAddr : (p + i * 8).toNat = p.toNat + i.toNat * 8 := u64_stride_addr hSpan hi
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
    have hjNat : j.toNat < (i + 1).toNat := UInt64.lt_iff_toNat_lt.mp hj
    rw [idx_succ_toNat hi] at hjNat
    by_cases hji : j < i
    · have hjLt := UInt64.lt_trans hji hi
      have hOldAddr : (p + j * 8).toNat = p.toNat + j.toNat * 8 := u64_stride_addr hSpan hjLt
      have hjiNat : j.toNat < i.toNat := UInt64.lt_iff_toNat_lt.mp hji
      have hDisj : spansDisjoint (p + i * 8) 8 (p + j * 8) 8 :=
        Or.inr (show (p + j * 8).toNat + 8 ≤ (p + i * 8).toNat by omega)
      rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisj]
      exact hZero j hji
    · have hjEq : j = i := UInt64.toNat_inj.mp (by
        have h : ¬ j.toNat < i.toNat := fun h => hji (UInt64.lt_iff_toNat_lt.mpr h)
        omega)
      subst j
      exact readU64_writeU64_same' _ _ _

/-- Formal `SvmState.mem` theorem: Fresh obligation initialization from ANY dirty 64-byte buffer
    (e.g. nonzero residual `oCol` / `oDebt`) ALWAYS zeroes both `oCol` and `oDebt`, so crediting
    `amount` yields `oCol = amount` and `oDebt = 0`! -/
theorem lending_initObligation_zero_inits_dirty_mem
    (oData userKey : Ptr) (curIdx amount : UInt64) (s s' : SvmState)
    (hvalid : oData.toNat + 64 < 2 ^ 64)
    (h : (do
        zeroWords oData 0 (oSize >>> 3)
        storeU8  oData oMagic MAGIC_OBL
        pubkeyCopy (oData + oOwner) userKey
        storeU64 oData oIdx curIdx
        let oldCol ← loadU64 oData oCol
        let newCol ← checkedAdd64 oldCol amount
        storeU64 oData oCol newCol) s = .ok () s') :
    s'.readU64 (oData + oCol) = amount ∧ s'.readU64 (oData + oDebt) = 0 := by
  svm_symexec h
  have hZero := zeroObligation_words oData hvalid hzero
  have hCol1 : s₁.readU64 (oData + oCol) = 0 := hZero 4 (by decide)
  have hDebt1 : s₁.readU64 (oData + oDebt) = 0 := hZero 5 (by decide)
  have hCol4 : s₄.readU64 (oData + oCol) = s₁.readU64 (oData + oCol) := by svm_frame_close
  have hDebt' : s'.readU64 (oData + oDebt) = s₁.readU64 (oData + oDebt) := by svm_frame_close
  exact ⟨by rw [hs₅, SvmState.readU64_writeU64_same, hCol4, hCol1, UInt64.zero_add], by rw [hDebt', hDebt1]⟩

open LeanSVM.Verify in
/-- A successful `InitMarket` has three account slots and commits the checked writable market. -/
theorem entrypoint_initMarket_agave_step
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {s t : SvmState}
    {curve : IsOffCurvePda} {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    (env : AgaveTxEnv c metas signers ix progId s 40)
    (signed : ∀ key ∈ signers, allowed key ∧ ¬ curve key)
    (fits : 1 ≤ ix.size) (tag : byteArrayRead ix 0 = 0)
    (run : entrypoint ACC_MEM_LO s = .ok () t) :
    let c' := commitTx c metas signers t
    ProgramAgaveStep progId entrypoint curve pda allowed inbound guard c c' signers ∧ 3 ≤ metas.length ∧
    ∃ market : Fin metas.length, market.val = 0 ∧ c'.accts (env.key market) =
      some (readChainAcctFromSlot t (env.key market) (env.slotPtr 0) (env.acct market).executable) := by
  have step := env.target_step (pda := pda) (inbound := inbound) (guard := guard) signed run
  have hTag : s.readU8 (env.toTxEnv.ixSlice.ptr + 0) = 0 := by
    change s.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + 0) = 0
    rw [env.hSer, serializeTxWithCpi_default]
    have hByte := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId env.hBounds 0 (by omega)
    rwa [show UInt64.ofNat 0 = 0 from rfl, tag] at hByte
  svm_peel_accounts run with env
  have dispatch := SymExec.step_loadU8 run
  rw [hTag] at dispatch
  simp only [beq_self_eq_true, ↓reduceIte] at dispatch
  obtain ⟨count, initRun⟩ := SymExec.step_require dispatch
  have hCount : 3 ≤ metas.length := by
    have hMin := UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
    change 3 ≤ (UInt64.ofNat (txAccSpecs c metas signers).length).toNat at hMin
    rwa [h_count_toNat, txAccSpecs_length] at hMin
  unfold handleInitMarket at initRun
  svm_symexec initRun 2
  let market : Fin metas.length := ⟨0, by omega⟩
  have writable : env.isWritable market.val = true :=
    (SymExec.step_require (SymExec.step_isWritable initRun)).1
  exact ⟨step, hCount, market, rfl, env.commit_writable market t (env.writable_of_check writable)⟩

section ModernVerification

open LeanSVM.Verify LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.SplTransferAuto (SplTransferPostGen SplTransferPrivileges
  TransferGeometry SplTransferEffect spl_transfer_checked_postgen_spec)

private theorem step_loadU8_of_eq {p o : UInt64} {s : SvmState} :
    loadU8 p o s = .ok (s.readU8 (p + o)) s := rfl

private theorem wrapLendingPrefix {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId n)
    {k : UInt64} {body : AccountView → Ptr → Ptr → UInt64 → SolanaM Unit}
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

private theorem spanSub {p o w z : Ptr} (hv : SpanValid p z) (hw : 0 < w.toNat)
    (fit : o.toNat + w.toNat ≤ z.toNat) : SpanValid (p + o) w := by
  have hO : (p + o).toNat = p.toNat + o.toNat := u64_add_toNat_noWrap (by have := hv.1; have := hv.2; omega)
  exact ⟨by have := hv.1; omega, by have := hv.2; omega⟩

private theorem readCurrentSlot_frame {s t : SvmState} {slot : UInt64} {k : Nat} (hk : 41 ≤ k)
    (room : MathSpecs.StackRoom s k) (run : readCurrentSlot s = .ok slot t) :
    StepFrame (fun _ => False) 40 s t ∧ MathSpecs.StackRoom t (k - 40) ∧
      t.stackSp = s.stackSp - 40 ∧ slot = s.slot ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  unfold MathSpecs.StackRoom at room
  have hClk : getClockSlot s = .ok slot t := by
    simpa only [readCurrentSlot, getClockSlot, loadU64, UInt64.add_zero] using run
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSpLo : (40 : UInt64).toNat ≤ s.stackSp.toNat := by omega
  have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) hSpLo
  rw [h40] at hSub
  have hNe : s.stackSp - 40 ≠ 0 := by
    intro eq; rw [eq] at hSub; change 0 = s.stackSp.toNat - 40 at hSub; omega
  obtain ⟨rfl, hSlotEq, hSp, hMem⟩ := DoStep.do_getClockSlot_ok (by omega) hNe hClk
  have hFrame : StepFrame (fun _ => False) 40 s t := by
    refine ⟨fun x hx => hMem x (fun h => hx (Or.inl ?_)), ⟨?_, ?_⟩, hSlotEq⟩
    · unfold inSpan at h; rw [hSub] at h; omega
    · rw [hSp, hSub]; omega
    · rw [hSp, hSub]; exact Nat.sub_le _ _
  have hHandler : t.cpiHandler = s.cpiHandler :=
    SvmMetaPres.cpiHandler SvmMetaPres.getClockSlot hClk
  have hCaller : t.callerProgramId = s.callerProgramId :=
    SvmMetaPres.callerProgramId SvmMetaPres.getClockSlot hClk
  exact ⟨hFrame, hFrame.room_of_le room (by omega), hSp, rfl, hHandler, hCaller⟩

private theorem accrueInterest_frame {market : AccountView} {s t : SvmState} {idx : UInt64}
    {k : Nat} (hk : 49 ≤ k) (room : MathSpecs.StackRoom s k)
    (fitM : SpanValid (AccountView.dataPtr market) mSize)
    (run : accrueInterest market s = .ok idx t) :
    StepFrame (inSpan (AccountView.dataPtr market) mSize) 48 s t ∧
      MathSpecs.StackRoom t (k - 48) ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  unfold accrueInterest at run
  obtain ⟨curSlot, sClk, hClk, hRest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hfClk, hClkRoom, _, _, hClkHand, hClkCall⟩ :=
    readCurrentSlot_frame (by omega) room hClk
  iterate 2 replace hRest := PeelFrameAuto.bind_readDataU64_ok hRest
  split at hRest
  · replace hRest := PeelFrameAuto.bind_readDataU64_ok hRest
    have hClk8 : 8 ≤ sClk.stackSp.toNat := by have := hClkRoom.1; omega
    obtain ⟨deltaIdx, sMul, hMul, _, _, hSymM, hStkM, hRest⟩ :=
      SymExec.step_mulDiv64 hClk8 hRest
    replace hRest := (SymExec.step_checkedAdd64 hRest).2
    simp only [AccountView.writeDataU64, dataWord] at hRest
    have hmSize : mSize.toNat = 128 := rfl
    have hmCum : mCumIdx.toNat = 48 := rfl
    have hmLast : mLastSlot.toNat = 24 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hvC : SpanValid (AccountView.dataPtr market + mCumIdx) 8 :=
      spanSub fitM (by decide) (by omega)
    have hvL : SpanValid (AccountView.dataPtr market + mLastSlot) 8 :=
      spanSub fitM (by decide) (by omega)
    have hfMul : StepFrame (fun _ => False) 8 sClk sMul := StepFrame.of_symexec hSymM hStkM
    obtain ⟨⟨⟩, s1, hW1, hRest2⟩ := (bind_ok_iff ..).mp hRest
    obtain ⟨⟨⟩, s2, hW2, hPure⟩ := (bind_ok_iff ..).mp hRest2
    rw [← show storeU64 (AccountView.dataPtr market) mCumIdx _ = rawStoreU64 _ _ from rfl] at hW1
    rw [← show storeU64 (AccountView.dataPtr market) mLastSlot curSlot = rawStoreU64 _ _ from rfl] at hW2
    have hfW1 : StepFrame (inSpan (AccountView.dataPtr market) mSize) 0 sMul s1 :=
      (StepFrame.of_storeU64 hW1).weaken (by svm_wall_sub)
    have hfW2 : StepFrame (inSpan (AccountView.dataPtr market) mSize) 0 s1 s2 :=
      (StepFrame.of_storeU64 hW2).weaken (by svm_wall_sub)
    obtain rfl := (storeU64_ok_iff ..).mp hW1
    obtain rfl := (storeU64_ok_iff ..).mp hW2
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hPure
    svm_step_compose [hfClk, hfMul, hfW1, hfW2] => hfAll
    have hfFin : StepFrame (inSpan (AccountView.dataPtr market) mSize) 48 s _ :=
      hfAll.mono (W₂ := inSpan (AccountView.dataPtr market) mSize) (k₂ := 48)
        (fun _ hx => hx.elim (fun hx => hx.elim
          (fun hx => hx.elim False.elim False.elim) id) id)
        (by omega)
    exact ⟨hfFin, hfFin.room_of_le room (by omega),
      (SvmMetaPres.cpiHandler (SvmMetaPres.md _ _ _) hMul).trans hClkHand,
      (SvmMetaPres.callerProgramId (SvmMetaPres.md _ _ _) hMul).trans hClkCall⟩
  · obtain ⟨_, hEq⟩ := (pure_ok_iff ..).mp hRest
    subst hEq
    have hfFin : StepFrame (inSpan (AccountView.dataPtr market) mSize) 48 s t :=
      hfClk.mono (W₂ := inSpan (AccountView.dataPtr market) mSize) (k₂ := 48)
        (fun _ => False.elim) (by omega)
    exact ⟨hfFin, hfFin.room_of_le room (by omega), hClkHand, hClkCall⟩

private theorem refreshDebt_frame {obl : AccountView} {idx debt : UInt64} {s t : SvmState}
    {k : Nat} (hk : 8 ≤ k) (room : MathSpecs.StackRoom s k)
    (fitO : SpanValid (AccountView.dataPtr obl) oSize)
    (run : refreshDebt obl idx s = .ok debt t) :
    StepFrame (inSpan (AccountView.dataPtr obl + 40) 16) 8 s t ∧
      MathSpecs.StackRoom t (k - 8) ∧
      t.readU64 (AccountView.dataPtr obl + oDebt) = debt ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  unfold refreshDebt at run
  iterate 2 replace run := PeelFrameAuto.bind_readDataU64_ok run
  have hoSize : oSize.toNat = 64 := rfl
  have hoDebt : oDebt.toNat = 40 := rfl
  have hoIdx : oIdx.toNat = 48 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hvSpan : SpanValid (AccountView.dataPtr obl + 40) 16 :=
    spanSub fitO (by decide) (by omega)
  have hvDebt : SpanValid (AccountView.dataPtr obl + oDebt) 8 :=
    spanSub fitO (by decide) (by omega)
  have hvIdx : SpanValid (AccountView.dataPtr obl + oIdx) 8 :=
    spanSub fitO (by decide) (by omega)
  have h40P : (AccountView.dataPtr obl + 40).toNat = (AccountView.dataPtr obl).toNat + 40 :=
    u64_add_toNat_noWrap (by have := fitO.2; omega)
  have h48P : (AccountView.dataPtr obl + oIdx).toNat = (AccountView.dataPtr obl).toNat + 48 :=
    u64_add_toNat_noWrap (by have := fitO.2; omega)
  have h40D : (AccountView.dataPtr obl + oDebt).toNat = (AccountView.dataPtr obl).toNat + 40 :=
    u64_add_toNat_noWrap (by have := fitO.2; omega)
  have hDisj : spansDisjoint (AccountView.dataPtr obl + oIdx) 8
      (AccountView.dataPtr obl + oDebt) 8 := by
    unfold spansDisjoint; omega
  split at run
  · simp only [AccountView.writeDataU64, dataWord] at run
    obtain ⟨⟨⟩, s1, hW, hPure⟩ := (bind_ok_iff ..).mp run
    rw [← show storeU64 (AccountView.dataPtr obl) oIdx idx = rawStoreU64 _ _ from rfl] at hW
    have hfW : StepFrame (inSpan (AccountView.dataPtr obl + 40) 16) 8 s s1 :=
      ((StepFrame.of_storeU64 hW).weaken (by svm_wall_sub)).relax (by omega)
    obtain rfl := (storeU64_ok_iff ..).mp hW
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPure
    have hDebtEq : (s.writeU64 (AccountView.dataPtr obl + oIdx) idx).readU64
        (AccountView.dataPtr obl + oDebt) =
        s.readU64 (AccountView.dataPtr obl + oDebt) :=
      readU64_writeU64_disjoint_span _ _ _ _
        (by have := hvIdx.2; omega) (by have := hvDebt.2; omega) hDisj
    exact ⟨hfW, hfW.room_of_le room (by omega), hDebtEq, rfl, rfl⟩
  · have hRoom8 : 8 ≤ s.stackSp.toNat := by have := room.1; omega
    obtain ⟨accrued, sMul, hMul, _, _, hSymM, hStkM, run⟩ :=
      SymExec.step_mulDiv64 hRoom8 run
    simp only [AccountView.writeDataU64, dataWord] at run
    obtain ⟨⟨⟩, s1, hW1, hRest⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, s2, hW2, hPure⟩ := (bind_ok_iff ..).mp hRest
    rw [← show storeU64 (AccountView.dataPtr obl) oDebt accrued = rawStoreU64 _ _ from rfl] at hW1
    rw [← show storeU64 (AccountView.dataPtr obl) oIdx idx = rawStoreU64 _ _ from rfl] at hW2
    have hfMul : StepFrame (fun _ => False) 8 s sMul := StepFrame.of_symexec hSymM hStkM
    have hfW1 : StepFrame (inSpan (AccountView.dataPtr obl + 40) 16) 0 sMul s1 :=
      (StepFrame.of_storeU64 hW1).weaken (by svm_wall_sub)
    have hfW2 : StepFrame (inSpan (AccountView.dataPtr obl + 40) 16) 0 s1 s2 :=
      (StepFrame.of_storeU64 hW2).weaken (by svm_wall_sub)
    obtain rfl := (storeU64_ok_iff ..).mp hW1
    obtain rfl := (storeU64_ok_iff ..).mp hW2
    obtain ⟨hRetEq, rfl⟩ := (pure_ok_iff ..).mp hPure
    svm_step_compose [hfMul, hfW1, hfW2] => hfAll
    have hfFin : StepFrame (inSpan (AccountView.dataPtr obl + 40) 16) 8 s _ :=
      hfAll.mono (W₂ := inSpan (AccountView.dataPtr obl + 40) 16) (k₂ := 8)
        (fun _ hx => hx.elim (fun hx => hx.elim False.elim id) id) (by omega)
    have hDebtEq : ((sMul.writeU64 (AccountView.dataPtr obl + oDebt) accrued).writeU64
        (AccountView.dataPtr obl + oIdx) idx).readU64 (AccountView.dataPtr obl + oDebt) =
        debt := by
      rw [readU64_writeU64_disjoint_span _ _ _ _
        (by have := hvIdx.2; omega) (by have := hvDebt.2; omega) hDisj,
        readU64_writeU64_same', hRetEq]
    have hHand : ((sMul.writeU64 (AccountView.dataPtr obl + oDebt) accrued).writeU64
        (AccountView.dataPtr obl + oIdx) idx).cpiHandler = s.cpiHandler := by
      have hm : sMul.cpiHandler = s.cpiHandler := SvmMetaPres.cpiHandler (SvmMetaPres.md _ _ _) hMul
      exact hm
    have hCall : ((sMul.writeU64 (AccountView.dataPtr obl + oDebt) accrued).writeU64
        (AccountView.dataPtr obl + oIdx) idx).callerProgramId = s.callerProgramId := by
      have hm : sMul.callerProgramId = s.callerProgramId :=
        SvmMetaPres.callerProgramId (SvmMetaPres.md _ _ _) hMul
      exact hm
    exact ⟨hfFin, hfFin.room_of_le room (by omega), hDebtEq, hHand, hCall⟩

private theorem initMarket_zero_flag {marketData : Ptr} {s post : SvmState}
    (hvM : SpanValid marketData mSize)
    (h : (do zeroWords marketData 0 (mSize >>> 3); storeU8 marketData mInit 1) s = .ok () post) :
    StepFrame (inSpan marketData mSize) 0 s post ∧ post.readU8 (marketData + 0) = 1 := by
  have hmSize : mSize.toNat = 128 := rfl
  have hmInit : mInit.toNat = 0 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hBaseM : marketData.toNat + 128 ≤ 2 ^ 64 := by have := hvM.2; omega
  have hmZ : (marketData + 0).toNat = marketData.toNat := by
    have : (0 : UInt64) = 0 := rfl; rw [u64_add_0]
  have hn8 : ((mSize >>> 3).toNat * 8) = 128 := by decide
  have hv0 : SpanValid (marketData + mInit) 1 := spanSub hvM (by decide) (by omega)
  obtain ⟨⟨⟩, sZ, hZ, hF⟩ := (bind_ok_iff ..).mp h
  have hfZ : StepFrame (inSpan marketData mSize) 0 s sZ := by
    have hSym := SymExec.SymFrame.of_zeroWords hZ
    have hSp := PeelFrameAuto.zeroWords_stackSp hZ
    have hStk : MathSpecs.StackStep s sZ 0 := ⟨by rw [hSp]; omega, by rw [hSp]; exact Nat.le_refl _⟩
    exact (StepFrame.of_symexec hSym hStk).weaken (by svm_wall_sub)
  have hfF : StepFrame (inSpan marketData mSize) 0 sZ post :=
    (StepFrame.of_storeU8 hF).weaken (by svm_wall_sub)
  obtain rfl := (storeU8_ok_iff ..).mp hF
  svm_step_compose [hfZ, hfF] => hfAll
  have hRd : (sZ.writeU8 (marketData + mInit) 1).readU8 (marketData + 0) = 1 := by
    rw [show (0 : UInt64) = mInit from rfl, readU8_writeU8_same]
  exact ⟨hfAll.weaken (by svm_wall_sub), hRd⟩

private theorem initMarket_cfg_writes {marketData : Ptr} {bump colDec debtDec : UInt8}
    {ltvBps liqBonus : UInt16} {rate price curSlot : UInt64} {s post : SvmState}
    (hvM : SpanValid marketData mSize)
    (h : (do
      storeU8 marketData mBump bump
      storeU8 marketData mColDec colDec
      storeU8 marketData mDebtDec debtDec
      storeU16 marketData mLtvBps ltvBps
      storeU16 marketData mLiqBonus liqBonus
      storeU64 marketData mRate rate
      storeU64 marketData mPrice price
      storeU64 marketData mLastSlot curSlot) s = .ok () post) :
    StepFrame (inSpan (marketData + 1) 31) 0 s post := by
  have hmSize : mSize.toNat = 128 := rfl
  have hmBump : mBump.toNat = 1 := rfl
  have hmColDec : mColDec.toNat = 2 := rfl
  have hmDebtDec : mDebtDec.toNat = 3 := rfl
  have hmLtv : mLtvBps.toNat = 4 := rfl
  have hmLiq : mLiqBonus.toNat = 6 := rfl
  have hmRate : mRate.toNat = 8 := rfl
  have hmPrice : mPrice.toNat = 16 := rfl
  have hmLast : mLastSlot.toNat = 24 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h31 : (31 : UInt64).toNat = 31 := rfl
  have hvMid1 : SpanValid (marketData + 1) 31 := spanSub hvM (by decide) (by omega)
  have hvBump : SpanValid (marketData + mBump) 1 := spanSub hvM (by decide) (by omega)
  have hvCDec : SpanValid (marketData + mColDec) 1 := spanSub hvM (by decide) (by omega)
  have hvDDec : SpanValid (marketData + mDebtDec) 1 := spanSub hvM (by decide) (by omega)
  have hvLtv : SpanValid (marketData + mLtvBps) 2 := spanSub hvM (by decide) (by omega)
  have hvLiq : SpanValid (marketData + mLiqBonus) 2 := spanSub hvM (by decide) (by omega)
  have hvRate : SpanValid (marketData + mRate) 8 := spanSub hvM (by decide) (by omega)
  have hvPrice : SpanValid (marketData + mPrice) 8 := spanSub hvM (by decide) (by omega)
  have hvLast : SpanValid (marketData + mLastSlot) 8 := spanSub hvM (by decide) (by omega)
  svm_symexec h
  exact (StepFrame.of_symexec hframe hstack).weaken (by svm_wall_sub)

private theorem initMarket_ctr_writes {marketData : Ptr} {s post : SvmState}
    (hvM : SpanValid marketData mSize)
    (h : (do
      storeU64 marketData mTotDep 0
      storeU64 marketData mTotBor 0
      storeU64 marketData mCumIdx indexBase) s = .ok () post) :
    StepFrame (inSpan (marketData + 32) 24) 0 s post ∧
      post.readU64 (marketData + 32) = 0 ∧
      post.readU64 (marketData + 40) = 0 ∧
      post.readU64 (marketData + 48) = indexBase := by
  have hmSize : mSize.toNat = 128 := rfl
  have hmTotDep : mTotDep.toNat = 32 := rfl
  have hmTotBor : mTotBor.toNat = 40 := rfl
  have hmCum : mCumIdx.toNat = 48 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hvMid2 : SpanValid (marketData + 32) 24 := spanSub hvM (by decide) (by omega)
  have hvTD : SpanValid (marketData + mTotDep) 8 := spanSub hvM (by decide) (by omega)
  have hvTB : SpanValid (marketData + mTotBor) 8 := spanSub hvM (by decide) (by omega)
  have hvCI : SpanValid (marketData + mCumIdx) 8 := spanSub hvM (by decide) (by omega)
  have h32P : (marketData + mTotDep).toNat = marketData.toNat + 32 :=
    u64_add_toNat_noWrap (by have := hvM.2; omega)
  have h40P : (marketData + mTotBor).toNat = marketData.toNat + 40 :=
    u64_add_toNat_noWrap (by have := hvM.2; omega)
  have h48P : (marketData + mCumIdx).toNat = marketData.toNat + 48 :=
    u64_add_toNat_noWrap (by have := hvM.2; omega)
  have hDisjTB_TD : spansDisjoint (marketData + mTotBor) 8 (marketData + mTotDep) 8 := by
    have := hvTB.2; have := hvTD.2; unfold spansDisjoint; omega
  have hDisjCI_TD : spansDisjoint (marketData + mCumIdx) 8 (marketData + mTotDep) 8 := by
    have := hvCI.2; have := hvTD.2; unfold spansDisjoint; omega
  have hDisjCI_TB : spansDisjoint (marketData + mCumIdx) 8 (marketData + mTotBor) 8 := by
    have := hvCI.2; have := hvTB.2; unfold spansDisjoint; omega
  obtain ⟨⟨⟩, s1, hW1, hRest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s2, hW2, hW3⟩ := (bind_ok_iff ..).mp hRest
  have hf1 : StepFrame (inSpan (marketData + 32) 24) 0 s s1 :=
    (StepFrame.of_storeU64 hW1).weaken (by svm_wall_sub)
  have hf2 : StepFrame (inSpan (marketData + 32) 24) 0 s1 s2 :=
    (StepFrame.of_storeU64 hW2).weaken (by svm_wall_sub)
  have hf3 : StepFrame (inSpan (marketData + 32) 24) 0 s2 post :=
    (StepFrame.of_storeU64 hW3).weaken (by svm_wall_sub)
  have hfAll : StepFrame (inSpan (marketData + 32) 24) 0 s post :=
    (hf1.trans_same hf2).trans_same hf3
  obtain rfl := (storeU64_ok_iff ..).mp hW1
  obtain rfl := (storeU64_ok_iff ..).mp hW2
  obtain rfl := (storeU64_ok_iff ..).mp hW3
  have hTD : (((s.writeU64 (marketData + mTotDep) 0).writeU64
      (marketData + mTotBor) 0).writeU64 (marketData + mCumIdx) indexBase).readU64
      (marketData + 32) = 0 := by
    rw [show (32 : UInt64) = mTotDep from rfl,
      readU64_writeU64_disjoint_span _ _ _ _
        (by have := hvCI.2; omega) (by have := hvTD.2; omega) hDisjCI_TD,
      readU64_writeU64_disjoint_span _ _ _ _
        (by have := hvTB.2; omega) (by have := hvTD.2; omega) hDisjTB_TD,
      readU64_writeU64_same']
  have hTB : (((s.writeU64 (marketData + mTotDep) 0).writeU64
      (marketData + mTotBor) 0).writeU64 (marketData + mCumIdx) indexBase).readU64
      (marketData + 40) = 0 := by
    rw [show (40 : UInt64) = mTotBor from rfl,
      readU64_writeU64_disjoint_span _ _ _ _
        (by have := hvCI.2; omega) (by have := hvTB.2; omega) hDisjCI_TB,
      readU64_writeU64_same']
  have hCI : (((s.writeU64 (marketData + mTotDep) 0).writeU64
      (marketData + mTotBor) 0).writeU64 (marketData + mCumIdx) indexBase).readU64
      (marketData + 48) = indexBase := by
    rw [show (48 : UInt64) = mCumIdx from rfl, readU64_writeU64_same']
  exact ⟨hfAll, hTD, hTB, hCI⟩

private theorem initMarket_key_writes {marketData colKey debtKey : Ptr} {s post : SvmState}
    (hvM : SpanValid marketData mSize) (_hvCol : SpanValid colKey 32)
    (_hvDebt : SpanValid debtKey 32)
    (_hdCol : spansDisjoint marketData mSize colKey 32)
    (_hdDebt : spansDisjoint marketData mSize debtKey 32)
    (h : (do
      pubkeyCopy (marketData + mColVault) colKey
      pubkeyCopy (marketData + mDebtVault) debtKey) s = .ok () post) :
    StepFrame (inSpan (marketData + 56) 64) 0 s post := by
  have hmSize : mSize.toNat = 128 := rfl
  have hmCV : mColVault.toNat = 56 := rfl
  have hmDV : mDebtVault.toNat = 88 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hvCopy : SpanValid (marketData + 56) 64 := spanSub hvM (by decide) (by omega)
  have hvCV : SpanValid (marketData + mColVault) 32 := spanSub hvM (by decide) (by omega)
  have hvDV : SpanValid (marketData + mDebtVault) 32 := spanSub hvM (by decide) (by omega)
  svm_symexec h
  exact (StepFrame.of_symexec hframe hstack).weaken (by svm_wall_sub)

private theorem initMarket_write_frame {marketData colKey debtKey : Ptr}
    {bump colDec debtDec : UInt8} {ltvBps liqBonus : UInt16}
    {rate price curSlot : UInt64} {s post : SvmState}
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hvM : SpanValid marketData mSize) (hvCol : SpanValid colKey 32)
    (hvDebt : SpanValid debtKey 32)
    (hdCol : spansDisjoint marketData mSize colKey 32)
    (hdDebt : spansDisjoint marketData mSize debtKey 32)
    (h : (do
      zeroWords marketData 0 (mSize >>> 3)
      storeU8 marketData mInit 1
      storeU8 marketData mBump bump
      storeU8 marketData mColDec colDec
      storeU8 marketData mDebtDec debtDec
      storeU16 marketData mLtvBps ltvBps
      storeU16 marketData mLiqBonus liqBonus
      storeU64 marketData mRate rate
      storeU64 marketData mPrice price
      storeU64 marketData mLastSlot curSlot
      storeU64 marketData mTotDep 0
      storeU64 marketData mTotBor 0
      storeU64 marketData mCumIdx indexBase
      pubkeyCopy (marketData + mColVault) colKey
      pubkeyCopy (marketData + mDebtVault) debtKey) s = .ok () post) :
    StepFrame (inSpan marketData mSize) 0 s post ∧
      post.readU8 (marketData + 0) = 1 ∧
      post.readU64 (marketData + 32) = 0 ∧
      post.readU64 (marketData + 40) = 0 ∧
      post.readU64 (marketData + 48) = indexBase := by
  have hAss :
      (((do zeroWords marketData 0 (mSize >>> 3); storeU8 marketData mInit 1) >>= fun _ =>
        (do storeU8 marketData mBump bump; storeU8 marketData mColDec colDec
            storeU8 marketData mDebtDec debtDec; storeU16 marketData mLtvBps ltvBps
            storeU16 marketData mLiqBonus liqBonus; storeU64 marketData mRate rate
            storeU64 marketData mPrice price; storeU64 marketData mLastSlot curSlot) >>= fun _ =>
        (do storeU64 marketData mTotDep 0; storeU64 marketData mTotBor 0
            storeU64 marketData mCumIdx indexBase) >>= fun _ =>
        (do pubkeyCopy (marketData + mColVault) colKey
            pubkeyCopy (marketData + mDebtVault) debtKey))) s = .ok () post := by
    simpa only [bind_assoc] using h
  obtain ⟨⟨⟩, sF, hF, hRest⟩ := (bind_ok_iff ..).mp hAss
  obtain ⟨⟨⟩, sC, hC, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨⟨⟩, sT, hT, hK⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hf1, hInit1⟩ := initMarket_zero_flag hvM hF
  have hf2 := initMarket_cfg_writes hvM hC
  obtain ⟨hf3, hTD3, hTB3, hCI3⟩ := initMarket_ctr_writes hvM hT
  have hf4 := initMarket_key_writes hvM hvCol hvDebt hdCol hdDebt hK
  have hmSize : mSize.toNat = 128 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have h31 : (31 : UInt64).toNat = 31 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hvMid1 : SpanValid (marketData + 1) 31 := spanSub hvM (by decide) (by omega)
  have hvMid2 : SpanValid (marketData + 32) 24 := spanSub hvM (by decide) (by omega)
  have hvCopy : SpanValid (marketData + 56) 64 := spanSub hvM (by decide) (by omega)
  have hSpF : sF.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hf1.spLe hSp
  have hSpC : sC.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hf2.spLe hSpF
  have hSpT : sT.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hf3.spLe hSpC
  have h0Add : (marketData + 0).toNat = marketData.toNat := by
    have : (0 : UInt64) = 0 := rfl; rw [u64_add_0]
  have h1Add : (marketData + 1).toNat = marketData.toNat + 1 :=
    u64_add_toNat_noWrap (by have := hvM.2; omega)
  have h32Add : (marketData + 32).toNat = marketData.toNat + 32 :=
    u64_add_toNat_noWrap (by have := hvM.2; omega)
  have h56Add : (marketData + 56).toNat = marketData.toNat + 56 :=
    u64_add_toNat_noWrap (by have := hvM.2; omega)
  have hInit2 : sC.readU8 (marketData + 0) = 1 := by
    have hEq := hf2.mem (marketData + 0) (fun hor => hor.elim
      (fun hl => by have := hvM.1; omega)
      (fun hin => by unfold inSpan at hin; omega))
    exact (congrArg (·) hEq : sC.mem (marketData + 0) = sF.mem (marketData + 0)).trans hInit1
  have hInit3 : sT.readU8 (marketData + 0) = 1 := by
    have hEq := hf3.mem (marketData + 0) (fun hor => hor.elim
      (fun hl => by have := hvM.1; omega)
      (fun hin => by unfold inSpan at hin; omega))
    exact (congrArg (·) hEq : sT.mem (marketData + 0) = sC.mem (marketData + 0)).trans hInit2
  have hInitPost : post.readU8 (marketData + 0) = 1 := by
    have hEq := hf4.mem (marketData + 0) (fun hor => hor.elim
      (fun hl => by have := hvM.1; omega)
      (fun hin => by unfold inSpan at hin; omega))
    exact (congrArg (·) hEq : post.mem (marketData + 0) = sT.mem (marketData + 0)).trans hInit3
  have hTDPost : post.readU64 (marketData + 32) = 0 := by
    have hEq := readU64_eq_of_memEqRange (s1 := post) (s2 := sT) (a := marketData + 32)
      (by have := hvM.2; omega) fun x hx => hf4.mem x (fun hor => hor.elim
        (fun hl => by unfold inSpan at hx; have := hvM.1; have := hSpT; omega)
        (fun hin => by unfold inSpan at hx hin; omega))
    exact hEq.trans hTD3
  have hTBPost : post.readU64 (marketData + 40) = 0 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have h40Add : (marketData + 40).toNat = marketData.toNat + 40 :=
      u64_add_toNat_noWrap (by have := hvM.2; omega)
    have hEq := readU64_eq_of_memEqRange (s1 := post) (s2 := sT) (a := marketData + 40)
      (by have := hvM.2; omega) fun x hx => hf4.mem x (fun hor => hor.elim
        (fun hl => by unfold inSpan at hx; have := hvM.1; have := hSpT; omega)
        (fun hin => by unfold inSpan at hx hin; omega))
    exact hEq.trans hTB3
  have hCIPost : post.readU64 (marketData + 48) = indexBase := by
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h48Add : (marketData + 48).toNat = marketData.toNat + 48 :=
      u64_add_toNat_noWrap (by have := hvM.2; omega)
    have hEq := readU64_eq_of_memEqRange (s1 := post) (s2 := sT) (a := marketData + 48)
      (by have := hvM.2; omega) fun x hx => hf4.mem x (fun hor => hor.elim
        (fun hl => by unfold inSpan at hx; have := hvM.1; have := hSpT; omega)
        (fun hin => by unfold inSpan at hx hin; omega))
    exact hEq.trans hCI3
  svm_step_compose [hf1, hf2, hf3, hf4] => hfAll
  exact ⟨hfAll.weaken (by svm_wall_sub), hInitPost, hTDPost, hTBPost, hCIPost⟩

/-- End-to-end `InitMarket` (`op = 0`) verification over `executeChainTxn` and
    `Lending.entrypoint`: showcases `svm_peel_prefix` (3 accounts), `AccountFrameAuto`
    (`StepFrame` + `svm_step_compose => h` across clock sysvar read + `zeroWords` + writes),
    and `TxCommitAuto` (`ChainWireEnv` + `svm_commit_wire`), lifting the initialized market state
    and clean-account immutability to `Chain.accts`. -/
theorem entrypoint_initMarket_commit_wire
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 0)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c')
    (changed : c' ≠ c) :
    let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
    ∃ h3 : 3 ≤ metas.length,
      let marketSlot : Fin metas.length := ⟨0, by omega⟩
      let mktAcct := c'.acctOrEmpty (b.key marketSlot)
      c'.accts (b.key marketSlot) = some mktAcct ∧
      byteArrayRead mktAcct.data 0 = 1 ∧
      byteArrayReadU64 mktAcct.data 32 = 0 ∧
      byteArrayReadU64 mktAcct.data 40 = 0 ∧
      byteArrayReadU64 mktAcct.data 48 = indexBase ∧
      mktAcct.lamports = (b.acct marketSlot).lamports ∧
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
  simp only [show ((0 : UInt8) == 0) = true from rfl, ↓reduceIte] at hBranch
  replace hBranch := wrapLendingPrefix b hBranch
  unfold handleInitMarket at hBranch
  svm_peel_prefix hBranch with b
  have h3 : 3 ≤ metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  let marketSlot : Fin metas.length := ⟨0, by omega⟩
  let colSlot : Fin metas.length := ⟨1, by omega⟩
  let debtSlot : Fin metas.length := ⟨2, by omega⟩
  have nd0 : b.nonDup marketSlot = true := rfl
  have nd1 : b.nonDup colSlot = true := rfl
  have nd2 : b.nonDup debtSlot = true := rfl
  have wr0 : metaIsWritable metas (b.key marketSlot) = true :=
    (b.slot_info nd0).2.2.2.2.2.2.2.2.1.mp h_wr_0
  have sz0 : (b.acct marketSlot).data.size = mSize.toNat := by
    have hNW0 := (b.slot_info nd0).2.1
    have hDL := (b.slot_info nd0).2.2.2.2.2.2.1
    change b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 0 + ABI.accDataLenOffset) = _ at hDL
    rw [h_len_0] at hDL
    have hNat := congrArg UInt64.toNat hDL
    have hLt : (b.acct marketSlot).data.size < 2 ^ 64 := by
      dsimp only [marketSlot] at hNW0 ⊢; omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hNat
    exact hNat.symm
  have fitM : mSize.toNat ≤ (b.acct marketSlot).data.size := by omega
  have hInf0 := b.slot_info nd0
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 0) (by dsimp only [marketSlot] at hInf0; omega)
  have hvM : SpanValid (b.dataPtr 0) mSize := by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : mSize.toNat = 128 := rfl
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    dsimp only [marketSlot] at hInf0 fitM
    exact ⟨by omega, by omega⟩
  have hStack0 : MathSpecs.StackRoom b.sPre 50 := by
    have hEq : b.sPre.stackSp = STACK_MEM_HI := rfl
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    exact ⟨by rw [hEq, hHi]; omega, StepFrame.sPre_stackHi⟩
  have hvCol : SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    have hNW := b.slot_info nd1
    dsimp only [colSlot] at hNW
    have hKP : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : (32 : UInt64).toNat = 32 := rfl
    exact ⟨by omega, by omega⟩
  have hvDebt : SpanValid (AccountView.keyPtr (b.slotPtr 2)) 32 := by
    have hNW := b.slot_info nd2
    dsimp only [debtSlot] at hNW
    have hKP : (AccountView.keyPtr (b.slotPtr 2)).toNat = (b.slotPtr 2).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 2) (by omega)
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : (32 : UInt64).toNat = 32 := rfl
    exact ⟨by omega, by omega⟩
  have hdCol : spansDisjoint (b.dataPtr 0) mSize (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    have hD := TxCommitFrame.slotDisjoint (b := b)
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 from by decide)) nd0 nd1
    have hNW0 := b.slot_info nd0
    have hNW1 := b.slot_info nd1
    dsimp only [TxCommitFrame.SlotDisjoint, marketSlot, colSlot] at hD hNW0 hNW1 sz0
    have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    have hKP1 : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have : (32 : UInt64).toNat = 32 := rfl
    have : mSize.toNat = 128 := rfl
    unfold spansDisjoint; rcases hD with h | h <;> omega
  have hdDebt : spansDisjoint (b.dataPtr 0) mSize (AccountView.keyPtr (b.slotPtr 2)) 32 := by
    have hD := TxCommitFrame.slotDisjoint (b := b)
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 2 from by decide)) nd0 nd2
    have hNW0 := b.slot_info nd0
    have hNW2 := b.slot_info nd2
    dsimp only [TxCommitFrame.SlotDisjoint, marketSlot, debtSlot] at hD hNW0 hNW2 sz0
    have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    have hKP2 : (AccountView.keyPtr (b.slotPtr 2)).toNat = (b.slotPtr 2).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 2) (by omega)
    have : (32 : UInt64).toNat = 32 := rfl
    have : mSize.toNat = 128 := rfl
    unfold spansDisjoint; rcases hD with h | h <;> omega
  svm_symexec hBranch 13
  obtain ⟨curSlot, sClk, hClkRun, hRest⟩ := (bind_ok_iff ..).mp hBranch
  have hfClk := readCurrentSlot_frame (by omega) hStack0 hClkRun
  have hAcc0 : accPtr ACC_MEM_LO b.specs 0 = b.slotPtr 0 := rfl
  have hAcc1 : accPtr ACC_MEM_LO b.specs 1 = b.slotPtr 1 := rfl
  have hAcc2 : accPtr ACC_MEM_LO b.specs 2 = b.slotPtr 2 := rfl
  simp only [hAcc0, hAcc1, hAcc2, AccountView.writeDataU8, AccountView.writeDataU64, dataWord] at hRest
  obtain ⟨hfW, hInitP, hTDP, hTBP, hCIP⟩ :=
    initMarket_write_frame (hfClk.1.stackHi hStack0)
      hvM hvCol hvDebt hdCol hdDebt hRest
  svm_step_compose [hfClk.1, hfW] => hfComp
  have frame : StepFrame (b.inDirtyDataSlots [0]) 40 b.sPre wire.post := by
    refine hfComp.weaken fun x hx => hx.elim False.elim fun h => ?_
    exact inDirtyDataSlots_of_field b (i := marketSlot) (by simp [marketSlot]) nd0
      (off := 0) (size := mSize) (by simpa only [UInt64.toNat_zero, Nat.zero_add] using fitM)
      x (by simpa only [u64_add_0] using h)
  change wire.post.readU8 (b.dataPtr 0 + 0) = 1 at hInitP
  change wire.post.readU64 (b.dataPtr 0 + 32) = 0 at hTDP
  change wire.post.readU64 (b.dataPtr 0 + 40) = 0 at hTBP
  change wire.post.readU64 (b.dataPtr 0 + 48) = indexBase at hCIP
  have h128 : mSize.toNat = 128 := rfl
  have fit0 : 0 < (wire.slots.acct marketSlot).data.size := by
    rw [show wire.slots.acct marketSlot = b.acct marketSlot from rfl, sz0, h128]; decide
  have fit32 : 32 + 8 ≤ (wire.slots.acct marketSlot).data.size := by
    rw [show wire.slots.acct marketSlot = b.acct marketSlot from rfl, sz0, h128]; decide
  have fit40 : 40 + 8 ≤ (wire.slots.acct marketSlot).data.size := by
    rw [show wire.slots.acct marketSlot = b.acct marketSlot from rfl, sz0, h128]; decide
  have fit48 : 48 + 8 ≤ (wire.slots.acct marketSlot).data.size := by
    rw [show wire.slots.acct marketSlot = b.acct marketSlot from rfl, sz0, h128]; decide
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c'.accts (b.key marketSlot) = some (c'.acctOrEmpty (b.key marketSlot))
    svm_commit_wire with wire
  · change byteArrayRead (c'.acctOrEmpty (b.key marketSlot)).data 0 = 1
    svm_commit_wire with wire
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key marketSlot)).data 32 = 0
    svm_commit_wire with wire
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key marketSlot)).data 40 = 0
    svm_commit_wire with wire
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key marketSlot)).data 48 = indexBase
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (b.key marketSlot)).lamports = (b.acct marketSlot).lamports
    svm_commit_wire with wire
  · intro key clean notNew
    svm_commit_wire with wire

private theorem cpiPolicy_default (progId : Pubkey) :
    CpiPolicyAgave progId defaultCpiHandler :=
  cpiPolicy_implies_cpiPolicyAgave (defaultCpiHandler_satisfies_cpiPolicy progId)

private theorem transferWrites_avoids_other_slot {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (iSrc iDst j : Fin n)
    (hNdS : b.nonDup iSrc = true) (hNdD : b.nonDup iDst = true) (hNdJ : b.nonDup j = true)
    (hNeS : j ≠ iSrc) (hNeD : j ≠ iDst) {x : Ptr} (hxLo : (b.slotPtr j.val).toNat ≤ x.toNat)
    (hxHi : x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
      ABI.maxPermittedDataIncrease.toNat) :
    ¬ AgaveAuto.transferWrites (b.slotPtr iSrc.val) (b.slotPtr iDst.val) x := by
  have hInfS := b.slot_info hNdS
  have hInfD := b.slot_info hNdD
  have hInfJ := b.slot_info hNdJ
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDS := TxCommitFrame.slotDisjoint (b := b) hNeS hNdJ hNdS
  have hDD := TxCommitFrame.slotDisjoint (b := b) hNeD hNdJ hNdD
  unfold TxCommitFrame.SlotDisjoint at hDS hDD
  have hLamS : (b.slotPtr iSrc.val + ABI.accLamportsOffset).toNat =
      (b.slotPtr iSrc.val).toNat + 72 :=
    u64_add_toNat_noWrap (by change _ + 72 < _; omega)
  have hLamD : (b.slotPtr iDst.val + ABI.accLamportsOffset).toNat =
      (b.slotPtr iDst.val).toNat + 72 :=
    u64_add_toNat_noWrap (by change _ + 72 < _; omega)
  have hDataS := dataPtr_toNat_of_lt (a := b.slotPtr iSrc.val) (by omega)
  have hDataD := dataPtr_toNat_of_lt (a := b.slotPtr iDst.val) (by omega)
  have h64S : (AccountView.dataPtr (b.slotPtr iSrc.val) + 64).toNat =
      (b.slotPtr iSrc.val).toNat + 152 := by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDataS]; omega
  have h64D : (AccountView.dataPtr (b.slotPtr iDst.val) + 64).toNat =
      (b.slotPtr iDst.val).toNat + 152 := by
    have : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), hDataD]; omega
  rintro (hLow | hSD | hDD' | hSL | hDL)
  · omega
  · unfold inSpan at hSD
    have h65 : (65 : UInt64).toNat = 65 := rfl
    rcases hDS with h | h <;> omega
  · unfold inSpan at hDD'
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hDD with h | h <;> omega
  · unfold inSpan at hSL
    have : (8 : UInt64).toNat = 8 := rfl
    rcases hDS with h | h <;> omega
  · unfold inSpan at hDL
    have : (8 : UInt64).toNat = 8 := rfl
    rcases hDD with h | h <;> omega

private theorem slot_unchanged_of_transfer {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (iSrc iDst j : Fin n)
    {s t : SvmState} (hSym : SymExec.SymFrame (AgaveAuto.transferWrites (b.slotPtr iSrc.val)
      (b.slotPtr iDst.val)) s t) (hRoom : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hNdS : b.nonDup iSrc = true) (hNdD : b.nonDup iDst = true) (hNdJ : b.nonDup j = true)
    (hNeS : j ≠ iSrc) (hNeD : j ≠ iDst) :
    ∀ x : Ptr, (b.slotPtr j.val).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
        ABI.maxPermittedDataIncrease.toNat →
      t.mem x = s.mem x := by
  intro x hxLo hxHi
  have hInfJ := b.slot_info hNdJ
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine hSym.mem x (fun hor => hor.elim (fun hs => by omega) ?_)
  exact transferWrites_avoids_other_slot b iSrc iDst j hNdS hNdD hNdJ hNeS hNeD hxLo hxHi

private theorem transferGeometry_of_slot_agree {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) {s : SvmState}
    (iTok iSrc iMint iDst iAuth : Fin n)
    (hNdT : b.nonDup iTok = true) (hNdS : b.nonDup iSrc = true) (hNdM : b.nonDup iMint = true)
    (hNdD : b.nonDup iDst = true) (hNdA : b.nonDup iAuth = true)
    (hTokId : b.key iTok = splTokenProgId)
    (hAgreeT : ∀ x, (b.slotPtr iTok.val).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr iTok.val).toNat + 88 → s.mem x = b.sPre.mem x)
    (hAgreeS : ∀ x, (b.slotPtr iSrc.val).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr iSrc.val).toNat + 88 → s.mem x = b.sPre.mem x)
    (hAgreeD : ∀ x, (b.slotPtr iDst.val).toNat ≤ x.toNat →
      x.toNat < (b.slotPtr iDst.val).toNat + 88 → s.mem x = b.sPre.mem x) :
    TransferGeometry s (b.slotPtr iTok.val) (b.slotPtr iSrc.val) (b.slotPtr iMint.val)
      (b.slotPtr iDst.val) (b.slotPtr iAuth.val) := by
  have hT := b.slot_info hNdT
  have hS := b.slot_info hNdS
  have hM := b.slot_info hNdM
  have hD := b.slot_info hNdD
  have hA := b.slot_info hNdA
  have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hTokKey : accKey s (b.slotPtr iTok.val) = splTokenProgId := by
    have hKPtr := keyPtr_toNat_of_lt (a := b.slotPtr iTok.val) (by omega)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hK := readPubkey_eq_of_memEqRange (s1 := s) (s2 := b.sPre)
      (a := AccountView.keyPtr (b.slotPtr iTok.val)) (by omega) (fun x hx => by
        unfold inSpan at hx
        exact hAgreeT x (by omega) (by omega))
    unfold accKey
    rw [hK, hT.2.2.2.1, hTokId]
  have hLenS : s.readU64 (b.slotPtr iSrc.val + ABI.accDataLenOffset) =
      UInt64.ofNat (b.acct iSrc).data.size := by
    have hDLOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hDL := u64_add_toNat_noWrap (a := b.slotPtr iSrc.val) (b := ABI.accDataLenOffset)
      (by change _ + 80 < _; omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hL := readU64_eq_of_memEqRange (s1 := s) (s2 := b.sPre)
      (a := b.slotPtr iSrc.val + ABI.accDataLenOffset) (by omega) (fun x hx => by
        unfold inSpan at hx
        exact hAgreeS x (by omega) (by omega))
    exact hL.trans hS.2.2.2.2.2.2.1
  have hLenD : s.readU64 (b.slotPtr iDst.val + ABI.accDataLenOffset) =
      UInt64.ofNat (b.acct iDst).data.size := by
    have hDLOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hDL := u64_add_toNat_noWrap (a := b.slotPtr iDst.val) (b := ABI.accDataLenOffset)
      (by change _ + 80 < _; omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hL := readU64_eq_of_memEqRange (s1 := s) (s2 := b.sPre)
      (a := b.slotPtr iDst.val + ABI.accDataLenOffset) (by omega) (fun x hx => by
        unfold inSpan at hx
        exact hAgreeD x (by omega) (by omega))
    exact hL.trans hD.2.2.2.2.2.2.1
  refine ⟨hT.1, by omega, hTokKey, hS.1, ?_, hD.1, ?_, hM.1, by omega, hA.1, by omega⟩
  · rw [hLenS, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  · rw [hLenD, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega

/-- End-to-end `Repay` (`op = 3`) verification over `Lending.entrypoint`:
    showcases `svm_peel_prefix` (7 accounts), `AccountFrameAuto` (`StepFrame` +
    `svm_step_compose => h` across `accrueInterest`, `refreshDebt`, SPL CPI, and tail writes),
    and `SplTransferAuto` v2 (`SplTransferPostGen`, `SplTransferPrivileges`,
    `SplTransferEffect.conserves`), proving strict debt reduction, collateral preservation,
    token balance conservation, and mint-account immutability. -/
theorem entrypoint_repay_spl_v2
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (nodup : (metas.map TxAccMeta.key).Nodup)
    (hIx : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 3)
    (hTok : ∀ h6 : 6 < metas.length,
      (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).key ⟨6, h6⟩ =
        splTokenProgId)
    (run : entrypoint ACC_MEM_LO
      (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () t) :
    let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
    ∃ h7 : 7 ≤ metas.length,
      let userSlot : Fin metas.length := ⟨0, by omega⟩
      let reqAmt := b.sPre.readU64 (b.ixSlice.ptr + 1)
      ∃ curIdx accrued curDebt refreshed sCpi,
        accrueInterest (b.slotPtr 1) b.sPre = .ok curIdx accrued ∧
        refreshDebt (b.slotPtr 2) curIdx accrued = .ok curDebt refreshed ∧
        let payAmt := if reqAmt ≤ curDebt then reqAmt else curDebt
        t.readU64 (b.dataPtr 2 + oDebt) = curDebt - payAmt ∧
        t.readU64 (b.dataPtr 2 + oDebt) < refreshed.readU64 (b.dataPtr 2 + oDebt) ∧
        t.readU64 (b.dataPtr 2 + oCol) = b.sPre.readU64 (b.dataPtr 2 + oCol) ∧
        SplTransferPostGen refreshed sCpi (b.slotPtr 5) (b.slotPtr 3) (b.slotPtr 4)
          (b.slotPtr 0) payAmt ∧
        SplTransferPrivileges refreshed (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 0) ∧
        (splBalance sCpi (b.slotPtr 5)).toNat + (splBalance sCpi (b.slotPtr 4)).toNat =
          (splBalance refreshed (b.slotPtr 5)).toNat + (splBalance refreshed (b.slotPtr 4)).toNat ∧
        StepFrame (fun x =>
          inSpan (b.dataPtr 1) mSize x ∨
          inSpan (b.dataPtr 2) oSize x ∨
          AgaveAuto.transferWrites (b.slotPtr 5) (b.slotPtr 4) x) 440 b.sPre t ∧
        AccMemUnchanged b.sPre t (b.slotPtr 3) 88 ∧
        b.key userSlot ∈ signers := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  svm_peel_prefix run with b
  have hOpByte : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = 3 := by
    have hB := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
    simpa only [TxSlotBundle.sPre, TxSlotBundle.specs,
      show (0 : UInt64) = UInt64.ofNat 0 from rfl, hOp] using hB
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  rw [hOpByte] at hBranch
  simp only [show ((3 : UInt8) == 0) = false from rfl,
    show ((3 : UInt8) == 1) = false from rfl,
    show ((3 : UInt8) == 2) = false from rfl,
    show ((3 : UInt8) == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapLendingPrefix b hBranch
  unfold handleRepay at hBranch
  svm_peel_prefix hBranch with b
  have h7 : 7 ≤ metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  let userSlot : Fin metas.length := ⟨0, by omega⟩
  let marketSlot : Fin metas.length := ⟨1, by omega⟩
  let oblSlot : Fin metas.length := ⟨2, by omega⟩
  let mintSlot : Fin metas.length := ⟨3, by omega⟩
  let vaultSlot : Fin metas.length := ⟨4, by omega⟩
  let userDebtSlot : Fin metas.length := ⟨5, by omega⟩
  let tokSlot : Fin metas.length := ⟨6, by omega⟩
  have nd0 : b.nonDup userSlot = true := rfl
  have nd1 : b.nonDup marketSlot = true := rfl
  have nd2 : b.nonDup oblSlot = true := rfl
  have nd3 : b.nonDup mintSlot = true := rfl
  have nd4 : b.nonDup vaultSlot = true := rfl
  have nd5 : b.nonDup userDebtSlot = true := rfl
  have nd6 : b.nonDup tokSlot = true := rfl
  have hAcc0 : accPtr ACC_MEM_LO b.specs 0 = b.slotPtr 0 := rfl
  have hAcc1 : accPtr ACC_MEM_LO b.specs 1 = b.slotPtr 1 := rfl
  have hAcc2 : accPtr ACC_MEM_LO b.specs 2 = b.slotPtr 2 := rfl
  have hAcc3 : accPtr ACC_MEM_LO b.specs 3 = b.slotPtr 3 := rfl
  have hAcc4 : accPtr ACC_MEM_LO b.specs 4 = b.slotPtr 4 := rfl
  have hAcc5 : accPtr ACC_MEM_LO b.specs 5 = b.slotPtr 5 := rfl
  have hAcc6 : accPtr ACC_MEM_LO b.specs 6 = b.slotPtr 6 := rfl
  have hIxPtr : b.ixSlice.ptr = afterAccsPtr ACC_MEM_LO b.specs + 8 := rfl
  have hStack0 : MathSpecs.StackRoom b.sPre 500 := by
    have hEq : b.sPre.stackSp = STACK_MEM_HI := rfl
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    exact ⟨by rw [hEq, hHi]; omega, StepFrame.sPre_stackHi⟩
  unfold checkMarket checkObligation at hBranch
  svm_symexec hBranch 40
  obtain ⟨curIdx, accrued, hAccrue, hBranch⟩ := (bind_ok_iff ..).mp hBranch
  obtain ⟨curDebt, refreshed, hRefresh, hBranch⟩ := (bind_ok_iff ..).mp hBranch
  obtain ⟨hPayPos, hBranch⟩ := SymExec.step_require hBranch
  replace hBranch := PeelFrameAuto.bind_readDataU8_ok hBranch
  obtain ⟨⟨⟩, sCpi, hCpiRun, hTail⟩ := (bind_ok_iff ..).mp hBranch
  rw [hAcc1] at hAccrue
  rw [hAcc2] at hRefresh
  rw [hAcc0, hAcc3, hAcc4, hAcc5, hAcc6] at hCpiRun
  simp only [hAcc1, hAcc2, AccountView.writeDataU64, AccountView.readDataU64, dataWord] at hTail
  have sz1 : (b.acct marketSlot).data.size = mSize.toNat := by
    have hNW := (b.slot_info nd1).2.1
    have hDL := (b.slot_info nd1).2.2.2.2.2.2.1
    change b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 1 + ABI.accDataLenOffset) = _ at hDL
    rw [hreq_2] at hDL
    have hNat := congrArg UInt64.toNat hDL
    have hLt : (b.acct marketSlot).data.size < 2 ^ 64 := by
      dsimp only [marketSlot] at hNW ⊢; omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hNat
    exact hNat.symm
  have sz2 : (b.acct oblSlot).data.size = oSize.toNat := by
    have hNW := (b.slot_info nd2).2.1
    have hDL := (b.slot_info nd2).2.2.2.2.2.2.1
    change b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 2 + ABI.accDataLenOffset) = _ at hDL
    rw [hreq_6] at hDL
    have hNat := congrArg UInt64.toNat hDL
    have hLt : (b.acct oblSlot).data.size < 2 ^ 64 := by
      dsimp only [oblSlot] at hNW ⊢; omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hNat
    exact hNat.symm
  have hNW1 := (b.slot_info nd1).2.1
  have hNW2 := (b.slot_info nd2).2.1
  have hDP1_0 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 1) (by dsimp only [marketSlot] at hNW1; omega)
  have hDP2_0 : (b.dataPtr 2).toNat = (b.slotPtr 2).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 2) (by dsimp only [oblSlot] at hNW2; omega)
  have fitM : SpanValid (b.dataPtr 1) mSize := by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : mSize.toNat = 128 := rfl
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have := (b.slot_info nd1).1
    dsimp only [marketSlot] at *
    exact ⟨by omega, by omega⟩
  have fitO : SpanValid (b.dataPtr 2) oSize := by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : oSize.toNat = 64 := rfl
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have := (b.slot_info nd2).1
    dsimp only [oblSlot] at *
    exact ⟨by omega, by omega⟩
  obtain ⟨hfAccFrame, hfAccRoom, hfAccHand, hfAccCall⟩ :=
    accrueInterest_frame (by omega) hStack0 fitM hAccrue
  obtain ⟨hfRefFrame, hfRefRoom, hfRefDebt, hfRefHand, hfRefCall⟩ :=
    refreshDebt_frame (by omega) hfAccRoom fitO hRefresh
  svm_step_compose [hfAccFrame, hfRefFrame] => hfPreCpi
  have hRefRoom : MathSpecs.StackRoom refreshed 376 := hfRefRoom.mono (by omega)
  have hInf0 := b.slot_info nd0
  have hInf1 := b.slot_info nd1
  have hInf2 := b.slot_info nd2
  have hInf3 := b.slot_info nd3
  have hInf4 := b.slot_info nd4
  have hInf5 := b.slot_info nd5
  have hInf6 := b.slot_info nd6
  dsimp only [userSlot, marketSlot, oblSlot, mintSlot, vaultSlot, userDebtSlot, tokSlot]
    at hInf0 hInf1 hInf2 hInf3 hInf4 hInf5 hInf6 sz1 sz2
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hPreMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (inSpan (b.dataPtr 1) mSize x ∨ inSpan (b.dataPtr 2 + 40) 16 x) →
      refreshed.mem x = b.sPre.mem x := by
    intro x hxLo hOut
    have hSpPre : b.sPre.stackSp = STACK_MEM_HI := rfl
    exact hfPreCpi.mem x (fun hor => hor.elim
      (fun hl => by rw [hSpPre] at hl; omega)
      (fun hw => hOut hw))
  have slotAgree : ∀ (j : Fin metas.length), b.nonDup j = true →
      j ≠ marketSlot → j ≠ oblSlot →
      ∀ x : Ptr, (b.slotPtr j.val).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
          ABI.maxPermittedDataIncrease.toNat →
        refreshed.mem x = b.sPre.mem x := by
    intro j hNdJ hNe1 hNe2 x hxLo hxHi
    have hInfJ := b.slot_info hNdJ
    have hDJ1 := TxCommitFrame.slotDisjoint (b := b) hNe1 hNdJ nd1
    have hDJ2 := TxCommitFrame.slotDisjoint (b := b) hNe2 hNdJ nd2
    dsimp only [TxCommitFrame.SlotDisjoint, marketSlot, oblSlot] at hDJ1 hDJ2
    have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDP1 := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have hDP2 : (b.dataPtr 2).toNat = (b.slotPtr 2).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 2) (by omega)
    have h40Add : (b.dataPtr 2 + 40).toNat = (b.slotPtr 2).toNat + 128 := by
      have : (40 : UInt64).toNat = 40 := rfl
      have : oSize.toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by have := fitO.2; omega), hDP2]; omega
    have hmSize : mSize.toNat = 128 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    refine hPreMem x (by omega) (fun hor => ?_)
    rcases hor with hm | ho
    · unfold inSpan at hm; rcases hDJ1 with h | h <;> omega
    · unfold inSpan at ho; rcases hDJ2 with h | h <;> omega
  have hGeo : TransferGeometry refreshed (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 3)
      (b.slotPtr 4) (b.slotPtr 0) :=
    transferGeometry_of_slot_agree b tokSlot userDebtSlot mintSlot vaultSlot userSlot
      nd6 nd5 nd3 nd4 nd0 (hTok (by omega))
      (fun x hx1 hx2 => slotAgree tokSlot nd6
        (Fin.ne_of_val_ne (show (6 : Nat) ≠ 1 from by decide))
        (Fin.ne_of_val_ne (show (6 : Nat) ≠ 2 from by decide)) x hx1 (by dsimp only [tokSlot] at hx2 ⊢; omega))
      (fun x hx1 hx2 => slotAgree userDebtSlot nd5
        (Fin.ne_of_val_ne (show (5 : Nat) ≠ 1 from by decide))
        (Fin.ne_of_val_ne (show (5 : Nat) ≠ 2 from by decide)) x hx1 (by dsimp only [userDebtSlot] at hx2 ⊢; omega))
      (fun x hx1 hx2 => slotAgree vaultSlot nd4
        (Fin.ne_of_val_ne (show (4 : Nat) ≠ 1 from by decide))
        (Fin.ne_of_val_ne (show (4 : Nat) ≠ 2 from by decide)) x hx1 (by dsimp only [vaultSlot] at hx2 ⊢; omega))
  have hDisj54 : spansDisjoint (b.slotPtr 5) 253 (b.slotPtr 4) 253 := by
    have hD := TxCommitFrame.slotDisjoint (b := b)
      (Fin.ne_of_val_ne (show (5 : Nat) ≠ 4 from by decide)) nd5 nd4
    unfold TxCommitFrame.SlotDisjoint at hD
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint; dsimp only [userDebtSlot, vaultSlot] at hD
    rcases hD with h | h <;> omega
  have hRefCaller : refreshed.callerProgramId = pubkeyToBytes progId :=
    hfRefCall.trans (hfAccCall.trans rfl)
  have hRefHand : refreshed.cpiHandler = defaultCpiHandler :=
    hfRefHand.trans (hfAccHand.trans rfl)
  have hPol : CpiPolicyAgave (bytesToPubkey refreshed.callerProgramId) refreshed.cpiHandler := by
    rw [hRefCaller, hRefHand, bytesToPubkey_pubkeyToBytes]; exact cpiPolicy_default progId
  obtain ⟨hPostGen, hSymCpi, hPriv, hSpCpi, hSlotCpi, _, _⟩ :=
    spl_transfer_checked_postgen_spec hPol hRefRoom hGeo (fun _ => hDisj54) hCpiRun
  have hfCpi : StepFrame (AgaveAuto.transferWrites (b.slotPtr 5) (b.slotPtr 4))
      376 refreshed sCpi := by
    refine StepFrame.of_symexec hSymCpi ?_
    have h376 : (376 : UInt64).toNat = 376 := rfl
    have hRoom376 : (376 : UInt64).toNat ≤ refreshed.stackSp.toNat := by
      have := hRefRoom.1; omega
    have hSpEq : sCpi.stackSp.toNat = refreshed.stackSp.toNat - 376 := by
      rw [hSpCpi, u64_sub_toNat_noWrap hRoom376, h376]
    exact ⟨by omega, by omega⟩
  have hmTot : mTotBor.toNat = 40 := rfl
  have hoDebtOff : oDebt.toNat = 40 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hvDebt : SpanValid (b.dataPtr 2 + oDebt) 8 := spanSub fitO (by decide) (by decide)
  have hvTot : SpanValid (b.dataPtr 1 + mTotBor) 8 := spanSub fitM (by decide) (by decide)
  have hvO16 : SpanValid (b.dataPtr 2 + 40) 16 := spanSub fitO (by decide) (by decide)
  svm_symexec hTail
  have hfTail : StepFrame (fun x => inSpan (b.dataPtr 1) mSize x ∨ inSpan (b.dataPtr 2 + 40) 16 x)
      0 sCpi t := by
    have hf := StepFrame.of_symexec hframe hstack
    exact hf.weaken (by svm_wall_sub)
  svm_step_compose [hfAccFrame, hfRefFrame, hfCpi, hfTail] => hfAll
  have hoSize : oSize.toNat = 64 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h40P2 : (b.dataPtr 2 + 40).toNat = (b.dataPtr 2).toNat + 40 :=
    u64_add_toNat_noWrap (by have := fitO.2; omega)
  have h40P2' : (AccountView.dataPtr (b.slotPtr 2) + 40).toNat = (b.dataPtr 2).toNat + 40 := h40P2
  have hfComposite : StepFrame (fun x =>
      inSpan (b.dataPtr 1) mSize x ∨
      inSpan (b.dataPtr 2) oSize x ∨
      AgaveAuto.transferWrites (b.slotPtr 5) (b.slotPtr 4) x) 440 b.sPre t :=
    hfAll.mono (W₂ := fun x =>
      inSpan (b.dataPtr 1) mSize x ∨
      inSpan (b.dataPtr 2) oSize x ∨
      AgaveAuto.transferWrites (b.slotPtr 5) (b.slotPtr 4) x) (k₂ := 440)
      (fun _ hx => hx.elim (fun hx => hx.elim
        (fun hx => hx.elim Or.inl
          (fun h2 => Or.inr (Or.inl (by unfold inSpan at h2 ⊢; omega))))
        (fun h3 => Or.inr (Or.inr h3)))
        (fun h4 => h4.elim Or.inl
          (fun ho => Or.inr (Or.inl (by unfold inSpan at ho ⊢; omega)))))
      (by omega)
  have hD12 := TxCommitFrame.slotDisjoint (b := b)
    (Fin.ne_of_val_ne (show (1 : Nat) ≠ 2 from by decide)) nd1 nd2
  dsimp only [TxCommitFrame.SlotDisjoint, marketSlot, oblSlot] at hD12
  have hDP1 := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hDP2 := dataPtr_toNat_of_lt (a := b.slotPtr 2) (by omega)
  have hDisjTotDebt : spansDisjoint (b.dataPtr 1 + mTotBor) 8 (b.dataPtr 2 + oDebt) 8 := by
    have := hvTot.2; have := hvDebt.2
    have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have ht : (b.dataPtr 1 + mTotBor).toNat = (b.dataPtr 1).toNat + 40 :=
      u64_add_toNat_noWrap (by have := fitM.2; omega)
    have hd : (b.dataPtr 2 + oDebt).toNat = (b.dataPtr 2).toNat + 40 :=
      u64_add_toNat_noWrap (by have := fitO.2; omega)
    unfold spansDisjoint; rcases hD12 with h | h <;> omega
  have hDebtPost : t.readU64 (b.dataPtr 2 + oDebt) =
      curDebt - (if b.sPre.readU64 (b.ixSlice.ptr + 1) ≤ curDebt
        then b.sPre.readU64 (b.ixSlice.ptr + 1) else curDebt) := by
    have hD_fit : (b.dataPtr 2 + oDebt).toNat + 8 ≤ 2 ^ 64 := by have := hvDebt.2; omega
    have hT_fit : (b.dataPtr 1 + mTotBor).toNat + 8 ≤ 2 ^ 64 := by have := hvTot.2; omega
    have hPost1 : t.readU64 (b.dataPtr 2 + oDebt) = sCpi₁.readU64 (b.dataPtr 2 + oDebt) := by
      rw [hsCpi₂]
      exact readU64_writeU64_disjoint_span _ _ _ _ hT_fit hD_fit hDisjTotDebt
    have hPost0 : sCpi₁.readU64 (b.dataPtr 2 + oDebt) =
        curDebt - (if b.sPre.readU64 (b.ixSlice.ptr + 1) ≤ curDebt
          then b.sPre.readU64 (b.ixSlice.ptr + 1) else curDebt) := by
      rw [hsCpi₁]
      exact readU64_writeU64_same' _ _ _
    exact hPost1.trans hPost0
  have hPayLe : (if b.sPre.readU64 (b.ixSlice.ptr + 1) ≤ curDebt
      then b.sPre.readU64 (b.ixSlice.ptr + 1) else curDebt) ≤ curDebt := by
    split <;> rename_i hle
    · exact hle
    · exact UInt64.le_refl _
  have hPayPosNat : 0 < (if b.sPre.readU64 (b.ixSlice.ptr + 1) ≤ curDebt
      then b.sPre.readU64 (b.ixSlice.ptr + 1) else curDebt).toNat :=
    UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPayPos)
  have hDebtLt : t.readU64 (b.dataPtr 2 + oDebt) < refreshed.readU64 (b.dataPtr 2 + oDebt) := by
    have hRefD : refreshed.readU64 (b.dataPtr 2 + oDebt) = curDebt := hfRefDebt
    have hPayLeNat := UInt64.le_iff_toNat_le.mp hPayLe
    rw [hDebtPost, hRefD, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hPayLe]
    omega
  have hColEq : t.readU64 (b.dataPtr 2 + oCol) = b.sPre.readU64 (b.dataPtr 2 + oCol) := by
    have hoCol : oCol.toNat = 32 := rfl
    have h32 : (b.dataPtr 2 + oCol).toNat = (b.dataPtr 2).toNat + 32 :=
      u64_add_toNat_noWrap (by have := fitO.2; omega)
    have hmSize : mSize.toNat = 128 := rfl
    have hD25 : ∀ {x : Ptr}, (b.slotPtr 2).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr 2).toNat + 88 + (b.acct oblSlot).data.size +
          ABI.maxPermittedDataIncrease.toNat →
        ¬ AgaveAuto.transferWrites (b.slotPtr 5) (b.slotPtr 4) x :=
      fun hxLo hxHi => transferWrites_avoids_other_slot b userDebtSlot vaultSlot oblSlot
        nd5 nd4 nd2 (Fin.ne_of_val_ne (show (2 : Nat) ≠ 5 from by decide))
        (Fin.ne_of_val_ne (show (2 : Nat) ≠ 4 from by decide)) hxLo hxHi
    have hSpPre : b.sPre.stackSp = STACK_MEM_HI := rfl
    have hfNoCol : StepFrame (fun x => inSpan (b.dataPtr 1) mSize x ∨
        inSpan (b.dataPtr 2 + 40) 16 x ∨
        AgaveAuto.transferWrites (b.slotPtr 5) (b.slotPtr 4) x) 440 b.sPre t :=
      hfAll.mono (W₂ := fun x => inSpan (b.dataPtr 1) mSize x ∨
        inSpan (b.dataPtr 2 + 40) 16 x ∨
        AgaveAuto.transferWrites (b.slotPtr 5) (b.slotPtr 4) x) (k₂ := 440)
        (fun _ hx => hx.elim (fun hx => hx.elim
          (fun hx => hx.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))
          (fun h3 => Or.inr (Or.inr h3)))
          (fun h4 => h4.elim Or.inl (fun ho => Or.inr (Or.inl ho)))) (by omega)
    refine readU64_eq_of_memEqRange (s1 := t) (s2 := b.sPre) (a := b.dataPtr 2 + oCol)
      (by have := fitO.2; omega) fun x hx => hfNoCol.mem x (fun hor => hor.elim
        (fun hl => by unfold inSpan at hx; rw [hSpPre] at hl; omega)
        (fun hw => by
          unfold inSpan at hx
          have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          rcases hw with hm | ho | ht
          · unfold inSpan at hm; rcases hD12 with h | h <;> omega
          · unfold inSpan at ho; omega
          · exact hD25 (by omega)
              (by dsimp only [oblSlot]; omega) ht))
  have hMintUnch : AccMemUnchanged b.sPre t (b.slotPtr 3) 88 := by
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hSpPre : b.sPre.stackSp = STACK_MEM_HI := rfl
    have hD31 := TxCommitFrame.slotDisjoint (b := b)
      (Fin.ne_of_val_ne (show (3 : Nat) ≠ 1 from by decide)) nd3 nd1
    have hD32 := TxCommitFrame.slotDisjoint (b := b)
      (Fin.ne_of_val_ne (show (3 : Nat) ≠ 2 from by decide)) nd3 nd2
    dsimp only [TxCommitFrame.SlotDisjoint, mintSlot, marketSlot, oblSlot] at hD31 hD32
    have h35 : ∀ {x : Ptr}, (b.slotPtr 3).toNat ≤ x.toNat →
        x.toNat < (b.slotPtr 3).toNat + 88 + (b.acct mintSlot).data.size +
          ABI.maxPermittedDataIncrease.toNat →
        ¬ AgaveAuto.transferWrites (b.slotPtr 5) (b.slotPtr 4) x :=
      fun hxLo hxHi => transferWrites_avoids_other_slot b userDebtSlot vaultSlot mintSlot
        nd5 nd4 nd3 (Fin.ne_of_val_ne (show (3 : Nat) ≠ 5 from by decide))
        (Fin.ne_of_val_ne (show (3 : Nat) ≠ 4 from by decide)) hxLo hxHi
    have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hmSize : mSize.toNat = 128 := rfl
    have hoSize : oSize.toNat = 64 := rfl
    refine hfComposite.accMemUnchanged (by rw [hSpPre]; omega) fun x hx hw => ?_
    unfold inSpan at hx
    exact hw.elim
      (fun hm => by unfold inSpan at hm; rcases hD31 with h | h <;> omega)
      (fun hr => hr.elim
        (fun ho => by unfold inSpan at ho; rcases hD32 with h | h <;> omega)
        (fun ht => h35 (by omega) (by dsimp only [mintSlot]; omega) ht))
  have hSig0 : b.key userSlot ∈ signers := (b.slot_info nd0).2.2.2.2.2.2.2.1.mp h_sig_0
  exact ⟨h7, curIdx, accrued, curDebt, refreshed, sCpi, hAccrue, hRefresh,
    hDebtPost, hDebtLt, hColEq, hPostGen, hPriv, hPostGen.effect.conserves,
    hfComposite, hMintUnch, hSig0⟩

end ModernVerification

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Lending.")

end Examples.Lending

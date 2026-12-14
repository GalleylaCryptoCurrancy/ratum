/-
  Examples.Amm
  Multi-SPL Token & SPL Token-2022 Constant-Product AMM (x * y = k) written in Lean 4
  with kernel-checked constant-product & reserve-safety proofs.

  Supports ANY combination of SPL Token and SPL Token-2022 mints in the same pool
  (e.g., SPL Token A <-> SPL Token-2022 B) via `transfer_checked` CPI + PDA vault signing.

  Pool Account State Layout (120 bytes):
    [0]      initialized : u8
    [1]      bump        : u8   (PDA seed: ["pool", pool_key, bump])
    [2]      decimalsA   : u8
    [3]      decimalsB   : u8
    [4..6]   feeBps      : u16  (max 1000 = 10%)
    [8..40]  vaultA      : Pubkey (32B)
    [40..72] vaultB      : Pubkey (32B)
    [72..80] reserveA    : u64
    [80..88] reserveB    : u64
    [88..96] lpSupply    : u64

  Instructions:
    0 (InitPool)        : [0, bump:u8, decA:u8, decB:u8, feeBps:u16]
      Accounts (3): [pool(W), vaultA, vaultB]
    1 (AddLiquidity)    : [1, amtA:u64, amtB:u64, minLp:u64]
      Accounts (10): [user(S), pool(W), mintA, mintB, vaultA(W), vaultB(W), userA(W), userB(W), tokProgA, tokProgB]
    2 (SwapExactIn)     : [2, dir:u8 (0=A->B,1=B->A), amtIn:u64, minOut:u64]
      Accounts (11): [user(S), pool(W), pdaAuth, mintIn, mintOut, vaultIn(W), vaultOut(W), userIn(W), userOut(W), tokProgIn, tokProgOut]
    3 (RemoveLiquidity) : [3, lpBurn:u64, minA:u64, minB:u64]
      Accounts (11): [user(S), pool(W), pdaAuth, mintA, mintB, vaultA(W), vaultB(W), userA(W), userB(W), tokProgA, tokProgB]
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace Examples.Amm

private abbrev tagPool : UInt32 := 0x6c6f6f70 -- "pool" LE

-- Pool field offsets inside account data
private abbrev offInit     : UInt64 := 0
private abbrev offBump     : UInt64 := 1
private abbrev offDecA     : UInt64 := 2
private abbrev offDecB     : UInt64 := 3
private abbrev offFeeBps   : UInt64 := 4
private abbrev offVaultA   : UInt64 := 8
private abbrev offVaultB   : UInt64 := 40
private abbrev offResA     : UInt64 := 72
private abbrev offResB     : UInt64 := 80
private abbrev offLpSupply : UInt64 := 88
private abbrev poolDataSize : UInt64 := 120

/-- Pure mathematical constant-product swap formula (used in both runtime and formal proofs). -/
def calcSwapOut (resIn resOut amountIn feeBps : Nat) : Nat :=
  let amtAfterFee := (amountIn * (10000 - feeBps)) / 10000
  (amtAfterFee * resOut) / (resIn + amtAfterFee)

@[noinline] private def checkPool (pool : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolDataSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool offInit) == 1) Err.uninitializedAccount

@[noinline] private def handleInitPool (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  let pool := a0
  let vaultA ← AccountView.nextCursor pool
  let vaultB ← AccountView.nextCursor vaultA
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pool) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pool) == poolDataSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 pool offInit) == 0) Err.accountAlreadyInitialized
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr vaultA) (AccountView.keyPtr vaultB))) Err.invalidArgument
  SolanaM.require (ixLen >= 6) Err.invalidInstructionData
  let bump   ← loadU8  ixPtr 1
  let decA   ← loadU8  ixPtr 2
  let decB   ← loadU8  ixPtr 3
  let feeBps ← loadU16 ixPtr 4
  SolanaM.require (feeBps <= 1000) Err.invalidArgument
  zeroWords (AccountView.dataPtr pool) 0 (poolDataSize >>> 3)
  AccountView.writeDataU8  pool offInit 1
  AccountView.writeDataU8  pool offBump bump
  AccountView.writeDataU8  pool offDecA decA
  AccountView.writeDataU8  pool offDecB decB
  storeU16 (AccountView.dataPtr pool) offFeeBps feeBps
  pubkeyCopy (AccountView.dataPtr pool + offVaultA) (AccountView.keyPtr vaultA)
  pubkeyCopy (AccountView.dataPtr pool + offVaultB) (AccountView.keyPtr vaultB)
  AccountView.writeDataU64 pool offResA 0
  AccountView.writeDataU64 pool offResB 0
  AccountView.writeDataU64 pool offLpSupply 0

@[noinline] private def handleAddLiquidity (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 25) Err.invalidInstructionData
  let user     := a0
  let pool     ← AccountView.nextCursor user
  let mintA    ← AccountView.nextCursor pool
  let mintB    ← AccountView.nextCursor mintA
  let vaultA   ← AccountView.nextCursor mintB
  let vaultB   ← AccountView.nextCursor vaultA
  let userA    ← AccountView.nextCursor vaultB
  let userB    ← AccountView.nextCursor userA
  let tokProgA ← AccountView.nextCursor userB
  let tokProgB ← AccountView.nextCursor tokProgA

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkPool pool progId
  checkTokenOr2022Prog tokProgA
  checkTokenOr2022Prog tokProgB
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offVaultA) (AccountView.keyPtr vaultA)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offVaultB) (AccountView.keyPtr vaultB)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userA) (AccountView.keyPtr vaultA))) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userB) (AccountView.keyPtr vaultB))) Err.invalidArgument

  let amtA  ← loadU64 ixPtr 1
  let amtB  ← loadU64 ixPtr 9
  let minLp ← loadU64 ixPtr 17
  SolanaM.require (amtA > 0 && amtB > 0) Err.invalidArgument

  let resA  ← AccountView.readDataU64 pool offResA
  let resB  ← AccountView.readDataU64 pool offResB
  let lpSup ← AccountView.readDataU64 pool offLpSupply

  let lpOut ←
    if lpSup == 0 then
      let prod := amtA * amtB
      pure (isqrt64 prod)
    else
      let lpA ← mulDiv64 amtA lpSup resA
      let lpB ← mulDiv64 amtB lpSup resB
      pure (if lpA <= lpB then lpA else lpB)

  SolanaM.require (lpOut >= minLp && lpOut > 0) Err.invalidArgument

  let decA ← AccountView.readDataU8 pool offDecA
  let decB ← AccountView.readDataU8 pool offDecB

  tokenTransferChecked tokProgA userA mintA vaultA user amtA decA
  tokenTransferChecked tokProgB userB mintB vaultB user amtB decB

  let newResA ← checkedAdd64 resA amtA
  let newResB ← checkedAdd64 resB amtB
  let newLp   ← checkedAdd64 lpSup lpOut
  AccountView.writeDataU64 pool offResA newResA
  AccountView.writeDataU64 pool offResB newResB
  AccountView.writeDataU64 pool offLpSupply newLp

@[noinline] private def handleSwap (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 18) Err.invalidInstructionData
  let user       := a0
  let pool       ← AccountView.nextCursor user
  let pdaAuth    ← AccountView.nextCursor pool
  let mintIn     ← AccountView.nextCursor pdaAuth
  let mintOut    ← AccountView.nextCursor mintIn
  let vaultIn    ← AccountView.nextCursor mintOut
  let vaultOut   ← AccountView.nextCursor vaultIn
  let userIn     ← AccountView.nextCursor vaultOut
  let userOut    ← AccountView.nextCursor userIn
  let tokProgIn  ← AccountView.nextCursor userOut
  let tokProgOut ← AccountView.nextCursor tokProgIn

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkPool pool progId
  checkTokenOr2022Prog tokProgIn
  checkTokenOr2022Prog tokProgOut
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userIn)  (AccountView.keyPtr vaultIn)))  Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userOut) (AccountView.keyPtr vaultOut))) Err.invalidArgument

  let dir    ← loadU8  ixPtr 1
  let amtIn  ← loadU64 ixPtr 2
  let minOut ← loadU64 ixPtr 10
  SolanaM.require (amtIn > 0) Err.invalidArgument

  let resA   ← AccountView.readDataU64 pool offResA
  let resB   ← AccountView.readDataU64 pool offResB
  let feeBps ← loadU16 (AccountView.dataPtr pool) offFeeBps
  let bump   ← AccountView.readDataU8 pool offBump
  let decA   ← AccountView.readDataU8 pool offDecA
  let decB   ← AccountView.readDataU8 pool offDecB

  if dir == 0 then
    SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offVaultA) (AccountView.keyPtr vaultIn)) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offVaultB) (AccountView.keyPtr vaultOut)) Err.invalidAccountData
    SolanaM.require (resA > 0 && resB > 0) Err.insufficientFunds
    let amtAfterFee ← mulDiv64 amtIn (10000 - feeBps.toUInt64) 10000
    let denom ← checkedAdd64 resA amtAfterFee
    let amtOut ← mulDiv64 amtAfterFee resB denom
    SolanaM.require (amtOut >= minOut && amtOut > 0 && amtOut < resB) Err.invalidArgument
    tokenTransferChecked tokProgIn userIn mintIn vaultIn user amtIn decA
    tokenTransferCheckedSigned tokProgOut vaultOut mintOut userOut pdaAuth amtOut decB tagPool (AccountView.keyPtr pool) bump
    let newResA ← checkedAdd64 resA amtIn
    let newResB := resB - amtOut
    AccountView.writeDataU64 pool offResA newResA
    AccountView.writeDataU64 pool offResB newResB
  else
    SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offVaultB) (AccountView.keyPtr vaultIn)) Err.invalidAccountData
    SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offVaultA) (AccountView.keyPtr vaultOut)) Err.invalidAccountData
    SolanaM.require (resA > 0 && resB > 0) Err.insufficientFunds
    let amtAfterFee ← mulDiv64 amtIn (10000 - feeBps.toUInt64) 10000
    let denom ← checkedAdd64 resB amtAfterFee
    let amtOut ← mulDiv64 amtAfterFee resA denom
    SolanaM.require (amtOut >= minOut && amtOut > 0 && amtOut < resA) Err.invalidArgument
    tokenTransferChecked tokProgIn userIn mintIn vaultIn user amtIn decB
    tokenTransferCheckedSigned tokProgOut vaultOut mintOut userOut pdaAuth amtOut decA tagPool (AccountView.keyPtr pool) bump
    let newResB ← checkedAdd64 resB amtIn
    let newResA := resA - amtOut
    AccountView.writeDataU64 pool offResA newResA
    AccountView.writeDataU64 pool offResB newResB

@[noinline] private def handleRemoveLiquidity (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 25) Err.invalidInstructionData
  let user     := a0
  let pool     ← AccountView.nextCursor user
  let pdaAuth  ← AccountView.nextCursor pool
  let mintA    ← AccountView.nextCursor pdaAuth
  let mintB    ← AccountView.nextCursor mintA
  let vaultA   ← AccountView.nextCursor mintB
  let vaultB   ← AccountView.nextCursor vaultA
  let userA    ← AccountView.nextCursor vaultB
  let userB    ← AccountView.nextCursor userA
  let tokProgA ← AccountView.nextCursor userB
  let tokProgB ← AccountView.nextCursor tokProgA

  SolanaM.require (← AccountView.isSigner user) Err.missingRequiredSignature
  checkPool pool progId
  checkTokenOr2022Prog tokProgA
  checkTokenOr2022Prog tokProgB
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offVaultA) (AccountView.keyPtr vaultA)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pool + offVaultB) (AccountView.keyPtr vaultB)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userA) (AccountView.keyPtr vaultA))) Err.invalidArgument
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userB) (AccountView.keyPtr vaultB))) Err.invalidArgument

  let lpBurn ← loadU64 ixPtr 1
  let minA   ← loadU64 ixPtr 9
  let minB   ← loadU64 ixPtr 17
  let lpSup  ← AccountView.readDataU64 pool offLpSupply
  SolanaM.require (lpBurn > 0 && lpBurn <= lpSup) Err.invalidArgument

  let resA ← AccountView.readDataU64 pool offResA
  let resB ← AccountView.readDataU64 pool offResB
  let outA ← mulDiv64 lpBurn resA lpSup
  let outB ← mulDiv64 lpBurn resB lpSup
  SolanaM.require (outA >= minA && outB >= minB) Err.invalidArgument

  let bump ← AccountView.readDataU8 pool offBump
  let decA ← AccountView.readDataU8 pool offDecA
  let decB ← AccountView.readDataU8 pool offDecB

  tokenTransferCheckedSigned tokProgA vaultA mintA userA pdaAuth outA decA tagPool (AccountView.keyPtr pool) bump
  tokenTransferCheckedSigned tokProgB vaultB mintB userB pdaAuth outB decB tagPool (AccountView.keyPtr pool) bump

  AccountView.writeDataU64 pool offResA (resA - outA)
  AccountView.writeDataU64 pool offResB (resB - outB)
  AccountView.writeDataU64 pool offLpSupply (lpSup - lpBurn)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleInitPool a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 10) Err.notEnoughAccountKeys
    handleAddLiquidity a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 11) Err.notEnoughAccountKeys
    handleSwap a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 11) Err.notEnoughAccountKeys
    handleRemoveLiquidity a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification Theorems (Kernel-Checked, 0 `sorry`) -/

/-- Formal theorem: Constant-product invariant preservation (`k' >= k`)!
    For any positive reserves `x, y`, input `dx`, and fee `feeBps <= 10000`,
    executing a swap NEVER decreases the invariant `k = x * y`. -/
theorem amm_swap_preserves_k (x y dx feeBps : Nat) (hfee : feeBps ≤ 10000) :
    let out := calcSwapOut x y dx feeBps
    (x + dx) * (y - out) ≥ x * y := by
  dsimp only [calcSwapOut]
  let dxFee := (dx * (10000 - feeBps)) / 10000
  change (x + dx) * (y - (dxFee * y) / (x + dxFee)) ≥ x * y
  have hdx : dxFee ≤ dx := by
    have h1 : dx * (10000 - feeBps) ≤ dx * 10000 := Nat.mul_le_mul_left dx (by omega)
    exact Nat.div_le_of_le_mul (by omega)
  by_cases hz : x + dxFee = 0
  · have hx0 : x = 0 := by omega
    simp [hx0]
  · have hpos : 0 < x + dxFee := Nat.pos_of_ne_zero hz
    let out := (dxFee * y) / (x + dxFee)
    change (x + dx) * (y - out) ≥ x * y
    have hmul : out * (x + dxFee) ≤ dxFee * y := Nat.div_mul_le_self (dxFee * y) (x + dxFee)
    have hstep1 : (x + dxFee) * (y - out) ≥ x * y := by
      rw [Nat.mul_sub_left_distrib]
      have hsub : (x + dxFee) * out ≤ dxFee * y := by simpa [Nat.mul_comm] using hmul
      have hexp : (x + dxFee) * y = x * y + dxFee * y := Nat.add_mul x dxFee y
      omega
    have hstep2 : (x + dxFee) * (y - out) ≤ (x + dx) * (y - out) :=
      Nat.mul_le_mul_right (y - out) (by omega)
    omega

/-- Formal theorem: Reserve safety — a swap NEVER drains a positive pool reserve to zero (`out < y`). -/
theorem amm_swap_never_drains_reserve (x y dx feeBps : Nat) (hx : x > 0) (hy : y > 0) :
    calcSwapOut x y dx feeBps < y := by
  dsimp only [calcSwapOut]
  let dxFee := (dx * (10000 - feeBps)) / 10000
  change (dxFee * y) / (x + dxFee) < y
  have hpos : 0 < x + dxFee := by omega
  apply (Nat.div_lt_iff_lt_mul hpos).mpr
  have : dxFee * y < (x + dxFee) * y := by
    rw [Nat.add_mul]
    have : 0 < x * y := Nat.mul_pos hx hy
    omega
  simpa [Nat.mul_comm] using this

section FormalVerification

open LeanSVM.Verify LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.SplTransferAuto (SplTransferPostGen SplTransferPrivileges
  SplSignedPrivileges TransferGeometry SplTransferEffect
  spl_transfer_checked_postgen_spec spl_transfer_checked_signed_postgen_spec)

private theorem dataWord (account : AccountView) (offset : UInt64) :
    account + (ABI.accDataOffset + offset) = AccountView.dataPtr account + offset :=
  (UInt64.add_assoc ..).symm

private theorem step_loadU8_of_eq {p o : UInt64} {s : SvmState} :
    loadU8 p o s = .ok (s.readU8 (p + o)) s := rfl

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

/-- Helper frame for `handleInitPool` write phase (`zeroWords` + 10 field writes) composed with
    `AccountFrameAuto.svm_step_compose => h`. -/
private theorem initPool_write_frame {pool vaultA vaultB : Ptr} {bump decA decB : UInt8}
    {feeBps : UInt16} {s t : SvmState} (hValid : SpanValid pool poolDataSize)
    (hVA : SpanValid vaultA 32) (hVB : SpanValid vaultB 32)
    (hdA : spansDisjoint pool poolDataSize vaultA 32)
    (hdB : spansDisjoint pool poolDataSize vaultB 32)
    (h : (do
      zeroWords pool 0 (poolDataSize >>> 3)
      rawStoreU8 (pool + offInit) 1
      rawStoreU8 (pool + offBump) bump
      rawStoreU8 (pool + offDecA) decA
      rawStoreU8 (pool + offDecB) decB
      storeU16 pool offFeeBps feeBps
      pubkeyCopy (pool + offVaultA) vaultA
      pubkeyCopy (pool + offVaultB) vaultB
      rawStoreU64 (pool + offResA) 0
      rawStoreU64 (pool + offResB) 0
      rawStoreU64 (pool + offLpSupply) 0) s = .ok () t) :
    StepFrame (WallOf [(pool, poolDataSize)]) 0 s t ∧
    t.readU8 (pool + offInit) = 1 ∧
    readPubkey t (pool + offVaultA) = readPubkey s vaultA ∧
    readPubkey t (pool + offVaultB) = readPubkey s vaultB ∧
    t.readU64 (pool + offResA) = 0 ∧
    t.readU64 (pool + offResB) = 0 ∧
    t.readU64 (pool + offLpSupply) = 0 := by
  svm_symexec h 1 with hZero hZeroS
  rw [u64_add_0] at hZero
  have hZ : StepFrame (WallOf [(pool, poolDataSize)]) 0 s s₁ :=
    (StepFrame.of_symexec hZero hZeroS).weaken (by svm_wall_sub)
  have hVA1 : readPubkey s₁ vaultA = readPubkey s vaultA := by svm_frame_close
  have hVB1 : readPubkey s₁ vaultB = readPubkey s vaultB := by svm_frame_close
  have hPoolLen : poolDataSize.toNat = 120 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hFit := hValid.2
  have hAOff : spansDisjoint (pool + offVaultA) 32 vaultA 32 := by
    have h1 : (pool + offVaultA).toNat = pool.toNat + 8 :=
      u64_add_toNat_noWrap (by change pool.toNat + 8 < _; omega)
    unfold spansDisjoint at hdA ⊢; omega
  have hBOff : spansDisjoint (pool + offVaultB) 32 vaultB 32 := by
    have h1 : (pool + offVaultB).toNat = pool.toNat + 40 :=
      u64_add_toNat_noWrap (by change pool.toNat + 40 < _; omega)
    unfold spansDisjoint at hdB ⊢; omega
  have hVBOff : spansDisjoint (pool + offVaultA) 32 vaultB 32 := by
    have h1 : (pool + offVaultA).toNat = pool.toNat + 8 :=
      u64_add_toNat_noWrap (by change pool.toNat + 8 < _; omega)
    unfold spansDisjoint at hdB ⊢; omega
  svm_symexec h with hFields hFieldsS
  have hF : StepFrame (WallOf [(pool, poolDataSize)]) 0 s₁ t :=
    (StepFrame.of_symexec hFields hFieldsS).weaken (by svm_wall_sub)
  svm_step_compose [hZ, hF] => hComp
  refine ⟨hComp.weaken (by svm_wall_sub), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · svm_frame_close
  · have : readPubkey t (pool + offVaultA) = readPubkey s₁ vaultA := by svm_frame_close
    exact this.trans hVA1
  · have : readPubkey t (pool + offVaultB) = readPubkey s₁ vaultB := by svm_frame_close
    exact this.trans hVB1
  · svm_frame_close
  · svm_frame_close
  · svm_frame_close

/-- End-to-end `InitPool` verification over `executeChainTxn` and `Amm.entrypoint`:
    showcases `svm_peel_prefix`, `AccountFrameAuto` (`StepFrame` + `svm_step_compose => h` +
    `DisjointSpans`), and `TxCommitAuto` (`ChainWireEnv` + `svm_commit_wire`). -/
theorem entrypoint_initPool_commit_wire
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 0)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c')
    (changed : c' ≠ c) :
    let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
    ∃ hLen : 3 ≤ metas.length,
      let poolSlot : Fin metas.length := ⟨0, by omega⟩
      let vaultASlot : Fin metas.length := ⟨1, by omega⟩
      let vaultBSlot : Fin metas.length := ⟨2, by omega⟩
      let poolAcct := c'.acctOrEmpty (b.key poolSlot)
      c'.accts (b.key poolSlot) = some poolAcct ∧
      byteArrayRead poolAcct.data 0 = 1 ∧
      byteArrayReadPubkey poolAcct.data 8 = b.key vaultASlot ∧
      byteArrayReadPubkey poolAcct.data 40 = b.key vaultBSlot ∧
      byteArrayReadU64 poolAcct.data 72 = 0 ∧
      byteArrayReadU64 poolAcct.data 80 = 0 ∧
      byteArrayReadU64 poolAcct.data 88 = 0 ∧
      poolAcct.lamports = (b.acct poolSlot).lamports ∧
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
  unfold handleInitPool at hBranch
  svm_peel_prefix hBranch with b
  have h3 : 3 ≤ metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  let poolSlot : Fin metas.length := ⟨0, by omega⟩
  let vaultASlot : Fin metas.length := ⟨1, by omega⟩
  let vaultBSlot : Fin metas.length := ⟨2, by omega⟩
  have ndP : b.nonDup poolSlot = true := rfl
  have ndA : b.nonDup vaultASlot = true := rfl
  have ndB : b.nonDup vaultBSlot = true := rfl
  have wrP : metaIsWritable metas (b.key poolSlot) = true :=
    (b.slot_info ndP).2.2.2.2.2.2.2.2.1.mp h_wr_0
  have szP : (b.acct poolSlot).data.size = poolDataSize.toNat := by
    have hNW0 := (b.slot_info ndP).2.1
    have hDL := (b.slot_info ndP).2.2.2.2.2.2.1
    change b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 0 + ABI.accDataLenOffset) = _ at hDL
    rw [h_len_0] at hDL
    have hNat := congrArg UInt64.toNat hDL
    have h120 : poolDataSize.toNat = 120 := rfl
    have hLt : (b.acct poolSlot).data.size < 2 ^ 64 := by
      dsimp only [poolSlot] at hNW0 ⊢
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hNat
    omega
  have fitP : poolDataSize.toNat ≤ (wire.slots.acct poolSlot).data.size := Nat.le_of_eq szP.symm
  have hvP : SpanValid (b.dataPtr 0) poolDataSize := by
    have hSV := (b.slot_spanValid ndP).1
    dsimp only [poolSlot] at szP hSV
    rw [szP] at hSV
    exact hSV
  have hvA : SpanValid (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    have hSV := (b.slot_spanValid ndA).1
    have hNW := b.slot_info ndA
    dsimp only [vaultASlot] at hNW hSV
    have hKP : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : (32 : UInt64).toNat = 32 := rfl
    exact ⟨by omega, by omega⟩
  have hvB : SpanValid (AccountView.keyPtr (b.slotPtr 2)) 32 := by
    have hSV := (b.slot_spanValid ndB).1
    have hNW := b.slot_info ndB
    dsimp only [vaultBSlot] at hNW hSV
    have hKP : (AccountView.keyPtr (b.slotPtr 2)).toNat = (b.slotPtr 2).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 2) (by omega)
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have : (32 : UInt64).toNat = 32 := rfl
    exact ⟨by omega, by omega⟩
  have hdA : spansDisjoint (b.dataPtr 0) poolDataSize (AccountView.keyPtr (b.slotPtr 1)) 32 := by
    have hDisj := TxCommitFrame.slotDisjoint (b := b) (i := poolSlot) (j := vaultASlot)
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 from by decide)) ndP ndA
    have hNW0 := b.slot_info ndP
    have hNW1 := b.slot_info ndA
    dsimp only [TxCommitFrame.SlotDisjoint, poolSlot, vaultASlot] at hDisj hNW0 hNW1 szP
    have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    have hKP1 : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have : (32 : UInt64).toNat = 32 := rfl
    have : poolDataSize.toNat = 120 := rfl
    unfold spansDisjoint
    rcases hDisj with h | h <;> omega
  have hdB : spansDisjoint (b.dataPtr 0) poolDataSize (AccountView.keyPtr (b.slotPtr 2)) 32 := by
    have hDisj := TxCommitFrame.slotDisjoint (b := b) (i := poolSlot) (j := vaultBSlot)
      (Fin.ne_of_val_ne (show (0 : Nat) ≠ 2 from by decide)) ndP ndB
    have hNW0 := b.slot_info ndP
    have hNW2 := b.slot_info ndB
    dsimp only [TxCommitFrame.SlotDisjoint, poolSlot, vaultBSlot] at hDisj hNW0 hNW2 szP
    have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    have hKP2 : (AccountView.keyPtr (b.slotPtr 2)).toNat = (b.slotPtr 2).toNat + 8 :=
      keyPtr_toNat_of_lt (a := b.slotPtr 2) (by omega)
    have : (32 : UInt64).toNat = 32 := rfl
    have : poolDataSize.toNat = 120 := rfl
    unfold spansDisjoint
    rcases hDisj with h | h <;> omega
  svm_symexec hBranch 10
  simp only [AccountView.writeDataU8, AccountView.writeDataU64, dataWord] at hBranch
  obtain ⟨hFrame, hInit, hVA, hVB, hRA, hRB, hLS⟩ :=
    initPool_write_frame hvP hvA hvB hdA hdB hBranch
  have frame : StepFrame (b.inDirtyDataSlots [0]) 0 b.sPre wire.post := by
    refine hFrame.weaken fun x hx => hx.elim (fun hx => ?_) False.elim
    exact inDirtyDataSlots_of_field b (i := poolSlot) (by simp [poolSlot]) ndP (off := 0)
      (size := poolDataSize) (by simpa only [UInt64.toNat_zero, Nat.zero_add] using fitP) x
      (by simpa only [u64_add_0] using hx)
  have hVAKey : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = b.key vaultASlot :=
    (b.slot_info ndA).2.2.2.1
  have hVBKey : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = b.key vaultBSlot :=
    (b.slot_info ndB).2.2.2.1
  rw [hVAKey] at hVA
  rw [hVBKey] at hVB
  change wire.post.readU8 (b.dataPtr 0 + 0) = 1 at hInit
  change readPubkey wire.post (b.dataPtr 0 + 8) = b.key vaultASlot at hVA
  change readPubkey wire.post (b.dataPtr 0 + 40) = b.key vaultBSlot at hVB
  change wire.post.readU64 (b.dataPtr 0 + 72) = 0 at hRA
  change wire.post.readU64 (b.dataPtr 0 + 80) = 0 at hRB
  change wire.post.readU64 (b.dataPtr 0 + 88) = 0 at hLS
  have h120 : poolDataSize.toNat = 120 := rfl
  have fit0 : 0 < (wire.slots.acct poolSlot).data.size := by omega
  have fit8 : 8 + 32 ≤ (wire.slots.acct poolSlot).data.size := by omega
  have fit40 : 40 + 32 ≤ (wire.slots.acct poolSlot).data.size := by omega
  have fit72 : 72 + 8 ≤ (wire.slots.acct poolSlot).data.size := by omega
  have fit80 : 80 + 8 ≤ (wire.slots.acct poolSlot).data.size := by omega
  have fit88 : 88 + 8 ≤ (wire.slots.acct poolSlot).data.size := by omega
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c'.accts (b.key poolSlot) = some (c'.acctOrEmpty (b.key poolSlot))
    svm_commit_wire with wire
  · change byteArrayRead (c'.acctOrEmpty (b.key poolSlot)).data 0 = 1
    svm_commit_wire with wire
  · change byteArrayReadPubkey (c'.acctOrEmpty (b.key poolSlot)).data 8 = b.key vaultASlot
    svm_commit_wire with wire
  · change byteArrayReadPubkey (c'.acctOrEmpty (b.key poolSlot)).data 40 = b.key vaultBSlot
    svm_commit_wire with wire
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key poolSlot)).data 72 = 0
    svm_commit_wire with wire
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key poolSlot)).data 80 = 0
    svm_commit_wire with wire
  · change byteArrayReadU64 (c'.acctOrEmpty (b.key poolSlot)).data 88 = 0
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (b.key poolSlot)).lamports = (b.acct poolSlot).lamports
    svm_commit_wire with wire
  · intro key clean notNew
    svm_commit_wire with wire

private theorem cpiPolicy_default (progId : Pubkey) :
    CpiPolicyAgave progId defaultCpiHandler :=
  cpiPolicy_implies_cpiPolicyAgave (defaultCpiHandler_satisfies_cpiPolicy progId)

private theorem transferWrites_avoids_other_slot {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) {iSrc iDst j : Fin n}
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
  exact transferWrites_avoids_other_slot b hNdS hNdD hNdJ hNeS hNeD hxLo hxHi

private theorem transferGeometry_of_slot_agree {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) {s : SvmState}
    {iTok iSrc iMint iDst iAuth : Fin n}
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

/-- End-to-end `SwapExactIn` (`dir = 0`, A → B) verification over `Amm.entrypoint`:
    showcases `svm_peel_prefix` (11 accounts), `SplTransferAuto` v2 (`SplTransferPostGen` +
    `SplTransferEffect.conserves` + `SplTransferPrivileges` + `SplSignedPrivileges`),
    `AccountFrameAuto` (`StepFrame` + `svm_step_compose => h`), constant-product reserve
    preservation (`amm_swap_preserves_k`), and clean-account immutability. -/
theorem entrypoint_swap_dir0_spl_v2
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (nodup : (metas.map TxAccMeta.key).Nodup)
    (hIx2 : 2 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2) (hDir : byteArrayRead ix 1 = 0)
    (hFeeLe : 1 < metas.length →
      ((TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre.readU16
        ((TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).dataPtr 1 +
          offFeeBps)).toNat ≤ 10000)
    (hTokIn : ∀ h9 : 9 < metas.length,
      (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).key ⟨9, h9⟩ =
        splTokenProgId)
    (hTokOut : ∀ h10 : 10 < metas.length,
      (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).key ⟨10, h10⟩ =
        splTokenProgId)
    (run : entrypoint ACC_MEM_LO
      (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () t) :
    let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
    ∃ h11 : 11 ≤ metas.length,
      let userSlot : Fin metas.length := ⟨0, by omega⟩
      let poolSlot : Fin metas.length := ⟨1, by omega⟩
      let pdaSlot : Fin metas.length := ⟨2, by omega⟩
      let resA0 := b.sPre.readU64 (b.dataPtr 1 + offResA)
      let resB0 := b.sPre.readU64 (b.dataPtr 1 + offResB)
      let resA1 := t.readU64 (b.dataPtr 1 + offResA)
      let resB1 := t.readU64 (b.dataPtr 1 + offResB)
      let amtIn := b.sPre.readU64 (b.ixSlice.ptr + 2)
      let amtOut := resB0 - resB1
      resA1 = resA0 + amtIn ∧
      amtOut < resB0 ∧
      resA1.toNat * resB1.toNat ≥ resA0.toNat * resB0.toNat ∧
      (∃ sMid1 sCpi1 sCpi2,
        SplTransferPostGen sMid1 sCpi1 (b.slotPtr 7) (b.slotPtr 3) (b.slotPtr 5)
          (b.slotPtr 0) amtIn ∧
        SplTransferPrivileges sMid1 (b.slotPtr 7) (b.slotPtr 5) (b.slotPtr 0) ∧
        (splBalance sCpi1 (b.slotPtr 7)).toNat + (splBalance sCpi1 (b.slotPtr 5)).toNat =
          (splBalance sMid1 (b.slotPtr 7)).toNat + (splBalance sMid1 (b.slotPtr 5)).toNat ∧
        SplTransferPostGen sCpi1 sCpi2 (b.slotPtr 6) (b.slotPtr 4) (b.slotPtr 8)
          (b.slotPtr 2) amtOut ∧
        SplSignedPrivileges sCpi1 (b.slotPtr 6) (b.slotPtr 8) (b.slotPtr 2)
          tagPool (AccountView.keyPtr (b.slotPtr 1)) (b.sPre.readU8 (b.dataPtr 1 + offBump)) ∧
        (splBalance sCpi2 (b.slotPtr 6)).toNat + (splBalance sCpi2 (b.slotPtr 8)).toNat =
          (splBalance sCpi1 (b.slotPtr 6)).toNat + (splBalance sCpi1 (b.slotPtr 8)).toNat ∧
        StepFrame (fun x =>
          AgaveAuto.transferWrites (b.slotPtr 7) (b.slotPtr 5) x ∨
          AgaveAuto.transferWrites (b.slotPtr 6) (b.slotPtr 8) x ∨
          inSpan (b.dataPtr 1) poolDataSize x) 840 b.sPre t ∧
        t.readU64 (b.dataPtr 1 + offLpSupply) = b.sPre.readU64 (b.dataPtr 1 + offLpSupply) ∧
        AccMemUnchanged b.sPre t (b.slotPtr 3) 88 ∧
        b.key userSlot ∈ signers ∧
        (b.key pdaSlot ∉ signers →
          pdaDerive (pda3SeedsBytes tagPool (b.key poolSlot)
            (b.sPre.readU8 (b.dataPtr 1 + offBump))) (pubkeyToBytes progId) =
            pubkeyToBytes (b.key pdaSlot))) := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  svm_peel_prefix run with b
  have hOpByte : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = 2 := by
    have hB := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
    simpa only [TxSlotBundle.sPre, TxSlotBundle.specs,
      show (0 : UInt64) = UInt64.ofNat 0 from rfl, hOp] using hB
  have hDirByte : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = 0 := by
    have hB := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 1 (by omega)
    simpa only [TxSlotBundle.sPre, TxSlotBundle.specs,
      show (1 : UInt64) = UInt64.ofNat 1 from rfl, hDir] using hB
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  rw [hOpByte] at hBranch
  simp only [show ((2 : UInt8) == 0) = false from rfl,
    show ((2 : UInt8) == 1) = false from rfl,
    show ((2 : UInt8) == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b hBranch
  unfold handleSwap at hBranch
  svm_peel_prefix hBranch with b
  have h11 : 11 ≤ metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  let userSlot : Fin metas.length := ⟨0, by omega⟩
  let poolSlot : Fin metas.length := ⟨1, by omega⟩
  let pdaSlot : Fin metas.length := ⟨2, by omega⟩
  let mintInSlot : Fin metas.length := ⟨3, by omega⟩
  let mintOutSlot : Fin metas.length := ⟨4, by omega⟩
  let vaultInSlot : Fin metas.length := ⟨5, by omega⟩
  let vaultOutSlot : Fin metas.length := ⟨6, by omega⟩
  let userInSlot : Fin metas.length := ⟨7, by omega⟩
  let userOutSlot : Fin metas.length := ⟨8, by omega⟩
  let tokInSlot : Fin metas.length := ⟨9, by omega⟩
  let tokOutSlot : Fin metas.length := ⟨10, by omega⟩
  have nd0 : b.nonDup userSlot = true := rfl
  have nd1 : b.nonDup poolSlot = true := rfl
  have nd2 : b.nonDup pdaSlot = true := rfl
  have nd3 : b.nonDup mintInSlot = true := rfl
  have nd4 : b.nonDup mintOutSlot = true := rfl
  have nd5 : b.nonDup vaultInSlot = true := rfl
  have nd6 : b.nonDup vaultOutSlot = true := rfl
  have nd7 : b.nonDup userInSlot = true := rfl
  have nd8 : b.nonDup userOutSlot = true := rfl
  have nd9 : b.nonDup tokInSlot = true := rfl
  have nd10 : b.nonDup tokOutSlot = true := rfl
  have hStack0 : MathSpecs.StackRoom b.sPre 850 := by
    have hEq : b.sPre.stackSp = STACK_MEM_HI := rfl
    have hHi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    exact ⟨by rw [hEq, hHi]; omega, StepFrame.sPre_stackHi⟩
  have hRoom8 : 8 ≤ b.sPre.stackSp.toNat := by
    have h := hStack0.1; omega
  unfold checkPool at hBranch
  svm_symexec hBranch 26
  have hDirEq : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = 0 := hDirByte
  simp only [hDirEq, beq_self_eq_true, ↓reduceIte] at hBranch
  svm_symexec hBranch 10
  obtain ⟨amtAfterFee, s₁, hMul1, _, hAmtAfterFee, hSym1, hStk1, hBranch⟩ :=
    SymExec.step_mulDiv64 hRoom8 hBranch
  have hS1Room : MathSpecs.StackRoom s₁ 834 :=
    (StepFrame.of_symexec hSym1 hStk1).room_of_le hStack0 (by omega)
  have hRoom8' : 8 ≤ s₁.stackSp.toNat := by have := hS1Room.1; omega
  svm_symexec hBranch 1
  obtain ⟨amtOut, s₂, hMul2, _, hAmtOut, hSym2, hStk2, hBranch⟩ :=
    SymExec.step_mulDiv64 hRoom8' hBranch
  svm_symexec hBranch 1
  have hMidRoom : MathSpecs.StackRoom s₂ 376 :=
    (StepFrame.of_symexec hSym2 hStk2).room_of_le hS1Room (by omega)
  have hMidRoomAll : MathSpecs.StackRoom s₂ 825 :=
    (StepFrame.of_symexec hSym2 hStk2).room_of_le hS1Room (by omega)
  have hFramePre : StepFrame (fun _ : Ptr => False) 16 b.sPre s₂ := by
    have hf1 : StepFrame (fun _ : Ptr => False) 8 b.sPre s₁ := StepFrame.of_symexec hSym1 hStk1
    have hf2 : StepFrame (fun _ : Ptr => False) 8 s₁ s₂ := StepFrame.of_symexec hSym2 hStk2
    svm_step_compose [hf1, hf2] => hf
    exact hf.weaken (by intro x hx; rcases hx with h | h <;> exact h)
  have hPreCaller : s₂.callerProgramId = pubkeyToBytes progId := by
    have hc1 := SvmMetaPres.callerProgramId (SvmMetaPres.md _ _ _) hMul1
    have hc2 := SvmMetaPres.callerProgramId (SvmMetaPres.md _ _ _) hMul2
    exact hc2.trans (hc1.trans rfl)
  have hPreHand : s₂.cpiHandler = defaultCpiHandler := by
    have hc1 := SvmMetaPres.cpiHandler (SvmMetaPres.md _ _ _) hMul1
    have hc2 := SvmMetaPres.cpiHandler (SvmMetaPres.md _ _ _) hMul2
    exact hc2.trans (hc1.trans rfl)
  have hPreMem : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = b.sPre.mem x := by
    intro x hx
    have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hSp : b.sPre.stackSp = STACK_MEM_HI := rfl
    exact hFramePre.mem x (fun hor => hor.elim (fun hl => by rw [hSp] at hl; omega) False.elim)
  have hGeo1 : TransferGeometry s₂ (b.slotPtr 9) (b.slotPtr 7) (b.slotPtr 3)
      (b.slotPtr 5) (b.slotPtr 0) := by
    refine transferGeometry_of_slot_agree b nd9 nd7 nd3 nd5 nd0 (hTokIn (by omega))
      (fun x _ _ => hPreMem x (by have := (b.slot_info nd9).1; omega))
      (fun x _ _ => hPreMem x (by have := (b.slot_info nd7).1; omega))
      (fun x _ _ => hPreMem x (by have := (b.slot_info nd5).1; omega))
  have hDisj75 : spansDisjoint (b.slotPtr 7) 253 (b.slotPtr 5) 253 := by
    have hD := TxCommitFrame.slotDisjoint (b := b) (i := userInSlot) (j := vaultInSlot)
      (Fin.ne_of_val_ne (show (7 : Nat) ≠ 5 from by decide)) nd7 nd5
    unfold TxCommitFrame.SlotDisjoint at hD
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint; dsimp only [userInSlot, vaultInSlot] at hD
    rcases hD with h | h <;> omega
  obtain ⟨⟨⟩, sCpi1, hCpi1Run, hTail⟩ := (bind_ok_iff ..).mp hBranch
  have hPol2 : CpiPolicyAgave (bytesToPubkey s₂.callerProgramId) s₂.cpiHandler := by
    rw [hPreCaller, hPreHand, bytesToPubkey_pubkeyToBytes]
    exact cpiPolicy_default progId
  obtain ⟨postIn, symIn, privIn, spIn, _, handIn, callerIn⟩ :=
    spl_transfer_checked_postgen_spec hPol2 hMidRoom hGeo1 (fun _ => hDisj75) hCpi1Run
  have hStepIn : StepFrame (AgaveAuto.transferWrites (b.slotPtr 7) (b.slotPtr 5)) 376 s₂ sCpi1 := by
    have hSp : sCpi1.stackSp.toNat = s₂.stackSp.toNat - 376 := by
      have h376 : (376 : UInt64).toNat = 376 := rfl
      rw [spIn, u64_sub_toNat_noWrap (by have := hMidRoom.1; omega), h376]
    exact StepFrame.of_symexec symIn ⟨by omega, symIn.spLe⟩
  have hCpi1Room : MathSpecs.StackRoom sCpi1 449 :=
    hStepIn.room_of_le hMidRoomAll (by omega)
  have hPolCpi1 : CpiPolicyAgave (bytesToPubkey sCpi1.callerProgramId) sCpi1.cpiHandler := by
    rw [callerIn, handIn, hPreCaller, hPreHand, bytesToPubkey_pubkeyToBytes]
    exact cpiPolicy_default progId
  have hAgreeCpi1 (j : Fin metas.length) (hj : j ≠ userInSlot ∧ j ≠ vaultInSlot)
      (hNdJ : b.nonDup j = true) :
      ∀ x, (b.slotPtr j.val).toNat ≤ x.toNat → x.toNat < (b.slotPtr j.val).toNat + 88 →
        sCpi1.mem x = b.sPre.mem x := by
    intro x hx1 hx2
    have hEq := slot_unchanged_of_transfer b userInSlot vaultInSlot j
      symIn hMidRoom.2 nd7 nd5 hNdJ hj.1 hj.2 x hx1 (by omega)
    exact hEq.trans (hPreMem x (by have := (b.slot_info hNdJ).1; omega))
  have hGeo2 : TransferGeometry sCpi1 (b.slotPtr 10) (b.slotPtr 6) (b.slotPtr 4)
      (b.slotPtr 8) (b.slotPtr 2) := by
    refine transferGeometry_of_slot_agree b nd10 nd6 nd4 nd8 nd2 (hTokOut (by omega))
      (hAgreeCpi1 tokOutSlot ⟨Fin.ne_of_val_ne (show (10 : Nat) ≠ 7 from by decide),
        Fin.ne_of_val_ne (show (10 : Nat) ≠ 5 from by decide)⟩ nd10)
      (hAgreeCpi1 vaultOutSlot ⟨Fin.ne_of_val_ne (show (6 : Nat) ≠ 7 from by decide),
        Fin.ne_of_val_ne (show (6 : Nat) ≠ 5 from by decide)⟩ nd6)
      (hAgreeCpi1 userOutSlot ⟨Fin.ne_of_val_ne (show (8 : Nat) ≠ 7 from by decide),
        Fin.ne_of_val_ne (show (8 : Nat) ≠ 5 from by decide)⟩ nd8)
  have hDisj68 : spansDisjoint (b.slotPtr 6) 253 (b.slotPtr 8) 253 := by
    have hD := TxCommitFrame.slotDisjoint (b := b) (i := vaultOutSlot) (j := userOutSlot)
      (Fin.ne_of_val_ne (show (6 : Nat) ≠ 8 from by decide)) nd6 nd8
    unfold TxCommitFrame.SlotDisjoint at hD
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint; dsimp only [vaultOutSlot, userOutSlot] at hD
    rcases hD with h | h <;> omega
  have hSeedLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 1)).toNat := by
    have h1 := b.slot_info nd1
    dsimp only [poolSlot] at h1
    have hKP := keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    omega
  have hSeedEnd : (AccountView.keyPtr (b.slotPtr 1)).toNat + 32 < 2 ^ 64 := by
    have h1 := b.slot_info nd1
    dsimp only [poolSlot] at h1
    have hKP := keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    omega
  obtain ⟨⟨⟩, sCpi2, hCpi2Run, hTail⟩ := (bind_ok_iff ..).mp hTail
  obtain ⟨postOut, symOut, privOut, spOut, _, _, _⟩ :=
    spl_transfer_checked_signed_postgen_spec hPolCpi1 hCpi1Room hGeo2 hSeedLo hSeedEnd
      (fun _ => hDisj68) hCpi2Run
  have hDP1Def : AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1) = b.dataPtr 1 := rfl
  have hBumpEq : b.sPre.readU8 (accPtr ACC_MEM_LO b.specs 1 + (ABI.accDataOffset + offBump)) =
      b.sPre.readU8 (b.dataPtr 1 + offBump) := by
    rw [dataWord, hDP1Def]
  rw [hBumpEq] at privOut
  have hStepOut : StepFrame (AgaveAuto.transferWrites (b.slotPtr 6) (b.slotPtr 8)) 448 sCpi1 sCpi2 := by
    have hSp : sCpi2.stackSp.toNat = sCpi1.stackSp.toNat - 448 := by
      have h448 : (448 : UInt64).toNat = 448 := rfl
      rw [spOut, u64_sub_toNat_noWrap (by have := hCpi1Room.1; omega), h448]
    exact StepFrame.of_symexec symOut ⟨by omega, symOut.spLe⟩
  simp only [AccountView.writeDataU64, dataWord, hDP1Def] at hTail
  svm_symexec hTail with hTailF hTailS
  have hPoolSz : (b.acct poolSlot).data.size = poolDataSize.toNat := by
    have hNW1 := (b.slot_info nd1).2.1
    have hDL := (b.slot_info nd1).2.2.2.2.2.2.1
    have hEqLen : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = poolDataSize := by assumption
    dsimp only [poolSlot] at hNW1 hDL
    rw [hEqLen] at hDL
    have hNat := congrArg UInt64.toNat hDL
    have h120 : poolDataSize.toNat = 120 := rfl
    have hLt : (b.acct ⟨1, by omega⟩).data.size < 2 ^ 64 := by omega
    change 120 = (b.acct ⟨1, by omega⟩).data.size % 2 ^ 64 at hNat
    rw [Nat.mod_eq_of_lt hLt] at hNat
    exact hNat.symm
  have hvPool : SpanValid (b.dataPtr 1) poolDataSize := by
    have hSV := (b.slot_spanValid nd1).1
    dsimp only [poolSlot] at hPoolSz hSV
    rw [hPoolSz] at hSV
    exact hSV
  have hStepTail : StepFrame (WallOf [(b.dataPtr 1, poolDataSize)]) 0 sCpi2 t :=
    (StepFrame.of_symexec hTailF hTailS).weaken (by svm_wall_sub)
  svm_step_compose [hFramePre, hStepIn, hStepOut, hStepTail] => hComposite
  have hComposite' : StepFrame (fun x =>
      AgaveAuto.transferWrites (b.slotPtr 7) (b.slotPtr 5) x ∨
      AgaveAuto.transferWrites (b.slotPtr 6) (b.slotPtr 8) x ∨
      inSpan (b.dataPtr 1) poolDataSize x) 840 b.sPre t := by
    refine hComposite.mono (fun x hx => ?_) (by decide)
    rcases hx with ((hF | h1) | h2) | h3
    · exact False.elim hF
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases h3 with h3 | h3
      · exact Or.inr (Or.inr h3)
      · exact False.elim h3
  have hAgreePoolData : ∀ x, inSpan (b.dataPtr 1) poolDataSize x → sCpi2.mem x = b.sPre.mem x := by
    intro x hx
    have hInf1 := (b.slot_info nd1).1
    have hNW1 := (b.slot_info nd1).2.1
    dsimp only [poolSlot] at hInf1 hNW1 hPoolSz
    have hDP := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have h120 : poolDataSize.toNat = 120 := rfl
    have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hPoolEq : b.dataPtr 1 = AccountView.dataPtr (b.slotPtr 1) := rfl
    rw [hPoolEq] at hx
    unfold inSpan at hx
    have h1' := slot_unchanged_of_transfer b vaultOutSlot userOutSlot poolSlot
      symOut hCpi1Room.2 nd6 nd8 nd1
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 6 from by decide))
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 8 from by decide))
      x (by dsimp only [poolSlot]; omega) (by dsimp only [poolSlot]; omega)
    have h2' := slot_unchanged_of_transfer b userInSlot vaultInSlot poolSlot
      symIn hMidRoom.2 nd7 nd5 nd1
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 7 from by decide))
      (Fin.ne_of_val_ne (show (1 : Nat) ≠ 5 from by decide))
      x (by dsimp only [poolSlot]; omega) (by dsimp only [poolSlot]; omega)
    exact h1'.trans (h2'.trans (hPreMem x (by omega)))
  have hPoolPtrBounds : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 ∧
      (b.slotPtr 1).toNat + 88 + 120 < 2 ^ 64 := by
    have hNW1 := (b.slot_info nd1).2.1
    dsimp only [poolSlot] at hNW1 hPoolSz
    have hDP := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
    have h120 : poolDataSize.toNat = 120 := rfl
    exact ⟨hDP, by omega⟩
  have hAddA : (b.dataPtr 1 + offResA).toNat = (b.slotPtr 1).toNat + 160 := by
    have hOff : offResA.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPoolPtrBounds.1, hOff]
  have hAddB : (b.dataPtr 1 + offResB).toNat = (b.slotPtr 1).toNat + 168 := by
    have hOff : offResB.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPoolPtrBounds.1, hOff]
  have hAddL : (b.dataPtr 1 + offLpSupply).toNat = (b.slotPtr 1).toNat + 176 := by
    have hOff : offLpSupply.toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), hPoolPtrBounds.1, hOff]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h120 : poolDataSize.toNat = 120 := rfl
  have hResA1 : t.readU64 (b.dataPtr 1 + offResA) =
      b.sPre.readU64 (b.dataPtr 1 + offResA) + b.sPre.readU64 (b.ixSlice.ptr + 2) := by
    have hDisjBA : spansDisjoint (b.dataPtr 1 + offResB) 8 (b.dataPtr 1 + offResA) 8 :=
      Or.inr (by omega)
    have hIxPtr : afterAccsPtr ACC_MEM_LO b.specs + 8 = b.ixSlice.ptr := rfl
    rw [hsCpi2₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjBA,
      hsCpi2₁, readU64_writeU64_same', hIxPtr]
  have hResB1 : t.readU64 (b.dataPtr 1 + offResB) =
      b.sPre.readU64 (b.dataPtr 1 + offResB) - amtOut := by
    rw [hsCpi2₂, readU64_writeU64_same']
  have hAmtOutLt : amtOut < b.sPre.readU64 (b.dataPtr 1 + offResB) := by
    simpa only [dataWord, hDP1Def] using hreq_10.2
  have hAmtOutEq : b.sPre.readU64 (b.dataPtr 1 + offResB) -
      (b.sPre.readU64 (b.dataPtr 1 + offResB) - amtOut) = amtOut := by
    apply UInt64.toNat_inj.mp
    have hLe : amtOut ≤ b.sPre.readU64 (b.dataPtr 1 + offResB) := UInt64.le_of_lt hAmtOutLt
    have hLeNat : amtOut.toNat ≤ (b.sPre.readU64 (b.dataPtr 1 + offResB)).toNat :=
      UInt64.le_iff_toNat_le.mp hLe
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ hLe]
      omega), UInt64.toNat_sub_of_le _ _ hLe]
    omega
  have hK : (t.readU64 (b.dataPtr 1 + offResA)).toNat *
      (t.readU64 (b.dataPtr 1 + offResB)).toNat ≥
      (b.sPre.readU64 (b.dataPtr 1 + offResA)).toNat *
      (b.sPre.readU64 (b.dataPtr 1 + offResB)).toNat := by
    rw [hResA1, hResB1]
    have hIxPtr : afterAccsPtr ACC_MEM_LO b.specs + 8 = b.ixSlice.ptr := rfl
    have hNoOvA : (b.sPre.readU64 (b.dataPtr 1 + offResA)).toNat +
        (b.sPre.readU64 (b.ixSlice.ptr + 2)).toNat < 2 ^ 64 := by
      simpa only [hIxPtr] using hadd_1
    rw [u64_add_toNat_noWrap hNoOvA, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hAmtOutLt)]
    have hFee := hFeeLe (by omega)
    have hSubFee : (10000 - (b.sPre.readU16 (b.dataPtr 1 + offFeeBps)).toUInt64).toNat =
        10000 - (b.sPre.readU16 (b.dataPtr 1 + offFeeBps)).toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp
    have hNoDen : (b.sPre.readU64 (b.dataPtr 1 + offResA)).toNat + amtAfterFee.toNat < 2 ^ 64 := by
      simpa only [dataWord, hDP1Def] using hadd
    have hDenEq : (b.sPre.readU64 (b.dataPtr 1 + offResA) + amtAfterFee).toNat =
        (b.sPre.readU64 (b.dataPtr 1 + offResA)).toNat + amtAfterFee.toNat :=
      u64_add_toNat_noWrap hNoDen
    have h10000 : (10000 : UInt64).toNat = 10000 := rfl
    simp only [dataWord, hDP1Def, hIxPtr] at hAmtAfterFee hAmtOut
    rw [hAmtAfterFee, hSubFee, h10000] at hAmtOut
    rw [hDenEq, hAmtAfterFee, hSubFee, h10000] at hAmtOut
    have hKMath := amm_swap_preserves_k
      (b.sPre.readU64 (b.dataPtr 1 + offResA)).toNat
      (b.sPre.readU64 (b.dataPtr 1 + offResB)).toNat
      (b.sPre.readU64 (b.ixSlice.ptr + 2)).toNat
      (b.sPre.readU16 (b.dataPtr 1 + offFeeBps)).toNat hFee
    unfold calcSwapOut at hKMath
    simpa only [← hAmtOut] using hKMath
  have hLpSame : t.readU64 (b.dataPtr 1 + offLpSupply) =
      b.sPre.readU64 (b.dataPtr 1 + offLpSupply) := by
    have hDisjBL : spansDisjoint (b.dataPtr 1 + offResB) 8 (b.dataPtr 1 + offLpSupply) 8 :=
      Or.inl (by omega)
    have hDisjAL : spansDisjoint (b.dataPtr 1 + offResA) 8 (b.dataPtr 1 + offLpSupply) 8 :=
      Or.inl (by omega)
    have hTgt : t.readU64 (b.dataPtr 1 + offLpSupply) = sCpi2.readU64 (b.dataPtr 1 + offLpSupply) := by
      rw [hsCpi2₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjBL,
        hsCpi2₁, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) hDisjAL]
    rw [hTgt]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      hAgreePoolData x (by unfold inSpan at hx ⊢; omega)
  have hMintUnch : AccMemUnchanged b.sPre t (b.slotPtr 3) 88 := by
    have hInf3 := b.slot_info nd3
    dsimp only [mintInSlot] at hInf3
    have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hSp : b.sPre.stackSp = STACK_MEM_HI := rfl
    refine hComposite'.accMemUnchanged (by rw [hSp]; omega) fun x hx hor => ?_
    unfold inSpan at hx
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    rcases hor with hW1 | hW2 | hW3
    · exact transferWrites_avoids_other_slot b nd7 nd5 nd3
        (Fin.ne_of_val_ne (show (3 : Nat) ≠ 7 from by decide))
        (Fin.ne_of_val_ne (show (3 : Nat) ≠ 5 from by decide))
        (by dsimp only [mintInSlot]; omega) (by dsimp only [mintInSlot]; omega) hW1
    · exact transferWrites_avoids_other_slot b nd6 nd8 nd3
        (Fin.ne_of_val_ne (show (3 : Nat) ≠ 6 from by decide))
        (Fin.ne_of_val_ne (show (3 : Nat) ≠ 8 from by decide))
        (by dsimp only [mintInSlot]; omega) (by dsimp only [mintInSlot]; omega) hW2
    · have hD31 := TxCommitFrame.slotDisjoint (b := b) (i := mintInSlot) (j := poolSlot)
        (Fin.ne_of_val_ne (show (3 : Nat) ≠ 1 from by decide)) nd3 nd1
      have hInf1 := b.slot_info nd1
      dsimp only [TxCommitFrame.SlotDisjoint, mintInSlot, poolSlot] at hD31 hInf1
      unfold inSpan at hW3
      rcases hD31 with h | h <;> omega
  have hUserSig : b.key userSlot ∈ signers := (b.slot_info nd0).2.2.2.2.2.2.2.1.mp h_sig_0
  have hPdaAuth : b.key pdaSlot ∉ signers →
      pdaDerive (pda3SeedsBytes tagPool (b.key poolSlot) (b.sPre.readU8 (b.dataPtr 1 + offBump)))
        (pubkeyToBytes progId) = pubkeyToBytes (b.key pdaSlot) := by
    intro hNotSig
    have hInf2 := b.slot_info nd2
    dsimp only [pdaSlot] at hInf2
    have hNotIn : sCpi1.mem (b.slotPtr 2 + ABI.accIsSignerOffset) = 0 := by
      apply Classical.byContradiction
      intro hNe
      apply hNotSig
      apply hInf2.2.2.2.2.2.2.2.1.mp
      have h1 : ABI.accIsSignerOffset.toNat = 1 := rfl
      have hAdd : (b.slotPtr 2 + ABI.accIsSignerOffset).toNat = (b.slotPtr 2).toNat + 1 :=
        u64_add_toNat_noWrap (by omega)
      have hEq := hAgreeCpi1 pdaSlot
        ⟨Fin.ne_of_val_ne (show (2 : Nat) ≠ 7 from by decide),
         Fin.ne_of_val_ne (show (2 : Nat) ≠ 5 from by decide)⟩ nd2
        (b.slotPtr 2 + ABI.accIsSignerOffset)
        (by dsimp only [pdaSlot]; omega) (by dsimp only [pdaSlot]; omega)
      change b.sPre.mem (b.slotPtr 2 + ABI.accIsSignerOffset) ≠ 0
      rwa [← hEq]
    have hPda0 := (privOut.2.2 hNotIn).1
    have hCallerCpi1 : sCpi1.callerProgramId = pubkeyToBytes progId :=
      callerIn.trans hPreCaller
    have hPoolKey : readPubkey sCpi1 (AccountView.keyPtr (b.slotPtr 1)) = b.key poolSlot := by
      have hInf1 := b.slot_info nd1
      dsimp only [poolSlot] at hInf1
      have hKP := keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hAgr := hAgreeCpi1 poolSlot
        ⟨Fin.ne_of_val_ne (show (1 : Nat) ≠ 7 from by decide),
         Fin.ne_of_val_ne (show (1 : Nat) ≠ 5 from by decide)⟩ nd1
      have hK := readPubkey_eq_of_memEqRange (s1 := sCpi1) (s2 := b.sPre)
        (a := AccountView.keyPtr (b.slotPtr 1)) (by omega) fun x hx => by
          unfold inSpan at hx
          exact hAgr x (by dsimp only [poolSlot]; omega) (by dsimp only [poolSlot]; omega)
      exact hK.trans hInf1.2.2.2.1
    have hPdaKey : accKey sCpi1 (b.slotPtr 2) = b.key pdaSlot := by
      have hKP := keyPtr_toNat_of_lt (a := b.slotPtr 2) (by omega)
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hAgr := hAgreeCpi1 pdaSlot
        ⟨Fin.ne_of_val_ne (show (2 : Nat) ≠ 7 from by decide),
         Fin.ne_of_val_ne (show (2 : Nat) ≠ 5 from by decide)⟩ nd2
      have hK := readPubkey_eq_of_memEqRange (s1 := sCpi1) (s2 := b.sPre)
        (a := AccountView.keyPtr (b.slotPtr 2)) (by omega) fun x hx => by
          unfold inSpan at hx
          exact hAgr x (by dsimp only [pdaSlot]; omega) (by dsimp only [pdaSlot]; omega)
      exact hK.trans hInf2.2.2.2.1
    rw [hCallerCpi1, hPoolKey, hPdaKey] at hPda0
    exact hPda0
  have hAmtOutPost :
      b.sPre.readU64 (b.dataPtr 1 + offResB) - t.readU64 (b.dataPtr 1 + offResB) = amtOut := by
    rw [hResB1, hAmtOutEq]
  have hAmtOutLtPost :
      b.sPre.readU64 (b.dataPtr 1 + offResB) - t.readU64 (b.dataPtr 1 + offResB) <
        b.sPre.readU64 (b.dataPtr 1 + offResB) := by
    rwa [hAmtOutPost]
  have hPostOut : SplTransferPostGen sCpi1 sCpi2 (b.slotPtr 6) (b.slotPtr 4)
      (b.slotPtr 8) (b.slotPtr 2)
      (b.sPre.readU64 (b.dataPtr 1 + offResB) - t.readU64 (b.dataPtr 1 + offResB)) := by
    rwa [hAmtOutPost]
  exact ⟨h11, hResA1, hAmtOutLtPost, hK, s₂, sCpi1, sCpi2, postIn, privIn,
    postIn.effect.conserves, hPostOut, privOut, postOut.effect.conserves, hComposite',
    hLpSame, hMintUnch, hUserSig, hPdaAuth⟩

end FormalVerification

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Amm.")

end Examples.Amm

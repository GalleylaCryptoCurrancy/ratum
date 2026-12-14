/-
  Examples.DutchAuction
  On-chain Solana NFT Dutch Auction written in Lean 4 with kernel-checked price-bound
  and monotonic-decay theorems!

  Features:
  - Linear declining price from `startPrice` to `reservePrice` over `[startSlot, endSlot]`
    driven by live Solana `Clock.slot` (`sol_get_clock_sysvar`)
  - Supports both SPL Token and SPL Token-2022 NFTs (1-of-1 `amount = 1, decimals = 0`)
  - PDA-controlled NFT escrow vault (`["auct", auction_key, bump]`)
  - Atomic SOL payment via `SystemProgram::Transfer` CPI + PDA-signed NFT delivery!

  Auction Account Layout (144 bytes):
    [0]        status       : u8  (0=Uninit, 1=Active, 2=Settled, 3=Cancelled)
    [1]        bump         : u8
    [2]        nftDecimals  : u8
    [8..40]    seller       : Pubkey
    [40..72]   nftMint      : Pubkey
    [72..104]  escrowVault  : Pubkey
    [104..112] startPrice   : u64 (lamports)
    [112..120] reservePrice : u64 (lamports)
    [120..128] startSlot    : u64
    [128..136] endSlot      : u64
    [136..144] settledPrice : u64
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace Examples.DutchAuction

private abbrev tagAuct : UInt32 := 0x74637561 -- "auct" LE

private abbrev aStatus   : UInt64 := 0
private abbrev aBump     : UInt64 := 1
private abbrev aDec      : UInt64 := 2
private abbrev aSeller   : UInt64 := 8
private abbrev aMint     : UInt64 := 40
private abbrev aEscrow   : UInt64 := 72
private abbrev aStartP   : UInt64 := 104
private abbrev aReserveP : UInt64 := 112
private abbrev aStartS   : UInt64 := 120
private abbrev aEndS     : UInt64 := 128
private abbrev aSettledP : UInt64 := 136

/-- Pure mathematical Dutch auction price decay function (used in formal proofs). -/
def dutchPriceNat (startP reserveP startS endS curS : Nat) : Nat :=
  if curS ≤ startS then startP
  else if curS ≥ endS then reserveP
  else
    let elapsed := curS - startS
    let duration := endS - startS
    let drop := ((startP - reserveP) * elapsed) / duration
    startP - drop

/-- Runtime overflow-safe 128-bit Dutch price computation. -/
@[inline] private def computeDutchPrice (startP reserveP startS endS curS : UInt64) : SolanaM UInt64 := do
  if curS <= startS then
    return startP
  else if curS >= endS then
    return reserveP
  else
    let elapsed  := curS - startS
    let duration := endS - startS
    let spread   := startP - reserveP
    let drop     ← mulDiv64 spread elapsed duration
    return startP - drop

@[inline] private def readSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 0

private abbrev aSize     : UInt64 := 144

@[noinline] private def handleCreate (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 35) Err.invalidInstructionData
  let seller    := a0
  let auction   ← AccountView.nextCursor seller
  let nftMint   ← AccountView.nextCursor auction
  let sellerNft ← AccountView.nextCursor nftMint
  let escrow    ← AccountView.nextCursor sellerNft
  let tokProg   ← AccountView.nextCursor escrow

  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable auction) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr auction) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen auction) == aSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 auction aStatus) == 0) Err.accountAlreadyInitialized
  checkTokenOr2022Prog tokProg
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr sellerNft) (AccountView.keyPtr escrow))) Err.invalidArgument

  let bump     ← loadU8  ixPtr 1
  let dec      ← loadU8  ixPtr 2
  let startP   ← loadU64 ixPtr 3
  let reserveP ← loadU64 ixPtr 11
  let startS   ← loadU64 ixPtr 19
  let endS     ← loadU64 ixPtr 27
  SolanaM.require (startP >= reserveP && endS > startS) Err.invalidArgument

  tokenTransferChecked tokProg sellerNft nftMint escrow seller 1 dec

  zeroWords (AccountView.dataPtr auction) 0 (aSize >>> 3)
  AccountView.writeDataU8  auction aStatus 1
  AccountView.writeDataU8  auction aBump bump
  AccountView.writeDataU8  auction aDec dec
  pubkeyCopy (AccountView.dataPtr auction + aSeller) (AccountView.keyPtr seller)
  pubkeyCopy (AccountView.dataPtr auction + aMint)   (AccountView.keyPtr nftMint)
  pubkeyCopy (AccountView.dataPtr auction + aEscrow) (AccountView.keyPtr escrow)
  AccountView.writeDataU64 auction aStartP startP
  AccountView.writeDataU64 auction aReserveP reserveP
  AccountView.writeDataU64 auction aStartS startS
  AccountView.writeDataU64 auction aEndS endS
  AccountView.writeDataU64 auction aSettledP 0

@[noinline] private def handleBuy (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let buyer    := a0
  let seller   ← AccountView.nextCursor buyer
  let auction  ← AccountView.nextCursor seller
  let pdaAuth  ← AccountView.nextCursor auction
  let nftMint  ← AccountView.nextCursor pdaAuth
  let escrow   ← AccountView.nextCursor nftMint
  let buyerNft ← AccountView.nextCursor escrow
  let tokProg  ← AccountView.nextCursor buyerNft
  let sysProg  ← AccountView.nextCursor tokProg

  SolanaM.require (← AccountView.isSigner buyer) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable auction) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr auction) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen auction) == aSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 auction aStatus) == 1) Err.invalidAccountData
  checkTokenOr2022Prog tokProg
  checkSystemProg sysProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr auction + aSeller) (AccountView.keyPtr seller)) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr auction + aMint)   (AccountView.keyPtr nftMint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr auction + aEscrow) (AccountView.keyPtr escrow)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr escrow) (AccountView.keyPtr buyerNft))) Err.invalidArgument

  let maxPrice ← loadU64 ixPtr 1
  let startP   ← AccountView.readDataU64 auction aStartP
  let reserveP ← AccountView.readDataU64 auction aReserveP
  let startS   ← AccountView.readDataU64 auction aStartS
  let endS     ← AccountView.readDataU64 auction aEndS
  let curSlot  ← readSlot

  let price ← computeDutchPrice startP reserveP startS endS curSlot
  SolanaM.require (price <= maxPrice) Err.invalidArgument

  systemTransfer sysProg buyer seller price
  let bump ← AccountView.readDataU8 auction aBump
  let dec  ← AccountView.readDataU8 auction aDec
  tokenTransferCheckedSigned tokProg escrow nftMint buyerNft pdaAuth 1 dec tagAuct (AccountView.keyPtr auction) bump

  AccountView.writeDataU8  auction aStatus 2
  AccountView.writeDataU64 auction aSettledP price

@[noinline] private def handleCancel (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let seller    := a0
  let auction   ← AccountView.nextCursor seller
  let pdaAuth   ← AccountView.nextCursor auction
  let nftMint   ← AccountView.nextCursor pdaAuth
  let escrow    ← AccountView.nextCursor nftMint
  let sellerNft ← AccountView.nextCursor escrow
  let tokProg   ← AccountView.nextCursor sellerNft

  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable auction) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr auction) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen auction) == aSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 auction aStatus) == 1) Err.invalidAccountData
  checkTokenOr2022Prog tokProg
  SolanaM.require (← pubkeyEq (AccountView.dataPtr auction + aSeller) (AccountView.keyPtr seller)) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.dataPtr auction + aMint)   (AccountView.keyPtr nftMint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr auction + aEscrow) (AccountView.keyPtr escrow)) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr escrow) (AccountView.keyPtr sellerNft))) Err.invalidArgument

  let bump ← AccountView.readDataU8 auction aBump
  let dec  ← AccountView.readDataU8 auction aDec
  tokenTransferCheckedSigned tokProg escrow nftMint sellerNft pdaAuth 1 dec tagAuct (AccountView.keyPtr auction) bump
  AccountView.writeDataU8 auction aStatus 3

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    handleCreate a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 9) Err.notEnoughAccountKeys
    handleBuy a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    handleCancel a0 progId
  else
    SolanaM.fail Err.invalidInstructionData

/-! ### Formal Verification Theorems (Kernel-Checked, 0 `sorry`) -/

/-- Formal theorem: Dutch auction price is ALWAYS bounded within `[reservePrice, startPrice]`. -/
theorem dutchPrice_bounded (startP reserveP startS endS curS : Nat)
    (hp : reserveP ≤ startP) (hs : startS < endS) :
    reserveP ≤ dutchPriceNat startP reserveP startS endS curS ∧
    dutchPriceNat startP reserveP startS endS curS ≤ startP := by
  unfold dutchPriceNat
  split
  · omega
  · split
    · omega
    · dsimp only
      have hel : curS - startS ≤ endS - startS := by omega
      have hdrop : ((startP - reserveP) * (curS - startS)) / (endS - startS) ≤ startP - reserveP := by
        apply Nat.div_le_of_le_mul
        have h1 := Nat.mul_le_mul_left (startP - reserveP) hel
        simpa [Nat.mul_comm] using h1
      exact ⟨by omega, Nat.sub_le _ _⟩

/-- Formal theorem: Dutch auction price is monotonically non-increasing in slot (`s1 ≤ s2 → price s2 ≤ price s1`). -/
theorem dutchPrice_monotone (startP reserveP startS endS s1 s2 : Nat)
    (hp : reserveP ≤ startP) (hs : startS < endS) (hle : s1 ≤ s2) :
    dutchPriceNat startP reserveP startS endS s2 ≤ dutchPriceNat startP reserveP startS endS s1 := by
  have hb1 := dutchPrice_bounded startP reserveP startS endS s1 hp hs
  unfold dutchPriceNat
  split
  · have h1 : s1 ≤ startS := by omega
    simp [h1]
  · split
    · simpa [dutchPriceNat] using hb1.1
    · split
      · dsimp only; exact Nat.sub_le _ _
      · split
        · omega
        · dsimp only
          have hmul : (startP - reserveP) * (s1 - startS) ≤ (startP - reserveP) * (s2 - startS) :=
            Nat.mul_le_mul_left (startP - reserveP) (by omega)
          have hdiv : ((startP - reserveP) * (s1 - startS)) / (endS - startS) ≤
                      ((startP - reserveP) * (s2 - startS)) / (endS - startS) :=
            Nat.div_le_div_right hmul
          exact Nat.sub_le_sub_left hdiv startP

section FormalVerification

open LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.SplTokenSpecs

private theorem dataWord (account : AccountView) (offset : UInt64) :
    account + (ABI.accDataOffset + offset) = AccountView.dataPtr account + offset :=
  (UInt64.add_assoc ..).symm

private theorem wrapCancelPrefix {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat} {t : SvmState}
    (b : TxSlotBundle c metas signers ix progId n)
    {k : UInt64} {body : AccountView → Ptr → SolanaM Unit}
    (hRun : (SolanaM.require (UInt64.ofNat b.specs.length >= k) Err.notEnoughAccountKeys >>=
      fun _ => body (b.slotPtr 0) (b.ixSlice.ptr + b.ixSlice.len)) b.sPre = .ok () t) :
    (do
      let (cnt, a0, _, pid) ← Input.parseIxOnly ACC_MEM_LO
      SolanaM.require (cnt >= k) Err.notEnoughAccountKeys
      body a0 pid) b.sPre = .ok () t := by
  have hParse : Input.parseIxOnly ACC_MEM_LO b.sPre =
      .ok (UInt64.ofNat b.specs.length, b.slotPtr 0, b.ixSlice, b.ixSlice.ptr + b.ixSlice.len)
        b.sPre := by
    simpa only [TxSlotBundle.ixSlice, TxSlotBundle.slotPtr] using
      (DispatchAuto.AccountCursorChain.of_valid b.validInput).parse
  exact (bind_ok_iff ..).mpr ⟨_, _, hParse, hRun⟩

/-- End-to-end `Cancel` (`op = 2`) verification over `executeChainTxn` and `DutchAuction.entrypoint`:
    showcases `svm_peel_prefix` (7 accounts) + `TxCommitAuto` (`ChainWireEnv` +
    `svm_commit_wire`) lifting auction cancellation (`status = 3`), NFT escrow return (`+1`/`-1`),
    seller signature, PDA authorization, and clean-account immutability to `Chain.accts`. -/
theorem entrypoint_cancel_commit_wire
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 2)
    (hTok : ∀ h6 : 6 < metas.length,
      (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).key
        ⟨6, h6⟩ = splTokenProgId)
    (hEscrowSz : ∀ h4 : 4 < metas.length,
      165 ≤ ((TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).acct
        ⟨4, h4⟩).data.size)
    (hSellerSz : ∀ h5 : 5 < metas.length,
      165 ≤ ((TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).acct
        ⟨5, h5⟩).data.size)
    (hDel0 : ∀ h4 : 4 < metas.length,
      byteArrayReadU32 ((TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).acct
        ⟨4, h4⟩).data 72 = 0)
    (hNonNat : ∀ h4 : 4 < metas.length,
      byteArrayReadU32 ((TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).acct
        ⟨4, h4⟩).data 109 = 0)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c')
    (changed : c' ≠ c) :
    let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
    ∃ h7 : 7 ≤ metas.length,
      let sellerSlot : Fin metas.length := ⟨0, by omega⟩
      let auctionSlot : Fin metas.length := ⟨1, by omega⟩
      let pdaSlot : Fin metas.length := ⟨2, by omega⟩
      let escrowSlot : Fin metas.length := ⟨4, by omega⟩
      let sellerNftSlot : Fin metas.length := ⟨5, by omega⟩
      let auctAcct := c'.acctOrEmpty (b.key auctionSlot)
      let escAcct := c'.acctOrEmpty (b.key escrowSlot)
      let selNftAcct := c'.acctOrEmpty (b.key sellerNftSlot)
      c'.accts (b.key auctionSlot) = some auctAcct ∧
      byteArrayRead auctAcct.data 0 = 3 ∧
      auctAcct.lamports = (b.acct auctionSlot).lamports ∧
      c'.accts (b.key escrowSlot) = some escAcct ∧
      1 ≤ (b.acct escrowSlot).splAmount.toNat ∧
      escAcct.splAmount = (b.acct escrowSlot).splAmount - 1 ∧
      escAcct.lamports = (b.acct escrowSlot).lamports ∧
      c'.accts (b.key sellerNftSlot) = some selNftAcct ∧
      selNftAcct.splAmount = (b.acct sellerNftSlot).splAmount + 1 ∧
      selNftAcct.lamports = (b.acct sellerNftSlot).lamports ∧
      b.key sellerSlot ∈ signers ∧
      (b.key pdaSlot ∉ signers →
        pdaDerive (pda3SeedsBytes tagAuct (b.key auctionSlot)
          (byteArrayRead (b.acct auctionSlot).data 1)) (pubkeyToBytes progId) =
          pubkeyToBytes (b.key pdaSlot)) ∧
      (∀ key, CleanKey b [1, 4, 5] key →
        (c.accts key = none → metaIsWritable metas key = false) →
        c'.accts key = c.accts key) := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  obtain ⟨post, run, _⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  let wire := ChainWireEnv.of_run b exec run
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
  replace hBranch := wrapCancelPrefix b hBranch
  unfold handleCancel at hBranch
  svm_peel_prefix hBranch with b
  have h7 : 7 ≤ metas.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  let sellerSlot : Fin metas.length := ⟨0, by omega⟩
  let auctionSlot : Fin metas.length := ⟨1, by omega⟩
  let pdaSlot : Fin metas.length := ⟨2, by omega⟩
  let mintSlot : Fin metas.length := ⟨3, by omega⟩
  let escrowSlot : Fin metas.length := ⟨4, by omega⟩
  let sellerNftSlot : Fin metas.length := ⟨5, by omega⟩
  let tokSlot : Fin metas.length := ⟨6, by omega⟩
  have nd0 : b.nonDup sellerSlot = true := rfl
  have nd1 : b.nonDup auctionSlot = true := rfl
  have nd2 : b.nonDup pdaSlot = true := rfl
  have nd3 : b.nonDup mintSlot = true := rfl
  have nd4 : b.nonDup escrowSlot = true := rfl
  have nd5 : b.nonDup sellerNftSlot = true := rfl
  have nd6 : b.nonDup tokSlot = true := rfl
  have wr1 : metaIsWritable metas (b.key auctionSlot) = true :=
    (b.slot_info nd1).2.2.2.2.2.2.2.2.1.mp h_wr_1
  have sz1 : (b.acct auctionSlot).data.size = aSize.toNat := by
    have hNW1 := (b.slot_info nd1).2.1
    have hDL := (b.slot_info nd1).2.2.2.2.2.2.1
    change b.sPre.readU64 (accPtr ACC_MEM_LO b.specs 1 + ABI.accDataLenOffset) = _ at hDL
    rw [h_len_1] at hDL
    have hNat := congrArg UInt64.toNat hDL
    have h144 : aSize.toNat = 144 := rfl
    have hLt : (b.acct auctionSlot).data.size < 2 ^ 64 := by
      dsimp only [auctionSlot] at hNW1 ⊢; omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hNat
    omega
  svm_symexec hBranch 13
  obtain ⟨⟨⟩, sMid, hCpi, hTail⟩ := (bind_ok_iff ..).mp hBranch
  have hAcc1 : accPtr ACC_MEM_LO b.specs 1 = b.slotPtr 1 := rfl
  have hAcc2 : accPtr ACC_MEM_LO b.specs 2 = b.slotPtr 2 := rfl
  have hAcc3 : accPtr ACC_MEM_LO b.specs 3 = b.slotPtr 3 := rfl
  have hAcc4 : accPtr ACC_MEM_LO b.specs 4 = b.slotPtr 4 := rfl
  have hAcc5 : accPtr ACC_MEM_LO b.specs 5 = b.slotPtr 5 := rfl
  have hAcc6 : accPtr ACC_MEM_LO b.specs 6 = b.slotPtr 6 := rfl
  rw [hAcc1, hAcc2, hAcc3, hAcc4, hAcc5, hAcc6] at hCpi
  simp only [dataWord] at hCpi
  simp only [hAcc1, AccountView.writeDataU8, dataWord] at hTail
  have hPostStore : storeU8 (b.dataPtr 1) aStatus 3 sMid = .ok () wire.post := hTail
  obtain rfl := (storeU8_ok_iff (b.dataPtr 1) aStatus 3 () sMid wire.post).mp hPostStore
  have hInf1 := b.slot_info nd1
  have hInf2 := b.slot_info nd2
  have hInf3 := b.slot_info nd3
  have hInf4 := b.slot_info nd4
  have hInf5 := b.slot_info nd5
  have hInf6 := b.slot_info nd6
  dsimp only [auctionSlot, pdaSlot, mintSlot, escrowSlot, sellerNftSlot, tokSlot]
    at hInf1 hInf2 hInf3 hInf4 hInf5 hInf6 sz1
  have hESz : 165 ≤ (b.acct ⟨4, by omega⟩).data.size := hEscrowSz (by omega)
  have hSSz : 165 ≤ (b.acct ⟨5, by omega⟩).data.size := hSellerSz (by omega)
  have hPol : CpiPolicyAgave progId defaultCpiHandler :=
    cpiPolicy_implies_cpiPolicyAgave (defaultCpiHandler_satisfies_cpiPolicy progId)
  have hSpEq : b.sPre.stackSp = STACK_MEM_HI := rfl
  have hStackHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hRealloc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hTokKey : accKey b.sPre (b.slotPtr 6) = splTokenProgId :=
    (hInf6.2.2.2.1).trans (hTok (by omega))
  have hKey1P := keyPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hDistinct : accKey b.sPre (b.slotPtr 4) ≠ accKey b.sPre (b.slotPtr 5) := by
    rw [show accKey b.sPre (b.slotPtr 4) = b.key escrowSlot from hInf4.2.2.2.1,
      show accKey b.sPre (b.slotPtr 5) = b.key sellerNftSlot from hInf5.2.2.2.1]
    exact b.key_ne (Fin.ne_of_val_ne (show (4 : Nat) ≠ 5 from by decide)) nd4 nd5
  have hD45 := TxCommitFrame.slotDisjoint (b := b)
    (Fin.ne_of_val_ne (show (4 : Nat) ≠ 5 from by decide)) nd4 nd5
  dsimp only [TxCommitFrame.SlotDisjoint, escrowSlot, sellerNftSlot] at hD45
  have hSlotsDisj : spansDisjoint (b.slotPtr 4) 253 (b.slotPtr 5) 253 := by
    have : (253 : UInt64).toNat = 253 := rfl
    unfold spansDisjoint; rcases hD45 with h | h <;> omega
  have hDel0Pre : b.sPre.readU32 (b.dataPtr 4 + 72) = 0 := by
    have : (72 : UInt64).toNat = 72 := rfl
    have hPre := pre_u32_eq b nd4 (off := 72) (by dsimp only [escrowSlot]; omega)
    dsimp only [escrowSlot] at hPre
    rw [← hPre]; exact hDel0 (by omega)
  have hNonNatPre : b.sPre.readU32 (b.dataPtr 4 + 109) = 0 := by
    have : (109 : UInt64).toNat = 109 := rfl
    have hPre := pre_u32_eq b nd4 (off := 109) (by dsimp only [escrowSlot]; omega)
    dsimp only [escrowSlot] at hPre
    rw [← hPre]; exact hNonNat (by omega)
  have hCpiOk := tokenTransferCheckedSigned_ok hPol (progId := progId) (hHand := rfl)
    (hSpLo := by rw [hSpEq, hStackHiNat]; omega)
    (hSpHi := by rw [hSpEq]; exact Nat.le_refl _)
    (hTokLo := hInf6.1) (hTokNW := by omega) (hTokId := hTokKey)
    (hSrcLo := hInf4.1) (hSrcNW := by omega)
    (hDstLo := hInf5.1) (hDstNW := by omega)
    (hMintLo := hInf3.1) (hMintNW := by omega)
    (hAuthLo := hInf2.1) (hAuthNW := by omega)
    (hSeedLo := by omega) (hSeedNW := by omega)
    (hDistinct := hDistinct) (hSlotsDisj := hSlotsDisj)
    (hDel0 := hDel0Pre) (hNonNat := hNonNatPre) hCpi
  have hLen4 : (b.sPre.readU64 (b.slotPtr 4 + ABI.accDataLenOffset)).toNat =
      (b.acct ⟨4, by omega⟩).data.size := by
    rw [hInf4.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hLen5 : (b.sPre.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat =
      (b.acct ⟨5, by omega⟩).data.size := by
    rw [hInf5.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hCpiGen := tokenTransferCheckedSigned_general_frame hPol (progId := progId) (hHand := rfl)
    (hSpLo := by rw [hSpEq, hStackHiNat]; omega) (hSpHi := by rw [hSpEq]; exact Nat.le_refl _)
    (hTokLo := hInf6.1) (hTokNW := by omega) (hTokId := hTokKey)
    (hSrcOk := ⟨hInf4.1, by omega⟩) (hDstOk := ⟨hInf5.1, by omega⟩) hCpi
  rcases hCpiOk with ⟨_, _, _, hDebit, _, hBalEsc, hBalSel, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hWr4Mem, hWr5Mem, hPdaOk, hCpiMemAbove⟩
  have wr4 : metaIsWritable metas (b.key escrowSlot) = true :=
    (b.slot_info nd4).2.2.2.2.2.2.2.2.1.mp hWr4Mem
  have wr5 : metaIsWritable metas (b.key sellerNftSlot) = true :=
    (b.slot_info nd5).2.2.2.2.2.2.2.2.1.mp hWr5Mem
  have hDP1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hDP4 : (b.dataPtr 4).toNat = (b.slotPtr 4).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 4) (by omega)
  have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h64P4 : (b.dataPtr 4 + 64).toNat = (b.slotPtr 4).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hDP4, h64]
  have h64P5 : (b.dataPtr 5 + 64).toNat = (b.slotPtr 5).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hDP5, h64]
  have h64P4' : (AccountView.dataPtr (b.slotPtr 4) + 64).toNat = (b.slotPtr 4).toNat + 152 := h64P4
  have h64P5' : (AccountView.dataPtr (b.slotPtr 5) + 64).toNat = (b.slotPtr 5).toNat + 152 := h64P5
  have hSt0 : (b.dataPtr 1 + aStatus).toNat = (b.dataPtr 1).toNat := by
    have : aStatus = 0 := rfl; rw [this, u64_add_0]
  have h144 : aSize.toNat = 144 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hCpiMemStack : MemStackOr b.sPre sMid (b.inDirtyDataSlots [1, 4, 5]) := by
    intro x hx
    have hStackX : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
    have hNotDirty : ¬ b.inDirtyDataSlots [1, 4, 5] x := fun h => hx (Or.inr h)
    have hNotFoot : ¬ SplTransferFootprint (b.slotPtr 4) (b.slotPtr 5) x := by
      have h72_4 : 72 ≤ (b.acct escrowSlot).data.size := by dsimp only [escrowSlot]; omega
      have h72_5 : 72 ≤ (b.acct sellerNftSlot).data.size := by
        dsimp only [sellerNftSlot]; omega
      rintro (h4 | h5)
      · exact hNotDirty (AccountFrameAuto.inDirtyDataSlots_of_field b (i := escrowSlot)
          (by simp [escrowSlot]) nd4 (off := 64) (size := 8) (by omega) x h4)
      · exact hNotDirty (AccountFrameAuto.inDirtyDataSlots_of_field b (i := sellerNftSlot)
          (by simp [sellerNftSlot]) nd5 (off := 64) (size := 8) (by omega) x h5)
    by_cases hAccLo : ACC_MEM_LO.toNat ≤ x.toNat
    · exact hCpiMemAbove x hAccLo hNotFoot
    · have hLtAcc : x.toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_le hAccLo
      have hL4 : (b.slotPtr 4 + ABI.accLamportsOffset).toNat = (b.slotPtr 4).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have hL5 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      refine hCpiGen.2.2.2.2.2.2.2.2 x hStackX ?_ ?_ ?_ ?_
      · unfold inSpan; omega
      · unfold inSpan; omega
      · unfold inSpan; omega
      · unfold inSpan; omega
  have hTailMem : MemStackOr sMid (sMid.writeU8 (b.dataPtr 1 + aStatus) 3)
      (b.inDirtyDataSlots [1, 4, 5]) := by
    have hFit0 : (aStatus : UInt64).toNat + (1 : UInt64).toNat ≤ (b.acct auctionSlot).data.size := by
      have : aStatus.toNat = 0 := rfl
      dsimp only [auctionSlot]; omega
    intro x hx
    exact mem_writeU8_outside sMid (b.dataPtr 1 + aStatus) x 3 fun hIn =>
      hx (Or.inr (AccountFrameAuto.inDirtyDataSlots_of_field b (i := auctionSlot)
        (by simp [auctionSlot]) nd1 (off := aStatus) (size := 1) hFit0 x (by
          unfold inSpan at hIn ⊢; omega)))
  have effect : CommitEffect wire [1, 4, 5] := ⟨hCpiMemStack.trans_same hTailMem⟩
  have hStatusPost : wire.post.readU8 (b.dataPtr 1 + 0) = 3 := by
    change (sMid.writeU8 (b.dataPtr 1 + aStatus) 3).readU8 (b.dataPtr 1 + 0) = 3
    rw [show aStatus = 0 from rfl, readU8_writeU8_same]
  have hD14 := TxCommitFrame.slotDisjoint (b := b)
    (Fin.ne_of_val_ne (show (1 : Nat) ≠ 4 from by decide)) nd1 nd4
  have hD15 := TxCommitFrame.slotDisjoint (b := b)
    (Fin.ne_of_val_ne (show (1 : Nat) ≠ 5 from by decide)) nd1 nd5
  dsimp only [TxCommitFrame.SlotDisjoint, auctionSlot, escrowSlot, sellerNftSlot] at hD14 hD15
  have hPreEsc : splBalance b.sPre (b.slotPtr 4) = (b.acct escrowSlot).splAmount := by
    exact (pre_u64_eq b nd4 (off := 64) (by dsimp only [escrowSlot]; omega)).symm
  have hPreSel : splBalance b.sPre (b.slotPtr 5) = (b.acct sellerNftSlot).splAmount := by
    exact (pre_u64_eq b nd5 (off := 64) (by dsimp only [sellerNftSlot]; omega)).symm
  have hBalEscPost : splBalance wire.post (b.slotPtr 4) = (b.acct escrowSlot).splAmount - 1 := by
    change splBalance (sMid.writeU8 (b.dataPtr 1 + aStatus) 3) (b.slotPtr 4) = _
    have hEq := readU64_eq_of_memEqRange (s1 := sMid.writeU8 (b.dataPtr 1 + aStatus) 3)
      (s2 := sMid) (a := b.dataPtr 4 + 64) (by omega) fun x hx =>
        mem_writeU8_outside sMid (b.dataPtr 1 + aStatus) x 3 (fun hin => by
          unfold inSpan at hx hin
          rcases hD14 with h | h <;> omega)
    exact hEq.trans (hBalEsc.trans (by rw [hPreEsc]))
  have hBalSelPost : splBalance wire.post (b.slotPtr 5) =
      (b.acct sellerNftSlot).splAmount + 1 := by
    change splBalance (sMid.writeU8 (b.dataPtr 1 + aStatus) 3) (b.slotPtr 5) = _
    have hEq := readU64_eq_of_memEqRange (s1 := sMid.writeU8 (b.dataPtr 1 + aStatus) 3)
      (s2 := sMid) (a := b.dataPtr 5 + 64) (by omega) fun x hx =>
        mem_writeU8_outside sMid (b.dataPtr 1 + aStatus) x 3 (fun hin => by
          unfold inSpan at hx hin
          rcases hD15 with h | h <;> omega)
    exact hEq.trans (hBalSel.trans (by rw [hPreSel]))
  have hDebitPost : 1 ≤ (b.acct escrowSlot).splAmount.toNat := by
    rw [← hPreEsc]; exact hDebit
  have hSelSig : b.key sellerSlot ∈ signers := (b.slot_info nd0).2.2.2.2.2.2.2.1.mp h_sig_0
  have hPdaAuth : b.key pdaSlot ∉ signers →
      pdaDerive (pda3SeedsBytes tagAuct (b.key auctionSlot)
        (byteArrayRead (b.acct auctionSlot).data 1)) (pubkeyToBytes progId) =
        pubkeyToBytes (b.key pdaSlot) := by
    intro hNotSig
    have hNotIn : b.sPre.mem (b.slotPtr 2 + ABI.accIsSignerOffset) = 0 := by
      apply Classical.byContradiction
      intro hNe
      exact hNotSig ((b.slot_info nd2).2.2.2.2.2.2.2.1.mp hNe)
    have hPda0 := hPdaOk hNotIn
    have hBumpPre : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 1) + aBump) =
        byteArrayRead (b.acct auctionSlot).data 1 := by
      have : aBump.toNat = 1 := rfl
      have hB := pre_u8_eq b nd1 (off := aBump) (by dsimp only [auctionSlot]; omega)
      exact hB.symm
    have hAuctKey : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 1)) = b.key auctionSlot :=
      hInf1.2.2.2.1
    have hPdaKey : accKey b.sPre (b.slotPtr 2) = b.key pdaSlot := hInf2.2.2.2.1
    have hCaller : b.sPre.callerProgramId = pubkeyToBytes progId := rfl
    rw [hCaller, hAuctKey, hPdaKey, hBumpPre] at hPda0
    exact hPda0
  have fit0 : 0 < (wire.slots.acct auctionSlot).data.size := by
    dsimp only [wire, ChainWireEnv.slots, auctionSlot]; omega
  have fit4 : 72 ≤ (wire.slots.acct escrowSlot).data.size := by
    dsimp only [wire, ChainWireEnv.slots, escrowSlot]; omega
  have fit5 : 72 ≤ (wire.slots.acct sellerNftSlot).data.size := by
    dsimp only [wire, ChainWireEnv.slots, sellerNftSlot]; omega
  refine ⟨h7, ?_, ?_, ?_, ?_, hDebitPost, ?_, ?_, ?_, ?_, ?_, hSelSig, hPdaAuth, ?_⟩
  · change c'.accts (b.key auctionSlot) = some (c'.acctOrEmpty (b.key auctionSlot))
    svm_commit_wire with wire
  · change byteArrayRead (c'.acctOrEmpty (b.key auctionSlot)).data 0 = 3
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (b.key auctionSlot)).lamports = (b.acct auctionSlot).lamports
    svm_commit_wire with wire
  · change c'.accts (b.key escrowSlot) = some (c'.acctOrEmpty (b.key escrowSlot))
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (b.key escrowSlot)).splAmount = (b.acct escrowSlot).splAmount - 1
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (b.key escrowSlot)).lamports = (b.acct escrowSlot).lamports
    svm_commit_wire with wire
  · change c'.accts (b.key sellerNftSlot) = some (c'.acctOrEmpty (b.key sellerNftSlot))
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (b.key sellerNftSlot)).splAmount =
      (b.acct sellerNftSlot).splAmount + 1
    svm_commit_wire with wire
  · change (c'.acctOrEmpty (b.key sellerNftSlot)).lamports = (b.acct sellerNftSlot).lamports
    svm_commit_wire with wire
  · intro key clean notNew
    svm_commit_wire with wire

end FormalVerification

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.DutchAuction.")

end Examples.DutchAuction

/- Zero-copy Token-2022 extension guards and Transfer Hook CPI wire helpers. -/
import LeanSVM.CPI

namespace LeanSVM.Token2022

abbrev BASE_MINT_SIZE : UInt64 := 82
abbrev BASE_ACCOUNT_SIZE : UInt64 := 165
abbrev ACCOUNT_TYPE_OFF : UInt64 := BASE_ACCOUNT_SIZE
abbrev TLV_START_OFF : UInt64 := 166

abbrev ACCT_TYPE_UNINIT : UInt8 := 0
abbrev ACCT_TYPE_MINT : UInt8 := 1
abbrev ACCT_TYPE_ACCOUNT : UInt8 := 2

namespace ExtensionType

abbrev Uninitialized : UInt16 := 0
abbrev TransferFeeConfig : UInt16 := 1
abbrev TransferFeeAmount : UInt16 := 2
abbrev MintCloseAuthority : UInt16 := 3
abbrev ConfidentialTransferMint : UInt16 := 4
abbrev ConfidentialTransferAccount : UInt16 := 5
abbrev DefaultAccountState : UInt16 := 6
abbrev ImmutableOwner : UInt16 := 7
abbrev MemoTransfer : UInt16 := 8
abbrev NonTransferable : UInt16 := 9
abbrev InterestBearingConfig : UInt16 := 10
abbrev CpiGuard : UInt16 := 11
abbrev PermanentDelegate : UInt16 := 12
abbrev NonTransferableAccount : UInt16 := 13
abbrev TransferHook : UInt16 := 14
abbrev TransferHookAccount : UInt16 := 15
abbrev ConfidentialTransferFeeConfig : UInt16 := 16
abbrev ConfidentialTransferFeeAmount : UInt16 := 17
abbrev MetadataPointer : UInt16 := 18
abbrev TokenMetadata : UInt16 := 19
abbrev GroupPointer : UInt16 := 20
abbrev TokenGroup : UInt16 := 21
abbrev GroupMemberPointer : UInt16 := 22
abbrev TokenGroupMember : UInt16 := 23
abbrev ConfidentialMintBurn : UInt16 := 24
abbrev ScaledUiAmount : UInt16 := 25
abbrev Pausable : UInt16 := 26
abbrev PausableAccount : UInt16 := 27
abbrev PermissionedBurn : UInt16 := 28

end ExtensionType

open ExtensionType

/-- Extensions forbidden by the SDK's custody policy. -/
@[inline] def isRejectedMintExtension (ty : UInt16) : Bool :=
  ty == TransferFeeConfig || ty == PermanentDelegate || ty == TransferHook ||
  ty == NonTransferable || ty == InterestBearingConfig || ty == Pausable ||
  ty == PermissionedBurn || ty == ConfidentialTransferMint ||
  ty == ConfidentialTransferFeeConfig || ty == DefaultAccountState ||
  ty == MintCloseAuthority || ty == ConfidentialMintBurn || ty == ScaledUiAmount

/-- Match a key or an account owner against the canonical Token-2022 program. -/
@[noinline] def keyIsToken2022 (key : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 key 0
  let w1 ← loadU64 key 8
  let w2 ← loadU64 key 16
  let w3 ← loadU64 key 24
  return w0 == CPI.TOKEN_2022_W0 && w1 == CPI.TOKEN_2022_W1 &&
         w2 == CPI.TOKEN_2022_W2 && w3 == CPI.TOKEN_2022_W3

/-- Search selectors use the low 16 bits. A separate value selects the mint policy walk. -/
abbrev MINT_POLICY : UInt32 := 65536

/-- Tail-recursive TLV walk. `remaining` is the number of bytes at and after `cursor`.
    Every initialized entry consumes at least four bytes, including zero-length values. -/
@[noinline] def scanExtensions (dataPtr remaining cursor found : UInt64)
    (selector : UInt32) : SolanaM UInt64 := do
  if remaining == 0 then return found
  if remaining == 1 then
    -- SPL can leave one byte of padding after the last entry.
    SolanaM.require ((← loadU8 dataPtr cursor) == 0) Err.invalidAccountData
    return found
  let ty ← loadU16 dataPtr cursor
  if ty == Uninitialized then return found
  SolanaM.require (ty <= PermissionedBurn) Err.invalidAccountData
  if _hHeader : 4 ≤ remaining then
    let size := (← loadU16 dataPtr (cursor + 2)).toUInt64
    if _hSize : size ≤ remaining - 4 then
      SolanaM.require (selector != MINT_POLICY || !isRejectedMintExtension ty) Err.invalidAccountData
      let payload := cursor + 4
      let found := if found == 0 && selector == ty.toUInt32 then payload else found
      scanExtensions dataPtr (remaining - 4 - size) (payload + size) found selector
    else SolanaM.fail Err.invalidAccountData
  else SolanaM.fail Err.invalidAccountData
termination_by remaining.toNat
decreasing_by
  rw [UInt64.toNat_sub_of_le _ _ _hSize, UInt64.toNat_sub_of_le _ _ _hHeader]
  have hFour : (4 : UInt64).toNat = 4 := rfl
  have hRemaining := UInt64.le_iff_toNat_le.mp _hHeader
  omega

/-- Start a TLV walk on a complete extended account data slice. -/
@[inline] def scanAccountExtensions (dataPtr dataLen : UInt64) (selector : UInt32) : SolanaM UInt64 := do
  SolanaM.require (TLV_START_OFF <= dataLen && dataPtr <= dataPtr + dataLen) Err.invalidAccountData
  scanExtensions dataPtr (dataLen - TLV_START_OFF) TLV_START_OFF 0 selector

/-- Find the first payload offset for `targetType`, or return zero when absent.
    The entire initialized TLV region is checked, including entries after the match.
    The input is the complete account data, starting at its base layout. -/
@[inline] def findExtensionOffset (dataPtr dataLen : UInt64) (targetType : UInt16) : SolanaM UInt64 :=
  if dataLen == BASE_MINT_SIZE || dataLen == BASE_ACCOUNT_SIZE then pure 0
  else scanAccountExtensions dataPtr dataLen targetType.toUInt32

/-- Validate ownership and the type byte before reading a Token-2022 account's extensions. -/
@[inline] def requireAccountType (acc : AccountView) (expected : UInt8) : SolanaM UInt64 := do
  AccountView.requireNonDup acc
  SolanaM.require (← keyIsToken2022 (AccountView.ownerPtr acc)) Err.illegalOwner
  let len ← AccountView.dataLen acc
  SolanaM.require (TLV_START_OFF <= len && len != 355) Err.invalidAccountData
  SolanaM.require ((← loadU8 (AccountView.dataPtr acc) ACCOUNT_TYPE_OFF) == expected) Err.invalidAccountData
  return len

/-- Apply the custody policy to an extended Token-2022 mint with a valid type byte.
    An 82-byte base-only mint has no type byte and is outside this policy's input format. -/
@[inline] def requireSafeMintTlv (mintPtr : AccountView) : SolanaM Unit := do
  let len ← requireAccountType mintPtr ACCT_TYPE_MINT
  let _ ← scanAccountExtensions (AccountView.dataPtr mintPtr) len MINT_POLICY

/-- Require the canonical Token-2022 owner and a live transfer flag in the source token account. -/
@[inline] def requireTransferringFlag (tokAcc : AccountView) : SolanaM Unit := do
  let len ← requireAccountType tokAcc ACCT_TYPE_ACCOUNT
  let ptr := AccountView.dataPtr tokAcc
  let off ← findExtensionOffset ptr len TransferHookAccount
  SolanaM.require (off != 0) Err.invalidAccountData
  SolanaM.require ((← loadU16 ptr (off - 2)) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU8 ptr off) == 1) Err.invalidAccountData

/-! ### Transfer Hook interface -/

/-- First eight bytes of SHA-256 of `spl-transfer-hook-interface:execute`, as a LE word. -/
abbrev EXECUTE_DISCRIMINATOR : UInt64 := 0x1a66fb4bc5652569

/-- First eight bytes of SHA-256 of `spl-transfer-hook-interface:initialize-extra-account-meta-list`.
    The SPL wire interface hashes `initialize-extra-account-metas`; use
    `INIT_EXTRA_ACCOUNT_METAS_DISCRIMINATOR` for that instruction. -/
abbrev INIT_EXTRA_META_LIST_DISCRIMINATOR : UInt64 := 0x0eeb8d3d13940beb

/-- Official `InitializeExtraAccountMetaList` discriminator, as a LE word. -/
abbrev INIT_EXTRA_ACCOUNT_METAS_DISCRIMINATOR : UInt64 := 0xebeb58a7310d222b

abbrev EXTRA_META_ENTRY_SIZE : UInt64 := 35

/-- Write a packed `ExtraAccountMeta`. `addressConfig` points to the 32 encoded address bytes. -/
@[inline] def writeExtraAccountMeta (entry : Ptr) (discriminator : UInt8) (addressConfig : Ptr)
    (isSigner isWritable : Bool) : SolanaM Unit := do
  storeU8 entry 0 discriminator
  pubkeyCopy (entry + 1) addressConfig
  storeU8 entry 33 (if isSigner then 1 else 0)
  storeU8 entry 34 (if isWritable then 1 else 0)

/-! ### Signed System Program CPIs -/

/-- Wrap a caller-built C array of `(seed pointer, seed length)` pairs in one signer group. -/
@[inline] def writeSignerGroup (group seeds : Ptr) (seedCount : UInt64) : SolanaM Unit := do
  SolanaM.require (0 < seedCount && seedCount <= MAX_PDA_SEEDS) Err.invalidSeeds
  storeU64 group 0 seeds
  storeU64 group 8 seedCount

/-- System `Allocate` signed by one PDA derived from `seedCount` C seed descriptors. -/
@[noinline] def systemAllocateWithSeeds (sysProg pdaAcc : AccountView) (space : UInt64)
    (seeds : Ptr) (seedCount : UInt64) : SolanaM Unit := do
  CPI.checkSystemProg sysProg
  let buf ← stackAlloc 144
  let data := buf + 112
  let signer := buf + 128
  writeSignerGroup signer seeds seedCount
  storeU32 data 0 8
  storeU64 data 4 space
  CPI.writeMeta (buf + 40) pdaAcc 1 1
  CPI.writeAccountInfo (buf + 56) pdaAcc
  CPI.writeInstruction buf (AccountView.keyPtr sysProg) (buf + 40) 1 data 12
  let rc ← sysInvokeSignedC buf (buf + 56) 1 signer 1
  SolanaM.require (rc == 0) rc

/-- System `Assign` signed by one PDA derived from `seedCount` C seed descriptors. -/
@[noinline] def systemAssignWithSeeds (sysProg pdaAcc : AccountView) (newOwner : Ptr)
    (seeds : Ptr) (seedCount : UInt64) : SolanaM Unit := do
  CPI.checkSystemProg sysProg
  let buf ← stackAlloc 168
  let data := buf + 112
  let signer := buf + 152
  writeSignerGroup signer seeds seedCount
  storeU32 data 0 1
  pubkeyCopy (data + 4) newOwner
  CPI.writeMeta (buf + 40) pdaAcc 1 1
  CPI.writeAccountInfo (buf + 56) pdaAcc
  CPI.writeInstruction buf (AccountView.keyPtr sysProg) (buf + 40) 1 data 36
  let rc ← sysInvokeSignedC buf (buf + 56) 1 signer 1
  SolanaM.require (rc == 0) rc

/-! ### Token-2022 TransferChecked with resolved hook accounts -/

abbrev TRANSFER_EXTRA_ACCOUNT_SIZE : UInt64 := 16
abbrev MAX_TRANSFER_EXTRA_ACCOUNTS : UInt64 := 32

/-- Write an account view and its requested CPI privileges into one trailing-account slot. -/
@[inline] def writeTransferExtraAccount (slot : Ptr) (acc : AccountView)
    (isWritable isSigner : Bool) : SolanaM Unit := do
  storeU64 slot 0 acc
  storeU8 slot 8 (if isWritable then 1 else 0)
  storeU8 slot 9 (if isSigner then 1 else 0)

@[noinline] private def writeTransferExtras (extra metas infos : Ptr) (count : UInt64) : SolanaM Unit := do
  if h : 1 ≤ count then
    let acc ← loadU64 extra 0
    let writable ← loadU8 extra 8
    let signer ← loadU8 extra 9
    CPI.writeMeta metas acc writable signer
    CPI.writeAccountInfo infos acc
    writeTransferExtras (extra + TRANSFER_EXTRA_ACCOUNT_SIZE) (metas + 16) (infos + 56) (count - 1)
  else return ()
termination_by count.toNat
decreasing_by
  rw [UInt64.toNat_sub_of_le _ _ h]
  have hOne : (1 : UInt64).toNat = 1 := rfl
  have hCount := UInt64.le_iff_toNat_le.mp h
  omega

@[noinline] private def invokeTransferCheckedWithExtra (tokenProg : AccountView)
    (base extra : Ptr) (extraCount : UInt64) (signers : Ptr) : SolanaM Unit := do
  SolanaM.require (← keyIsToken2022 (AccountView.keyPtr tokenProg)) Err.incorrectProgramId
  SolanaM.require (extraCount <= MAX_TRANSFER_EXTRA_ACCOUNTS) Err.invalidArgument
  let source ← loadU64 base 0
  let mint ← loadU64 base 8
  let dest ← loadU64 base 16
  let authority ← loadU64 base 24
  -- Header, metas, and infos for four base accounts and up to 32 trailing accounts.
  let buf ← stackAlloc (40 + (4 + MAX_TRANSFER_EXTRA_ACCOUNTS) * (16 + 56))
  let metas := buf + 40
  let infos := metas + 16 * (4 + MAX_TRANSFER_EXTRA_ACCOUNTS)
  CPI.writeMeta metas source 1 0
  CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) authority
  writeTransferExtras extra (metas + 64) (infos + 224) extraCount
  let count := 4 + extraCount
  CPI.writeInstruction buf (AccountView.keyPtr tokenProg) metas count (base + 32) 10
  let rc ← sysInvokeSignedC buf infos count signers (if signers == 0 then 0 else 1)
  SolanaM.require (rc == 0) rc

/-- Forward resolved trailing accounts in order, including the hook program and validation
    account when required. `extra` points to slots written by `writeTransferExtraAccount`.
    Pass zero for a transaction signer, or one C signer group for a PDA authority. -/
@[inline] def splTransferCheckedWithExtra (tokenProg source mint dest authority : AccountView)
    (amount : UInt64) (decimals : UInt8) (extra : Ptr) (extraCount : UInt64)
    (signers : Ptr := 0) : SolanaM Unit := do
  let base ← stackAlloc 48
  storeU64 base 0 source
  storeU64 base 8 mint
  storeU64 base 16 dest
  storeU64 base 24 authority
  storeU8 base 32 12
  storeU64 base 33 amount
  storeU8 base 41 decimals
  invokeTransferCheckedWithExtra tokenProg base extra extraCount signers

end LeanSVM.Token2022

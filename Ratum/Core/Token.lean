/-
  Ratum.Core.Token — Minimal SPL Token `Transfer` CPI and account/mint readers.
-/
import LeanSVM
import Ratum.Core.Errors
import Ratum.Core.Account
import Ratum.Core.Cpi

open LeanSVM

namespace Ratum.Core.Token

/-- SPL Token `Transfer` (instruction tag `3`): `src -> dst` for `amount`,
    signed by `authority` (and optional PDA `signers`/`nSigners`). -/
@[noinline] def transfer (tokenProgram src dst authority : AccountView)
    (amount signers nSigners : UInt64) : SolanaM Unit := do
  let l ← CpiList.new
  CpiList.set l 0 src true false
  CpiList.set l 1 dst true false
  CpiList.set l 2 authority false true
  let data ← stackAlloc 16
  storeU8 data 0 3
  storeU64 data 1 amount
  Cpi.invoke (Account.key tokenProgram) l 3 data 9 signers nSigners

namespace TokenAccount
  abbrev LEN : UInt64 := 165
  abbrev STATE_INITIALIZED : UInt8 := 1

  @[inline] def mint (acc : AccountView) : Ptr := Account.data acc
  @[inline] def owner (acc : AccountView) : Ptr := Account.data acc + 32
  @[inline] def amount (acc : AccountView) : SolanaM UInt64 := loadU64 (Account.data acc) 64
  /-- COption tag (u32) of the delegate at offset 72: 0 = None, 1 = Some. -/
  @[inline] def delegateTag (acc : AccountView) : SolanaM UInt32 := loadU32 (Account.data acc) 72
  /-- AccountState at offset 108: 0 = Uninitialized, 1 = Initialized, 2 = Frozen. -/
  @[inline] def state (acc : AccountView) : SolanaM UInt8 := loadU8 (Account.data acc) 108
  /-- COption tag (u32) of the close_authority at offset 129: 0 = None, 1 = Some. -/
  @[inline] def closeAuthorityTag (acc : AccountView) : SolanaM UInt32 := loadU32 (Account.data acc) 129
end TokenAccount

namespace Mint
  abbrev LEN : UInt64 := 82

  @[inline] def isInitializedByte (acc : AccountView) : SolanaM UInt8 := loadU8 (Account.data acc) 45
end Mint

end Ratum.Core.Token

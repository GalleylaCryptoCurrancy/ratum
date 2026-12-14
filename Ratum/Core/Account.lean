/-
  Ratum.Core.Account — Minimal account accessors and checks on `AccountView`.
-/
import LeanSVM
import Ratum.Core.Errors
import Ratum.Core.Ids

open LeanSVM

namespace Ratum.Core.Account

@[inline] def key (acc : AccountView) : Ptr := AccountView.keyPtr acc
@[inline] def owner (acc : AccountView) : Ptr := AccountView.ownerPtr acc
@[inline] def data (acc : AccountView) : Ptr := AccountView.dataPtr acc
@[inline] def dataLen (acc : AccountView) : SolanaM UInt64 := AccountView.dataLen acc
@[inline] def lamports (acc : AccountView) : SolanaM UInt64 := AccountView.lamports acc
@[inline] def isSigner (acc : AccountView) : SolanaM Bool := AccountView.isSigner acc
@[inline] def isWritable (acc : AccountView) : SolanaM Bool := AccountView.isWritable acc
@[inline] def isExecutable (acc : AccountView) : SolanaM Bool := AccountView.isExecutable acc

/-- Same 32-byte pubkey. -/
@[inline] def sameKey (a b : AccountView) : SolanaM Bool := pubkeyEq (key a) (key b)

/-- Owned by the System program. -/
@[inline] def isSystemOwned (acc : AccountView) : SolanaM Bool := Ids.isSYSTEM (owner acc)

/-- Owned by the SPL Token program. -/
@[inline] def isTokenOwned (acc : AccountView) : SolanaM Bool := Ids.isTOKEN (owner acc)

/-- Require `acc` is a signer, else `Unauthorized` (6004). -/
@[noinline] def requireSigner (acc : AccountView) : SolanaM Unit := do
  if !(← isSigner acc) then VaultErr.throw VaultErr.unauthorized

/-- Require `acc.key == SPL_TOKEN_PROGRAM_ID`, else `BadProgram` (6007). -/
@[noinline] def requireTokenProgram (acc : AccountView) : SolanaM Unit := do
  if !(← Ids.isTOKEN (key acc)) then VaultErr.throw VaultErr.badProgram

/-- Require `acc.key == SYSTEM_PROGRAM_ID`, else `BadProgram` (6007). -/
@[noinline] def requireSystemProgram (acc : AccountView) : SolanaM Unit := do
  if !(← Ids.isSYSTEM (key acc)) then VaultErr.throw VaultErr.badProgram

/-- Copy a 32-byte key from `src` to `dst`. -/
@[inline] def copyKey (dst src : Ptr) : SolanaM Unit := pubkeyCopy dst src

end Ratum.Core.Account

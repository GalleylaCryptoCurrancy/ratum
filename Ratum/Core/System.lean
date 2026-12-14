/-
  Ratum.Core.System — Minimal System Program `CreateAccount` CPI.
-/
import LeanSVM
import Ratum.Core.Account
import Ratum.Core.Cpi

open LeanSVM

namespace Ratum.Core.System

/-- `system_program::create_account(payer -> acc, lamports, space, ownerKey)`. -/
@[noinline] def createAccount (systemProgram payer acc : AccountView) (lamports space : UInt64)
    (ownerKey : Ptr) (signers nSigners : UInt64) : SolanaM Unit := do
  let l ← CpiList.new
  CpiList.set l 0 payer true true
  CpiList.set l 1 acc true true
  let data ← stackAlloc 56
  storeU32 data 0 0
  storeU64 data 4 lamports
  storeU64 data 12 space
  pubkeyCopy (data + 20) ownerKey
  Cpi.invoke (Account.key systemProgram) l 2 data 52 signers nSigners

end Ratum.Core.System

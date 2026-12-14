/-
  Ratum.Core.Rent — `Rent::get()?.minimum_balance(len)` via `sol_get_rent_sysvar`.
-/
import LeanSVM

open LeanSVM

namespace Ratum.Core.Rent

/-- `ACCOUNT_STORAGE_OVERHEAD`. -/
abbrev ACCOUNT_STORAGE_OVERHEAD : UInt64 := 128

/-- Compute rent-exempt minimum balance for `len` bytes.
    Supports exact exemption thresholds 2.0 (standard) and 1.0. -/
@[noinline] def minimumBalance (len : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 24
  let rc ← getRent buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  let perByte ← loadU64 buf 0
  let threshold ← loadU64 buf 8
  let base := (ACCOUNT_STORAGE_OVERHEAD + len) * perByte
  if threshold == 0x4000000000000000 then return base * 2
  else if threshold == 0x3ff0000000000000 then return base
  else SolanaM.fail Err.unsupportedSysvar

end Ratum.Core.Rent

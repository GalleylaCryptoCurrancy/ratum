/-
  Ratum.Core.Clock — `Clock::get()?.slot` via `sol_get_clock_sysvar`.
-/
import LeanSVM

open LeanSVM

namespace Ratum.Core.Clock

/-- Read `Clock::get()?.slot` (offset 0 of the 40-byte Clock sysvar). -/
@[noinline] def slot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 0

end Ratum.Core.Clock

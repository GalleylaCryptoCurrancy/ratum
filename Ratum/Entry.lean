/-
  Ratum.Entry — Solana SVM entrypoint and 2-way instruction dispatch (SPEC.md v0.2).
-/
import LeanSVM
import Ratum.Core
import Ratum.Layout
import Ratum.Instructions.InitVault
import Ratum.Instructions.Withdraw

open LeanSVM
open Ratum.Core
open Ratum.Instructions

namespace Ratum

@[noinline] def dispatch (ctx : Ctx) (d : UInt64) : SolanaM Unit := do
  if d == Disc.DISC_INIT then
    log "Instruction: Init"
    handleInit ctx
  else if d == Disc.DISC_WITHDRAW then
    log "Instruction: Withdraw"
    handleWithdraw ctx
  else
    VaultErr.throw VaultErr.badData

/-- Program entrypoint (compiled via `scripts/build.sh` to certified sBPF v3). -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let ctx ← Ctx.parse input
  let d ← Ctx.discriminator ctx
  dispatch ctx d

end Ratum

/-
  Ratum.Core.Errors — Custom error codes (6000–6007) per SPEC.md §4.
-/
import LeanSVM

open LeanSVM

namespace Ratum.Core

namespace VaultErr
  abbrev badData      : UInt64 := 6000
  abbrev badPda       : UInt64 := 6001
  abbrev alreadyInit  : UInt64 := 6002
  abbrev badVault     : UInt64 := 6003
  abbrev unauthorized : UInt64 := 6004
  abbrev locked       : UInt64 := 6005
  abbrev badToken     : UInt64 := 6006
  abbrev badProgram   : UInt64 := 6007

  /-- Log a human-readable error message for `code`. -/
  @[noinline] def logCode (code : UInt64) : SolanaM Unit := do
    if code == 6000 then log "RatumError: BadData (6000)"
    else if code == 6001 then log "RatumError: BadPda (6001)"
    else if code == 6002 then log "RatumError: AlreadyInit (6002)"
    else if code == 6003 then log "RatumError: BadVault (6003)"
    else if code == 6004 then log "RatumError: Unauthorized (6004)"
    else if code == 6005 then log "RatumError: Locked (6005)"
    else if code == 6006 then log "RatumError: BadToken (6006)"
    else if code == 6007 then log "RatumError: BadProgram (6007)"
    else pure ()

  /-- Log and fail with custom error `code`. -/
  @[inline] def throw (code : UInt64) : SolanaM α := do
    logCode code
    SolanaM.fail code

  /-- Require `cond`, else throw `code`. -/
  @[inline] def require (cond : Bool) (code : UInt64) : SolanaM Unit :=
    if cond then pure () else throw code
end VaultErr

end Ratum.Core

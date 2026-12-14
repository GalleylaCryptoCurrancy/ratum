/-
  Ratum.Core.Pda — Seed buffers and PDA derivation (`find_program_address` /
  `create_program_address`) for Ratum.

  Layout of a 504-byte `Seeds` buffer:
    +0    up to 16 seed descriptors `(ptr: u64, len: u64)` (`SolSignerSeed`)
    +256  bump byte
    +264  32-byte derived address
    +296  one `SolSignerSeedsC` `(seedsPtr, count)` for CPI signing
    +312  literal pool: 24 bytes for each seed index 0..7
-/
import LeanSVM
import Ratum.Core.Errors
import Ratum.Core.Account

open LeanSVM

namespace Ratum.Core

abbrev Seeds := Ptr

namespace Seeds

abbrev SIZE : UInt64 := 504
abbrev BUMP : UInt64 := 256
abbrev OUT : UInt64 := 264
abbrev SIGNER : UInt64 := 296
abbrev POOL : UInt64 := 312
abbrev MAX : UInt64 := 16

/-- New seed buffer on the caller's stack. -/
@[inline] def new : SolanaM Seeds := stackAlloc SIZE

/-- Signer seed buffers live on the zeroed per-invocation program heap after `Ctx`. -/
abbrev SIGNER_COUNT : Ptr := 0x300000800
abbrev SIGNER_ARENA : Ptr := 0x300000808
abbrev SIGNER_CAP : UInt64 := 60

/-- Allocate a heap-backed seed buffer for signing CPIs. -/
@[inline] def newSigner : SolanaM Seeds := do
  let n ← loadU64 SIGNER_COUNT 0
  SolanaM.require (n < SIGNER_CAP) Err.invalidSeeds
  storeU64 SIGNER_COUNT 0 (n + 1)
  return SIGNER_ARENA + n * SIZE

/-- Seed `i` is `len` bytes at `p`. -/
@[inline] def set (s : Seeds) (i p len : UInt64) : SolanaM Unit := do
  storeU64 s (i * 16) p
  storeU64 s (i * 16 + 8) len

/-- Seed `i` is a 32-byte pubkey at `p`. -/
@[inline] def key (s : Seeds) (i : UInt64) (p : Ptr) : SolanaM Unit := set s i p 32

/-- Seed `i` is a literal of `len <= 8` bytes given as an LE u64 word (pool slot `i < 8`). -/
@[inline] def lit8 (s : Seeds) (i len w0 : UInt64) : SolanaM Unit := do
  let p := s + POOL + i * 24
  storeU64 p 0 w0
  set s i p len

/-- Seed `i` is `v.to_le_bytes()` (8 bytes, pool slot `i < 8`). -/
@[inline] def u64 (s : Seeds) (i v : UInt64) : SolanaM Unit := do
  let p := s + POOL + i * 24
  storeU64 p 0 v
  set s i p 8

/-- Append `bump` as seed `n`. -/
@[inline] def setBump (s : Seeds) (n : UInt64) (bump : UInt8) : SolanaM Unit := do
  storeU8 s BUMP bump
  set s n (s + BUMP) 1

/-- Derived 32-byte address output buffer. -/
@[inline] def out (s : Seeds) : Ptr := s + OUT

/-- Build a 1-element `SolSignerSeedsC` array for `n` seeds plus `bump`. -/
@[inline] def signer (s : Seeds) (n : UInt64) (bump : UInt8) : SolanaM Ptr := do
  setBump s n bump
  storeU64 s SIGNER s
  storeU64 s (SIGNER + 8) (n + 1)
  return s + SIGNER

end Seeds

namespace Pda

/-- `create_program_address` over the first `count` seeds of `s`. -/
@[inline] def createRaw (s : Seeds) (count : UInt64) (programId : Ptr) : SolanaM Bool := do
  if count > Seeds.MAX then return false
  let rc ← createProgramAddress s (count &&& 31) programId (Seeds.out s)
  return rc == 0

/-- `create_program_address(seeds[..n] ++ [bump], programId)`. -/
@[inline] def create (s : Seeds) (n : UInt64) (bump : UInt8) (programId : Ptr) : SolanaM Bool := do
  Seeds.setBump s n bump
  createRaw s (n + 1) programId

/-- `find_program_address(seeds[..n], programId)`: writes `Seeds.out`, returns canonical bump. -/
@[inline] def find (s : Seeds) (n : UInt64) (programId : Ptr) : SolanaM UInt8 := do
  SolanaM.require (n < Seeds.MAX) Err.invalidSeeds
  let rc ← tryFindProgramAddress s (n &&& 15) programId (Seeds.out s) (s + Seeds.BUMP)
  SolanaM.require (rc == 0) Err.invalidSeeds
  loadU8 s Seeds.BUMP

/-- Derive canonical PDA via `find_program_address` and verify `acc.key == derived`,
    else throw `BadPda` (6001). Returns the canonical bump. -/
@[inline] def checkFind (acc : AccountView) (s : Seeds) (n : UInt64) (programId : Ptr) :
    SolanaM UInt8 := do
  let bump ← find s n programId
  if !(← pubkeyEq (Account.key acc) (Seeds.out s)) then
    VaultErr.throw VaultErr.badPda
  return bump

/-- Verify `acc.key == create_program_address(seeds[..n] ++ [bump], programId)`,
    else throw `BadPda` (6001). -/
@[inline] def check (acc : AccountView) (s : Seeds) (n : UInt64) (bump : UInt8) (programId : Ptr) :
    SolanaM Unit := do
  let ok ← create s n bump programId
  if !ok then VaultErr.throw VaultErr.badPda
  if !(← pubkeyEq (Account.key acc) (Seeds.out s)) then
    VaultErr.throw VaultErr.badPda

end Pda

end Ratum.Core

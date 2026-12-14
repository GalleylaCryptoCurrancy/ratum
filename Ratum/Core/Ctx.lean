/-
  Ratum.Core.Ctx — Instruction context parsed from the Solana SVM input buffer.

  Layout at `HEAP_START` (`0x300000000`):
    +0   number of accounts
    +8   pointer to instruction data
    +16  instruction data length
    +24  pointer to the 32-byte program id
    +32  table of `MAX_ACCOUNTS` account pointers (8 bytes each)
-/
import LeanSVM
import Ratum.Core.Errors
import Ratum.Core.Ids

open LeanSVM

namespace Ratum.Core

/-- Address of the context buffer built by `Ctx.parse`. -/
abbrev Ctx := Ptr

abbrev MAX_ACCOUNTS : UInt64 := 128
abbrev CTX_SIZE : UInt64 := 32 + 8 * MAX_ACCOUNTS

namespace Ctx

/-- Fill `table[i]` for each remaining account; returns the cursor after the last one. -/
def fillTable (table cursor slot remaining : UInt64) : SolanaM Ptr := do
  if h : remaining = 0 then
    return cursor
  else
    let dup ← rawLoadU8 cursor
    let acc ←
      if dup == ABI.nonDupMarker then do
        let dlen ← rawLoadU64 (cursor + ABI.accDataLenOffset)
        rawStoreU32 (cursor + ABI.accOrigDataLenOffset) dlen.toUInt32
        pure cursor
      else rawLoadU64 (table + dup.toUInt64 * 8)
    rawStoreU64 slot acc
    let next ← AccountView.nextCursor cursor
    fillTable table next (slot + 8) (remaining - 1)
termination_by remaining.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < remaining.toNat := by
    have hne : remaining.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (remaining - 1).toNat < remaining.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Start of the zeroed 32 KiB per-invocation program heap (`MM_HEAP_START`). -/
abbrev HEAP_START : Ptr := 0x300000000

/-- Parse the serialized SVM input buffer into the context table at `HEAP_START`. -/
@[inline] def parse (input : Ptr) : SolanaM Ctx := do
  let ctx : Ctx := HEAP_START
  let n ← loadU64 input 0
  SolanaM.require (n <= MAX_ACCOUNTS) Err.invalidArgument
  let after ← fillTable (ctx + 32) (input + 8) (ctx + 32) n
  let ixLen ← loadU64 after 0
  storeU64 ctx 0 n
  storeU64 ctx 8 (after + 8)
  storeU64 ctx 16 ixLen
  storeU64 ctx 24 (after + 8 + ixLen)
  return ctx

@[inline] def numAccounts (ctx : Ctx) : SolanaM UInt64 := loadU64 ctx 0
@[inline] def ixPtr (ctx : Ctx) : SolanaM Ptr := loadU64 ctx 8
@[inline] def ixLen (ctx : Ctx) : SolanaM UInt64 := loadU64 ctx 16
@[inline] def programId (ctx : Ctx) : SolanaM Ptr := loadU64 ctx 24

/-- Account `i`, or `Err.notEnoughAccountKeys` when fewer were passed. -/
@[noinline] def acc (ctx : Ctx) (i : UInt64) : SolanaM AccountView := do
  let n ← loadU64 ctx 0
  if i < n then loadU64 ctx (32 + i * 8)
  else SolanaM.fail Err.notEnoughAccountKeys

/-- First 8 instruction bytes as a little-endian u64; fails with `BadData` (6000)
    if instruction data is shorter than 8 bytes. -/
@[inline] def discriminator (ctx : Ctx) : SolanaM UInt64 := do
  let len ← ixLen ctx
  VaultErr.require (len >= 8) VaultErr.badData
  loadU64 (← ixPtr ctx) 0

end Ctx

end Ratum.Core

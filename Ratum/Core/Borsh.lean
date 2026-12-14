/-
  Ratum.Core.Borsh — Little-endian instruction argument readers and buffer writers.
-/
import LeanSVM
import Ratum.Core.Errors
import Ratum.Core.Ctx

open LeanSVM

namespace Ratum.Core

namespace Args

/-- Pointer to the first byte after the 8-byte instruction discriminator. -/
@[inline] def base (ctx : Ctx) : SolanaM Ptr := do return (← Ctx.ixPtr ctx) + 8

/-- Require exact total instruction data length (including 8-byte discriminator),
    else fail with `BadData` (6000). -/
@[noinline] def requireExactLen (ctx : Ctx) (expected : UInt64) : SolanaM Unit := do
  if (← Ctx.ixLen ctx) != expected then
    VaultErr.throw VaultErr.badData

@[inline] def u8 (ctx : Ctx) (off : UInt64) : SolanaM UInt8 := do loadU8 (← base ctx) off
@[inline] def u64 (ctx : Ctx) (off : UInt64) : SolanaM UInt64 := do loadU64 (← base ctx) off

end Args

namespace Buf

@[inline] def u8 (p off : UInt64) (v : UInt8) : SolanaM Unit := storeU8 p off v
@[inline] def u32 (p off : UInt64) (v : UInt32) : SolanaM Unit := storeU32 p off v
@[inline] def u64 (p off : UInt64) (v : UInt64) : SolanaM Unit := storeU64 p off v
@[inline] def pubkey (p off : UInt64) (src : Ptr) : SolanaM Unit := pubkeyCopy (p + off) src

end Buf

end Ratum.Core

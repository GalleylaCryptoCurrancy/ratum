/-
  Ratum.Core.Ids — Well-known Solana program IDs as four little-endian u64 words.
-/
import LeanSVM

open LeanSVM

namespace Ratum.Core.Ids

/-- True when the 32 bytes at `p` equal the words `w0..w3`. -/
@[noinline] def eqWords (p : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 p 0
  let b ← loadU64 p 8
  let c ← loadU64 p 16
  let d ← loadU64 p 24
  pure (a == w0 && b == w1 && c == w2 && d == w3)

-- System Program: `11111111111111111111111111111111`
namespace SYSTEM
  abbrev w0 : UInt64 := 0x0000000000000000
  abbrev w1 : UInt64 := 0x0000000000000000
  abbrev w2 : UInt64 := 0x0000000000000000
  abbrev w3 : UInt64 := 0x0000000000000000
end SYSTEM

@[inline] def isSYSTEM (p : Ptr) : SolanaM Bool :=
  eqWords p SYSTEM.w0 SYSTEM.w1 SYSTEM.w2 SYSTEM.w3

-- SPL Token Program: `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`
namespace TOKEN
  abbrev w0 : UInt64 := 0x93a165d7e1f6dd06
  abbrev w1 : UInt64 := 0xac79ebce46e1cbd9
  abbrev w2 : UInt64 := 0x91375b5fed85b41c
  abbrev w3 : UInt64 := 0xa900ff7e85f58c3a
end TOKEN

@[inline] def isTOKEN (p : Ptr) : SolanaM Bool :=
  eqWords p TOKEN.w0 TOKEN.w1 TOKEN.w2 TOKEN.w3

end Ratum.Core.Ids

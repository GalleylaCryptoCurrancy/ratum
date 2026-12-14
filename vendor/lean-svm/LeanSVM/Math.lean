/-
  LeanSVM.Math
  Overflow-safe 128-bit fixed-point arithmetic and integer square root for Solana DeFi
  (AMMs, Lending protocols, Dutch Auctions, Bonding Curves).
  Zero heap allocations, zero external dependencies, with kernel-checked Lean 4 theorems.
-/
import LeanSVM.Types
import LeanSVM.Runtime
import LeanSVM.Input

namespace LeanSVM.Math

/-- Normalize a nonzero 64-bit divisor `v` into `(s, vn)` with `0 ≤ s ≤ 63`,
    `vn = v * 2^s < 2^64`, and `2^63 ≤ vn` (MSB set), in 6 loop-free straight-line steps. -/
@[inline] private def div128Normalize (v : UInt64) : UInt64 × UInt64 :=
  let (s, x) := if v < 0x100000000 then ((32 : UInt64), v <<< 32) else (0, v)
  let (s, x) := if x < 0x1000000000000 then (s + 16, x <<< 16) else (s, x)
  let (s, x) := if x < 0x100000000000000 then (s + 8, x <<< 8) else (s, x)
  let (s, x) := if x < 0x1000000000000000 then (s + 4, x <<< 4) else (s, x)
  let (s, x) := if x < 0x4000000000000000 then (s + 2, x <<< 2) else (s, x)
  let (s, x) := if x < 0x8000000000000000 then (s + 1, x <<< 1) else (s, x)
  (s, x)

/-- One base-`2^32` quotient digit of Knuth Algorithm D (`uHi < vn`, `uLo < 2^32`, `2^63 ≤ vn`):
    computes `(q, rem)` where `uHi * 2^32 + uLo = q * vn + rem`, `q < 2^32`, and `rem < vn`.
    Uses one native 64-bit `/` and `%` by `vn1 = vn >>> 32`, at most two `-1` correction steps
    (Knuth's theorem: `q ≤ qhat ≤ q + 2`), and exact wrapping `UInt64` remainder. -/
@[inline] private def div128Digit (uHi uLo vn vn1 vn0 : UInt64) : UInt64 × UInt64 :=
  let b32 : UInt64 := 0x100000000
  let qhat := uHi / vn1
  let rhat := uHi % vn1
  let (qhat, rhat) :=
    if qhat >= b32 || qhat * vn0 > (rhat <<< 32) + uLo then
      (qhat - 1, rhat + vn1)
    else
      (qhat, rhat)
  let qhat :=
    if rhat < b32 && (qhat >= b32 || qhat * vn0 > (rhat <<< 32) + uLo) then
      qhat - 1
    else
      qhat
  let rem := (uHi <<< 32) + uLo - qhat * vn
  (qhat, rem)

/-- Loop-free 128-bit ÷ 64-bit unsigned division (Knuth Algorithm D / Hacker's Delight `divlu`,
    2 × 32-bit quotient digits in base `2^32`).
    For any `hi < v`, computes exact `⌊(hi * 2^64 + lo) / v⌋` with zero loops. -/
@[inline] def div128 (hi lo v : UInt64) : UInt64 :=
  let mask32 : UInt64 := 0xFFFFFFFF
  let (s, vn) := div128Normalize v
  let un2 := if s == 0 then hi else (hi <<< s) ||| (lo >>> (64 - s))
  let un10 := lo <<< s
  let vn1 := vn >>> 32
  let vn0 := vn &&& mask32
  let un1 := un10 >>> 32
  let un0 := un10 &&& mask32
  let (q1, r1) := div128Digit un2 un1 vn vn1 vn0
  let (q0, _) := div128Digit r1 un0 vn vn1 vn0
  (q1 <<< 32) ||| q0

/-- Outlined 128-bit slow path for `mulDiv64`: writes quotient to `outPtr` or fails with overflow.
    Compiled ONCE per binary (shared across all `mulDiv64` call sites!). -/
@[noinline] private def mulDiv128Slow (a b denom outPtr : UInt64) : SolanaM Unit := do
  let mask32 : UInt64 := 0xFFFFFFFF
  let aLo := a &&& mask32
  let aHi := a >>> 32
  let bLo := b &&& mask32
  let bHi := b >>> 32

  let p0 := aLo * bLo
  let p1 := aLo * bHi
  let p2 := aHi * bLo
  let p3 := aHi * bHi

  let mid := (p0 >>> 32) + (p1 &&& mask32) + (p2 &&& mask32)
  let lo := (p0 &&& mask32) ||| (mid <<< 32)
  let hi := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

  if hi == 0 then
    rawStoreU64 outPtr (lo / denom)
  else
    SolanaM.require (hi < denom) Err.arithmeticOverflow
    rawStoreU64 outPtr (div128 hi lo denom)

/-- Exact overflow-free `⌊(a * b) / denom⌋` using full 128-bit intermediate precision!
    - Fast path (`(a ||| b) <= 0xFFFFFFFF`): single `mul64` + `div64`!
    - Full 128-bit path: calls shared `mulDiv128Slow`.
    Automatically outlined once per binary by `lean-svm` when called multiple times! -/
def mulDiv64 (a b denom : UInt64) : SolanaM UInt64 := do
  SolanaM.require (denom != 0) Err.arithmeticOverflow
  if a == 0 || b == 0 then
    return 0
  if (a ||| b) <= 0xFFFFFFFF then
    return (a * b) / denom
  else
    let outBuf ← stackAlloc 8
    mulDiv128Slow a b denom outBuf
    rawLoadU64 outBuf

/-- Ceiling division version `⌈(a * b) / denom⌉` (useful for protocol-favorable rounding). -/
def mulDiv64Ceil (a b denom : UInt64) : SolanaM UInt64 := do
  SolanaM.require (denom != 0) Err.arithmeticOverflow
  if a == 0 || b == 0 then
    return 0
  let q ← mulDiv64 a b denom
  -- Check if `(a * b) % denom != 0` via fast check when `a|b <= 0xFFFFFFFF` or conservative check
  if (a ||| b) <= 0xFFFFFFFF then
    if (a * b) % denom == 0 then return q
    else checkedAdd64 q 1
  else
    -- For large values, check `q * denom` vs `a * b` mod 2^64 (sufficient since remainder < denom)
    if q * denom == a * b then return q
    else checkedAdd64 q 1

/-- Newton-Raphson integer square root loop (converges within `fuel = 32` for every `UInt64`;
    at most 16 lowering steps / 17 iterations proved, exact worst-case 13 lowering steps at
    `x = 2^48 - 1` and `x = 2^64 - 1`). -/
private def isqrtLoop (x y : UInt64) (fuel : UInt64) : UInt64 :=
  if h : fuel = 0 then
    y
  else
    let next := (y + x / y) >>> 1
    if next >= y then
      y
    else
      isqrtLoop x next (fuel - 1)
termination_by fuel.toNat
decreasing_by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hpos : 0 < fuel.toNat := by
    have hne : fuel.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp (by rw [hz]; rfl))
    omega
  change (fuel - 1).toNat < fuel.toNat
  rw [UInt64.toNat_sub_of_le, h1]
  · omega
  · exact UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)

/-- Exact floor integer square root `⌊√x⌋` for any `UInt64` (0 heap, 0 stack). -/
@[noinline] def isqrt64 (x : UInt64) : UInt64 :=
  if x <= 1 then x
  else
    -- Fast initial upper-bound guess via bit-length halving
    let g0 :=
      if x >= 0x100000000 then
        if x >= 0x1000000000000 then (x >>> 24) + 1
        else (x >>> 16) + 1
      else
        if x >= 0x10000 then (x >>> 8) + 1
        else (x >>> 1) + 1
    isqrtLoop x g0 32

/-! ### Formal Verification Theorems -/

/-- Formal theorem: `mulDiv64` rejects division by zero with `Err.arithmeticOverflow`. -/
theorem mulDiv64_div_zero (a b : UInt64) (s : SvmState) :
    SolanaM.runEntry (do let _ ← mulDiv64 a b 0; pure ()) s = (Err.arithmeticOverflow, s) := by
  unfold SolanaM.runEntry mulDiv64
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]

/-- Formal theorem: `mulDiv64` on 32-bit operands computes exact `(a * b) / denom` without overflow. -/
theorem mulDiv64_fast_exact (a b denom : UInt64) (s : SvmState)
    (hd : denom ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hsmall : (a ||| b) ≤ 0xFFFFFFFF) :
    mulDiv64 a b denom s = .ok ((a * b) / denom) s := by
  unfold mulDiv64
  have h1 : (denom != 0) = true := bne_iff_ne.mpr hd
  have h2 : (a == 0 || b == 0) = false := by
    simp [beq_eq_false_iff_ne, ha, hb]
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require,
    h1, h2, hsmall, ↓reduceIte, Bool.false_eq_true]

/-! ### Exact 128-Bit `mulDiv64` / `mulDiv64Ceil` Arithmetic & Memory-Frame Proofs -/

private theorem u64_and_mask32_toNat (x : UInt64) :
    (x &&& 0xFFFFFFFF).toNat = x.toNat % 4294967296 := by
  have h : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
    rw [UInt64.toNat_and]
    change x.toNat &&& (2 ^ 32 - 1) = x.toNat % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32
  simpa using h

private theorem u64_rsh32_toNat (x : UInt64) :
    (x >>> 32).toNat = x.toNat / 4294967296 := by
  rw [UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem u64_rsh_toNat (x s : UInt64) (hs : s.toNat < 64) :
    (x >>> s).toNat = x.toNat / 2 ^ s.toNat := by
  rw [UInt64.toNat_shiftRight]
  change x.toNat >>> (s.toNat % 64) = x.toNat / 2 ^ s.toNat
  rw [Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

private theorem u64_lsh_toNat (x s : UInt64) (hs : s.toNat < 64) :
    (x <<< s).toNat = (x.toNat * 2 ^ s.toNat) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft]
  change (x.toNat <<< (s.toNat % 64)) % 2 ^ 64 = (x.toNat * 2 ^ s.toNat) % 2 ^ 64
  rw [Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq]

private theorem u64_lsh_or_of_lt (x y s : UInt64) (hs : s.toNat < 64) (hy : y.toNat < 2 ^ s.toNat) :
    ((x <<< s) ||| y) = (x <<< s) + y := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_or, UInt64.toBitVec_add]
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases hlt : i < s.toNat
  · have hmod : s.toNat % 64 = s.toNat := Nat.mod_eq_of_lt hs
    simp [hmod, show ¬ (s.toNat ≤ i) by omega]
  · have hyBit : y.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    simp [hyBit]

private theorem u64_lsh32_or_of_lt (x y : UInt64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    ((x <<< 32) ||| y).toNat = x.toNat * 2 ^ 32 + y.toNat := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  rw [u64_lsh_or_of_lt x y 32 (by rw [h32]; omega) (by rw [h32]; exact hy),
      UInt64.toNat_add, u64_lsh_toNat x 32 (by rw [h32]; omega), h32,
      Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 32 + y.toNat < 2 ^ 64)]

private theorem mul_lt_2p64_of_lt_2p32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    x * y < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)) (by decide)

private theorem u64_or_low32_high32 (x y : UInt64) :
    ((x &&& (0xFFFFFFFF : UInt64)) ||| (y <<< 32)) = (x &&& (0xFFFFFFFF : UInt64)) + (y <<< 32) := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_or, UInt64.toBitVec_add]
  symm
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h32 : i < 32
  · simp [h32]
  · have hmask : (4294967295#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have hpow : 4294967295 < 2 ^ i :=
        Nat.lt_of_lt_of_le (by decide : 4294967295 < 2 ^ 32)
          (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 32 ≤ i))
      simp [hi, Nat.testBit_lt_two_pow hpow]
    simp [h32, hmask]

private theorem u64_or_le_u32_left (a b : UInt64) (h : (a ||| b) ≤ 0xFFFFFFFF) : a ≤ 0xFFFFFFFF := by
  have hlt : (a ||| b).toNat < 2 ^ 32 := by
    have := UInt64.le_iff_toNat_le.mp h
    have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
    omega
  have ha : a.toNat < 2 ^ 32 := Classical.byContradiction fun hge => by
    have hge' : 2 ^ 32 ≤ a.toNat := Nat.le_of_not_lt hge
    have hlog : Nat.log2 a.toNat ≥ 32 := (Nat.le_log2 (by omega)).mpr hge'
    have htb : (a.toNat ||| b.toNat).testBit (Nat.log2 a.toNat) = true := by
      rw [Nat.testBit_or, Nat.testBit_log2 (by omega)]; rfl
    have htb0 : (a.toNat ||| b.toNat).testBit (Nat.log2 a.toNat) = false := by
      apply Nat.testBit_lt_two_pow
      have hor : (a ||| b).toNat = a.toNat ||| b.toNat := UInt64.toNat_or a b
      rw [← hor]
      exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega : 0 < 2) hlog)
    rw [htb] at htb0; cases htb0
  exact UInt64.le_iff_toNat_le.mpr (by
    have hmax : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
    omega)

private theorem u64_or_le_u32_right (a b : UInt64) (h : (a ||| b) ≤ 0xFFFFFFFF) : b ≤ 0xFFFFFFFF := by
  have hcomm : b ||| a = a ||| b := by
    apply UInt64.toBitVec_inj.mp; exact BitVec.or_comm b.toBitVec a.toBitVec
  exact u64_or_le_u32_left b a (by rwa [hcomm])

private theorem mul128_split_exact (a b : UInt64) :
    let mask32 : UInt64 := 0xFFFFFFFF
    let aLo := a &&& mask32
    let aHi := a >>> 32
    let bLo := b &&& mask32
    let bHi := b >>> 32
    let p0 := aLo * bLo
    let p1 := aLo * bHi
    let p2 := aHi * bLo
    let p3 := aHi * bHi
    let mid := (p0 >>> 32) + (p1 &&& mask32) + (p2 &&& mask32)
    let lo := (p0 &&& mask32) ||| (mid <<< 32)
    let hi := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
    hi.toNat * 18446744073709551616 + lo.toNat = a.toNat * b.toNat := by
  dsimp only
  let mask32 : UInt64 := 0xFFFFFFFF
  have haLo : (a &&& mask32).toNat = a.toNat % 2 ^ 32 := u64_and_mask32_toNat a
  have haHi : (a >>> 32).toNat = a.toNat / 2 ^ 32 := u64_rsh32_toNat a
  have hbLo : (b &&& mask32).toNat = b.toNat % 2 ^ 32 := u64_and_mask32_toNat b
  have hbHi : (b >>> 32).toNat = b.toNat / 2 ^ 32 := u64_rsh32_toNat b
  have haLt : a.toNat < 2 ^ 64 := a.toNat_lt
  have hbLt : b.toNat < 2 ^ 64 := b.toNat_lt
  have haHiLt : a.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have hbHiLt : b.toNat / 2 ^ 32 < 2 ^ 32 := by omega
  have haLoLt : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hbLoLt : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let P0 : UInt64 := (a &&& mask32) * (b &&& mask32)
  let P1 : UInt64 := (a &&& mask32) * (b >>> 32)
  let P2 : UInt64 := (a >>> 32) * (b &&& mask32)
  let P3 : UInt64 := (a >>> 32) * (b >>> 32)
  have hp0 : P0.toNat = (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    show ((a &&& mask32) * (b &&& mask32)).toNat = _
    rw [UInt64.toNat_mul, haLo, hbLo, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haLoLt hbLoLt)]
  have hp1 : P1.toNat = (a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    show ((a &&& mask32) * (b >>> 32)).toNat = _
    rw [UInt64.toNat_mul, haLo, hbHi, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haLoLt hbHiLt)]
  have hp2 : P2.toNat = (a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    show ((a >>> 32) * (b &&& mask32)).toNat = _
    rw [UInt64.toNat_mul, haHi, hbLo, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haHiLt hbLoLt)]
  have hp3 : P3.toNat = (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    show ((a >>> 32) * (b >>> 32)).toNat = _
    rw [UInt64.toNat_mul, haHi, hbHi, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 haHiLt hbHiLt)]
  have hP0lt : P0.toNat < 2 ^ 64 := P0.toNat_lt
  have hP1lt : P1.toNat < 2 ^ 64 := P1.toNat_lt
  have hP2lt : P2.toNat < 2 ^ 64 := P2.toNat_lt
  let MID : UInt64 := (P0 >>> 32) + (P1 &&& mask32) + (P2 &&& mask32)
  have hmid : MID.toNat = P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 + P2.toNat % 2 ^ 32 := by
    show ((P0 >>> 32) + (P1 &&& mask32) + (P2 &&& mask32)).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add, u64_rsh32_toNat, u64_and_mask32_toNat, u64_and_mask32_toNat]
    have h1 : P0.toNat / 2 ^ 32 + P1.toNat % 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt]; omega
  have hlo : ((P0 &&& mask32) ||| (MID <<< 32)).toNat =
      P0.toNat % 2 ^ 32 + (MID.toNat % 2 ^ 32) * 2 ^ 32 := by
    have hshift : (MID <<< 32).toNat = (MID.toNat % 2 ^ 32) * 2 ^ 32 := by
      rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]
      conv => lhs; rw [show (18446744073709551616 : Nat) = 4294967296 * 4294967296 by decide]
      rw [Nat.mul_comm MID.toNat, Nat.mul_mod_mul_left, Nat.mul_comm]
    rw [u64_or_low32_high32 P0 MID, UInt64.toNat_add, u64_and_mask32_toNat, hshift, Nat.mod_eq_of_lt]
    have h1 : P0.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h2 : MID.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hhi : (P3 + (P1 >>> 32) + (P2 >>> 32) + (MID >>> 32)).toNat =
      P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 + MID.toNat / 2 ^ 32 := by
    have hP3b : P3.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp3]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haHiLt) (Nat.le_pred_of_lt hbHiLt)
    have hP1m : P1.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp1]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haLoLt) (Nat.le_pred_of_lt hbHiLt)
    have hP2m : P2.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
      rw [hp2]; exact Nat.mul_le_mul (Nat.le_pred_of_lt haHiLt) (Nat.le_pred_of_lt hbLoLt)
    have hP1b : P1.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have hP2b : P2.toNat / 2 ^ 32 ≤ 2 ^ 32 - 2 := by omega
    have hMIDb : MID.toNat / 2 ^ 32 ≤ 2 := by rw [hmid]; omega
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add,
        u64_rsh32_toNat, u64_rsh32_toNat, u64_rsh32_toNat]
    have s1 : P3.toNat + P1.toNat / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt s1]
    have s2 : P3.toNat + P1.toNat / 2 ^ 32 + P2.toNat / 2 ^ 32 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt s2, Nat.mod_eq_of_lt]; omega
  change (P3 + (P1 >>> 32) + (P2 >>> 32) + (MID >>> 32)).toNat * 18446744073709551616 +
      ((P0 &&& mask32) ||| (MID <<< 32)).toNat = a.toNat * b.toNat
  rw [hhi, hlo]
  have hab : a.toNat * b.toNat =
      P3.toNat * 18446744073709551616 + (P1.toNat + P2.toNat) * 4294967296 + P0.toNat := by
    have haD : a.toNat = (a.toNat / 2 ^ 32) * 2 ^ 32 + a.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' a.toNat (2 ^ 32)).symm
    have hbD : b.toNat = (b.toNat / 2 ^ 32) * 2 ^ 32 + b.toNat % 2 ^ 32 :=
      (Nat.div_add_mod' b.toNat (2 ^ 32)).symm
    rw [hp0, hp1, hp2, hp3]
    conv => lhs; rw [haD, hbD]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    have h1 : 2 ^ 32 * (b.toNat / 2 ^ 32 * 2 ^ 32) = (b.toNat / 2 ^ 32) * 18446744073709551616 := by
      rw [Nat.mul_comm (2 ^ 32), Nat.mul_assoc]
    have h2 : 2 ^ 32 * (b.toNat % 2 ^ 32) = (b.toNat % 2 ^ 32) * 2 ^ 32 := Nat.mul_comm _ _
    rw [h1, h2]
    simp only [← Nat.mul_assoc]
    omega
  rw [hab]
  have hP0d : P0.toNat = (P0.toNat / 4294967296) * 4294967296 + P0.toNat % 4294967296 :=
    (Nat.div_add_mod' P0.toNat 4294967296).symm
  have hP1d : P1.toNat = (P1.toNat / 4294967296) * 4294967296 + P1.toNat % 4294967296 :=
    (Nat.div_add_mod' P1.toNat 4294967296).symm
  have hP2d : P2.toNat = (P2.toNat / 4294967296) * 4294967296 + P2.toNat % 4294967296 :=
    (Nat.div_add_mod' P2.toNat 4294967296).symm
  have hMIDd : MID.toNat = (MID.toNat / 4294967296) * 4294967296 + MID.toNat % 4294967296 :=
    (Nat.div_add_mod' MID.toNat 4294967296).symm
  have hmid' : MID.toNat = P0.toNat / 4294967296 + P1.toNat % 4294967296 + P2.toNat % 4294967296 := hmid
  omega

/-- Single normalization step for `div128Normalize`: doubles the guaranteed MSB position from
    `2^(64 - 2*k)` to `2^(64 - k)` while preserving `x = v * 2^s` and `s ≤ 64 - k`. -/
private theorem div128Normalize_step (v s x thresh kU : UInt64) (k : Nat)
    (hk : 1 ≤ k ∧ 2 * k ≤ 64)
    (hkU : kU.toNat = k)
    (hThresh : thresh.toNat = 2 ^ (64 - k))
    (hs : s.toNat ≤ 64 - 2 * k)
    (hxLo : 2 ^ (64 - 2 * k) ≤ x.toNat)
    (hxEq : x.toNat = v.toNat * 2 ^ s.toNat) :
    let res := if x < thresh then (s + kU, x <<< kU) else (s, x)
    res.1.toNat ≤ 64 - k ∧
    2 ^ (64 - k) ≤ res.2.toNat ∧
    res.2.toNat = v.toNat * 2 ^ res.1.toNat := by
  dsimp only
  by_cases hlt : x < thresh
  · simp only [hlt, ↓reduceIte]
    have hxLt : x.toNat < 2 ^ (64 - k) := by rw [← hThresh]; exact UInt64.lt_iff_toNat_lt.mp hlt
    have hsAdd : (s + kU).toNat = s.toNat + k := by
      rw [UInt64.toNat_add, hkU, Nat.mod_eq_of_lt (by omega : s.toNat + k < 2 ^ 64)]
    have hPow64 : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hPowLo : 2 ^ (64 - 2 * k) * 2 ^ k = 2 ^ (64 - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hxMulLt : x.toNat * 2 ^ k < 2 ^ 64 := by
      rw [← hPow64]; exact Nat.mul_lt_mul_of_pos_right hxLt (Nat.pow_pos (by decide))
    have hxLsh : (x <<< kU).toNat = x.toNat * 2 ^ k := by
      rw [u64_lsh_toNat x kU (by rw [hkU]; omega), hkU, Nat.mod_eq_of_lt hxMulLt]
    refine ⟨by rw [hsAdd]; omega, ?_, ?_⟩
    · rw [hxLsh, ← hPowLo]; exact Nat.mul_le_mul_right (2 ^ k) hxLo
    · rw [hxLsh, hsAdd, hxEq, Nat.mul_assoc, ← Nat.pow_add]
  · simp only [hlt, ↓reduceIte]
    have hxGe : 2 ^ (64 - k) ≤ x.toNat := by
      have hnot : ¬ (x.toNat < thresh.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    exact ⟨by omega, hxGe, hxEq⟩

/-- Normalization specification: for any `v > 0`, `div128Normalize v = (s, vn)` satisfies
    `s ≤ 63`, `2^63 ≤ vn < 2^64`, and `vn = v * 2^s`. -/
private theorem div128Normalize_spec (v : UInt64) (hv : 0 < v.toNat) :
    (div128Normalize v).1.toNat ≤ 63 ∧
    2 ^ 63 ≤ (div128Normalize v).2.toNat ∧
    (div128Normalize v).2.toNat = v.toNat * 2 ^ (div128Normalize v).1.toNat := by
  unfold div128Normalize
  dsimp only
  have h1 := div128Normalize_step v 0 v 0x100000000 32 32 (by decide) rfl (by decide)
    (by decide) (by omega) (by simp)
  have h1' :
      (if v < 0x100000000 then ((32 : UInt64), v <<< 32) else (0, v)).1.toNat ≤ 32 ∧
      2 ^ 32 ≤ (if v < 0x100000000 then ((32 : UInt64), v <<< 32) else (0, v)).2.toNat ∧
      (if v < 0x100000000 then ((32 : UInt64), v <<< 32) else (0, v)).2.toNat =
        v.toNat * 2 ^ (if v < 0x100000000 then ((32 : UInt64), v <<< 32) else (0, v)).1.toNat := by
    have h032 : (0 : UInt64) + 32 = 32 := rfl
    simpa only [h032] using h1
  let p1 := if v < 0x100000000 then ((32 : UInt64), v <<< 32) else (0, v)
  have h2 := div128Normalize_step v p1.1 p1.2 0x1000000000000 16 16 (by decide) rfl (by decide)
    h1'.1 h1'.2.1 h1'.2.2
  let p2 := if p1.2 < 0x1000000000000 then (p1.1 + 16, p1.2 <<< 16) else (p1.1, p1.2)
  have h3 := div128Normalize_step v p2.1 p2.2 0x100000000000000 8 8 (by decide) rfl (by decide)
    h2.1 h2.2.1 h2.2.2
  let p3 := if p2.2 < 0x100000000000000 then (p2.1 + 8, p2.2 <<< 8) else (p2.1, p2.2)
  have h4 := div128Normalize_step v p3.1 p3.2 0x1000000000000000 4 4 (by decide) rfl (by decide)
    h3.1 h3.2.1 h3.2.2
  let p4 := if p3.2 < 0x1000000000000000 then (p3.1 + 4, p3.2 <<< 4) else (p3.1, p3.2)
  have h5 := div128Normalize_step v p4.1 p4.2 0x4000000000000000 2 2 (by decide) rfl (by decide)
    h4.1 h4.2.1 h4.2.2
  let p5 := if p4.2 < 0x4000000000000000 then (p4.1 + 2, p4.2 <<< 2) else (p4.1, p4.2)
  exact div128Normalize_step v p5.1 p5.2 0x8000000000000000 1 1 (by decide) rfl (by decide)
    h5.1 h5.2.1 h5.2.2

/-- 128-bit left shift by `s ≤ 63` preserves `un2 < vn` and exact scaled value
    `un2 * 2^64 + un10 = (hi * 2^64 + lo) * 2^s`. -/
private theorem div128_shift_spec (hi lo v s vn : UInt64)
    (hhi : hi.toNat < v.toNat) (hs : s.toNat ≤ 63) (hvn : vn.toNat = v.toNat * 2 ^ s.toNat) :
    let un2 := if s == 0 then hi else (hi <<< s) ||| (lo >>> (64 - s))
    let un10 := lo <<< s
    un2.toNat < vn.toNat ∧
    un2.toNat * 2 ^ 64 + un10.toNat = (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ s.toNat := by
  dsimp only
  by_cases hs0 : (s == 0) = true
  · have hEq0 : s = 0 := beq_iff_eq.mp hs0
    subst hEq0
    have hl0 : (lo <<< (0 : UInt64)).toNat = lo.toNat := by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      rw [u64_lsh_toNat lo 0 (by decide), h0, Nat.pow_zero, Nat.mul_one]
      exact Nat.mod_eq_of_lt lo.toNat_lt
    simp only [beq_self_eq_true, ↓reduceIte, hl0]
    have hvn' : vn.toNat = v.toNat := by simpa using hvn
    exact ⟨by omega, by simp⟩
  · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
    have hsPos : 1 ≤ s.toNat := by
      have hne : s ≠ 0 := fun h => hs0 (beq_iff_eq.mpr h)
      have hne0 : s.toNat ≠ 0 := fun h => hne (UInt64.toNat_inj.mp h)
      omega
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have hSub : (64 - s).toNat = 64 - s.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h64]; omega)), h64]
    have hPow64 : 2 ^ (64 - s.toNat) * 2 ^ s.toNat = 2 ^ 64 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hLoTop : (lo >>> (64 - s)).toNat = lo.toNat / 2 ^ (64 - s.toNat) := by
      rw [u64_rsh_toNat lo (64 - s) (by omega), hSub]
    have hLoTopLt : (lo >>> (64 - s)).toNat < 2 ^ s.toNat := by
      rw [hLoTop]
      apply Nat.div_lt_of_lt_mul
      rw [hPow64]
      exact lo.toNat_lt
    have hHiMulLt : hi.toNat * 2 ^ s.toNat < 2 ^ 64 := by
      have h1 : hi.toNat * 2 ^ s.toNat < v.toNat * 2 ^ s.toNat :=
        Nat.mul_lt_mul_of_pos_right hhi (Nat.pow_pos (by decide))
      have hvnLt := vn.toNat_lt
      omega
    have hHiLsh : (hi <<< s).toNat = hi.toNat * 2 ^ s.toNat := by
      rw [u64_lsh_toNat hi s (by omega), Nat.mod_eq_of_lt hHiMulLt]
    have hSumLtVn : hi.toNat * 2 ^ s.toNat + (lo >>> (64 - s)).toNat < vn.toNat := by
      have hle : (hi.toNat + 1) * 2 ^ s.toNat ≤ v.toNat * 2 ^ s.toNat :=
        Nat.mul_le_mul_right (2 ^ s.toNat) hhi
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    have hUn2 : ((hi <<< s) ||| (lo >>> (64 - s))).toNat =
        hi.toNat * 2 ^ s.toNat + lo.toNat / 2 ^ (64 - s.toNat) := by
      rw [u64_lsh_or_of_lt hi (lo >>> (64 - s)) s (by omega) hLoTopLt,
          UInt64.toNat_add, hHiLsh,
          Nat.mod_eq_of_lt (Nat.lt_trans hSumLtVn vn.toNat_lt), hLoTop]
    have hUn10 : (lo <<< s).toNat = (lo.toNat % 2 ^ (64 - s.toNat)) * 2 ^ s.toNat := by
      rw [u64_lsh_toNat lo s (by omega)]
      conv => lhs; rw [← hPow64, Nat.mul_comm lo.toNat, Nat.mul_comm (2 ^ (64 - s.toNat)),
        Nat.mul_mod_mul_left, Nat.mul_comm]
    refine ⟨by rw [hUn2, ← hLoTop]; exact hSumLtVn, ?_⟩
    rw [hUn2, hUn10, Nat.add_mul, Nat.add_mul]
    have hLoSplit : lo.toNat =
        (lo.toNat / 2 ^ (64 - s.toNat)) * 2 ^ (64 - s.toNat) + lo.toNat % 2 ^ (64 - s.toNat) :=
      (Nat.div_add_mod' lo.toNat (2 ^ (64 - s.toNat))).symm
    have hHiTerm : hi.toNat * 2 ^ s.toNat * 2 ^ 64 = hi.toNat * 2 ^ 64 * 2 ^ s.toNat := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s.toNat) (2 ^ 64), ← Nat.mul_assoc]
    have hLoTerm : (lo.toNat / 2 ^ (64 - s.toNat)) * 2 ^ 64 +
        (lo.toNat % 2 ^ (64 - s.toNat)) * 2 ^ s.toNat = lo.toNat * 2 ^ s.toNat := by
      calc (lo.toNat / 2 ^ (64 - s.toNat)) * 2 ^ 64 + (lo.toNat % 2 ^ (64 - s.toNat)) * 2 ^ s.toNat
          = (lo.toNat / 2 ^ (64 - s.toNat)) * (2 ^ (64 - s.toNat) * 2 ^ s.toNat) +
              (lo.toNat % 2 ^ (64 - s.toNat)) * 2 ^ s.toNat := by rw [hPow64]
        _ = ((lo.toNat / 2 ^ (64 - s.toNat)) * 2 ^ (64 - s.toNat) +
              lo.toNat % 2 ^ (64 - s.toNat)) * 2 ^ s.toNat := by rw [Nat.add_mul, Nat.mul_assoc]
        _ = lo.toNat * 2 ^ s.toNat := by rw [← hLoSplit]
    rw [hHiTerm, Nat.add_assoc, hLoTerm]

/-- Fundamental Knuth Algorithm D identity:
    whenever `uHi = qh * vn1 + rh` and `vn = vn1 * B + vn0`,
    `(uHi * B + uLo) + qh * vn0 = qh * vn + (rh * B + uLo)`. -/
private theorem knuth_key_identity {uHi uLo vn vn1 vn0 qh rh B : Nat}
    (hvn : vn = vn1 * B + vn0) (hinv : uHi = qh * vn1 + rh) :
    (uHi * B + uLo) + qh * vn0 = qh * vn + (rh * B + uLo) := by
  rw [hvn, hinv, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
  omega

/-- Exact over-estimate criterion: `q < qh ↔ rh * B + uLo < qh * vn0`. -/
private theorem knuth_gt_iff {uHi uLo vn vn1 vn0 qh rh B : Nat}
    (hvnPos : 0 < vn) (hvn : vn = vn1 * B + vn0) (hinv : uHi = qh * vn1 + rh) :
    (uHi * B + uLo) / vn < qh ↔ rh * B + uLo < qh * vn0 := by
  have hId := knuth_key_identity (uLo := uLo) hvn hinv
  have hDiv := Nat.div_add_mod' (uHi * B + uLo) vn
  have hMod := Nat.mod_lt (uHi * B + uLo) hvnPos
  constructor
  · intro hlt
    have hGe : ((uHi * B + uLo) / vn + 1) * vn ≤ qh * vn := Nat.mul_le_mul_right vn hlt
    rw [Nat.add_mul, Nat.one_mul] at hGe
    omega
  · intro hlt
    have hGt : uHi * B + uLo < qh * vn := by omega
    by_cases hq : (uHi * B + uLo) / vn < qh
    · exact hq
    · exfalso
      have hGe : qh * vn ≤ ((uHi * B + uLo) / vn) * vn := Nat.mul_le_mul_right vn (by omega)
      omega

/-- Knuth's theorem (base `B = 2^32`): for normalized `vn1 ≥ 2^31` and `uHi < vn`,
    the trial quotient `q0 = uHi / vn1` satisfies `q ≤ q0 ≤ q + 2` and `q < B`. -/
private theorem knuth_trial_bounds {uHi uLo vn vn1 vn0 : Nat}
    (hvn : vn = vn1 * 2 ^ 32 + vn0) (hvn1Lo : 2 ^ 31 ≤ vn1) (hvn0Lt : vn0 < 2 ^ 32)
    (huHi : uHi < vn) (huLo : uLo < 2 ^ 32) :
    let q := (uHi * 2 ^ 32 + uLo) / vn
    let q0 := uHi / vn1
    q < 2 ^ 32 ∧ q ≤ q0 ∧ q0 ≤ q + 2 ∧ q0 ≤ 2 ^ 32 + 1 := by
  dsimp only
  have hvnPos : 0 < vn := by omega
  have hvn1Pos : 0 < vn1 := by omega
  have hqLt : (uHi * 2 ^ 32 + uLo) / vn < 2 ^ 32 := by
    apply Nat.div_lt_of_lt_mul
    have hle : (uHi + 1) * 2 ^ 32 ≤ vn * 2 ^ 32 := Nat.mul_le_mul_right (2 ^ 32) huHi
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm vn (2 ^ 32)] at hle
    omega
  have hq0LeB1 : uHi / vn1 ≤ 2 ^ 32 + 1 := by
    have hlt : uHi / vn1 < 2 ^ 32 + 2 := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_add, Nat.mul_comm vn1 (2 ^ 32)]
      omega
    omega
  have hqLe : (uHi * 2 ^ 32 + uLo) / vn ≤ uHi / vn1 := by
    by_cases h : (uHi * 2 ^ 32 + uLo) / vn ≤ uHi / vn1
    · exact h
    · exfalso
      have hGe : (uHi / vn1 + 1) * vn ≤ ((uHi * 2 ^ 32 + uLo) / vn) * vn :=
        Nat.mul_le_mul_right vn (by omega)
      have hDivLe : ((uHi * 2 ^ 32 + uLo) / vn) * vn ≤ uHi * 2 ^ 32 + uLo :=
        Nat.div_mul_le_self _ _
      have hUhiDiv := Nat.div_add_mod' uHi vn1
      have hUhiMod : uHi % vn1 < vn1 := Nat.mod_lt uHi hvn1Pos
      have hUhiLt : uHi + 1 ≤ (uHi / vn1 + 1) * vn1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hNumLt : uHi * 2 ^ 32 + uLo < (uHi / vn1 + 1) * (vn1 * 2 ^ 32) := by
        have hmul := Nat.mul_le_mul_right (2 ^ 32) hUhiLt
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hmul
        omega
      have hVnGe : (uHi / vn1 + 1) * (vn1 * 2 ^ 32) ≤ (uHi / vn1 + 1) * vn :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  have hq0Le : uHi / vn1 ≤ (uHi * 2 ^ 32 + uLo) / vn + 2 := by
    by_cases h : uHi / vn1 ≤ (uHi * 2 ^ 32 + uLo) / vn + 2
    · exact h
    · exfalso
      have hDivN := Nat.div_add_mod' (uHi * 2 ^ 32 + uLo) vn
      have hModN : (uHi * 2 ^ 32 + uLo) % vn < vn := Nat.mod_lt _ hvnPos
      generalize hqDef : (uHi * 2 ^ 32 + uLo) / vn = q at h hqLt hDivN
      have hq3 : q + 3 ≤ uHi / vn1 := by omega
      have hNLt : uHi * 2 ^ 32 + uLo < (q + 1) * vn := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hMul3 : (q + 3) * (vn1 * 2 ^ 32) ≤ (uHi / vn1) * (vn1 * 2 ^ 32) :=
        Nat.mul_le_mul_right _ hq3
      have hDivUhi : (uHi / vn1) * vn1 ≤ uHi := Nat.div_mul_le_self _ _
      have hUhiB : (uHi / vn1) * (vn1 * 2 ^ 32) ≤ uHi * 2 ^ 32 := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right (2 ^ 32) hDivUhi
      have hExpandL : (q + 3) * (vn1 * 2 ^ 32) = (q + 1) * (vn1 * 2 ^ 32) + 2 * (vn1 * 2 ^ 32) := by
        rw [show q + 3 = (q + 1) + 2 by omega, Nat.add_mul]
      have hExpandR : (q + 1) * vn = (q + 1) * (vn1 * 2 ^ 32) + (q + 1) * vn0 := by
        rw [hvn, Nat.mul_add]
      have hGap : 2 * (vn1 * 2 ^ 32) < (q + 1) * vn0 := by omega
      have hUpper1 : (q + 1) * vn0 ≤ 2 ^ 32 * vn0 := Nat.mul_le_mul_right vn0 (by omega)
      have hUpper2 : 2 ^ 32 * vn0 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hvn0Lt (by decide)
      have hLower : 2 ^ 32 * 2 ^ 32 ≤ 2 * (vn1 * 2 ^ 32) := by
        have h2vn1 : 2 ^ 32 ≤ 2 * vn1 := by omega
        calc 2 ^ 32 * 2 ^ 32 ≤ (2 * vn1) * 2 ^ 32 := Nat.mul_le_mul_right (2 ^ 32) h2vn1
          _ = 2 * (vn1 * 2 ^ 32) := Nat.mul_assoc 2 vn1 (2 ^ 32)
      omega
  exact ⟨hqLt, hqLe, hq0Le, hq0LeB1⟩

/-- Exact wrapping `UInt64` remainder identity:
    whenever `uHi * 2^32 + uLo = q * vn + r` with `r < 2^64`,
    `((uHi <<< 32) + uLo - q * vn).toNat = r`. -/
private theorem div128Digit_rem_exact (uHi uLo q vn : UInt64) (r : Nat)
    (hrLt : r < 2 ^ 64)
    (hEq : uHi.toNat * 2 ^ 32 + uLo.toNat = q.toNat * vn.toNat + r) :
    ((uHi <<< 32) + uLo - q * vn).toNat = r := by
  have hShift : uHi <<< 32 = UInt64.ofNat (uHi.toNat * 2 ^ 32) := by
    apply UInt64.toNat_inj.mp
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [u64_lsh_toNat uHi 32 (by decide), h32, UInt64.toNat_ofNat']
  have hLHS : (uHi <<< 32) + uLo = UInt64.ofNat (uHi.toNat * 2 ^ 32 + uLo.toNat) := by
    apply UInt64.toNat_inj.mp
    rw [hShift, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    change ((uHi.toNat * 2 ^ 32) % 2 ^ 64 + uLo.toNat) % 2 ^ 64 =
      (uHi.toNat * 2 ^ 32 + uLo.toNat) % 2 ^ 64
    rw [Nat.mod_add_mod]
  have hProd : q * vn = UInt64.ofNat (q.toNat * vn.toNat) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_mul, UInt64.toNat_ofNat']
  have hSum : UInt64.ofNat (q.toNat * vn.toNat + r) =
      UInt64.ofNat (q.toNat * vn.toNat) + UInt64.ofNat r := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    change (q.toNat * vn.toNat + r) % 2 ^ 64 =
      ((q.toNat * vn.toNat) % 2 ^ 64 + r % 2 ^ 64) % 2 ^ 64
    rw [Nat.add_mod]
  have hCancel : (q * vn + UInt64.ofNat r) - q * vn = UInt64.ofNat r := by
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.add_comm]
    exact BitVec.add_sub_cancel _ _
  have hFull : (uHi <<< 32) + uLo - q * vn = UInt64.ofNat r := by
    rw [hLHS, hEq, hSum, ← hProd, hCancel]
  rw [hFull, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hrLt

/-- Exact specification of one Knuth Algorithm D base-`2^32` digit (`div128Digit`). -/
private theorem div128Digit_spec (uHi uLo vn vn1 vn0 : UInt64)
    (hvnHi : 2 ^ 63 ≤ vn.toNat)
    (hvn1 : vn1.toNat = vn.toNat / 2 ^ 32)
    (hvn0 : vn0.toNat = vn.toNat % 2 ^ 32)
    (huHi : uHi.toNat < vn.toNat)
    (huLo : uLo.toNat < 2 ^ 32) :
    (div128Digit uHi uLo vn vn1 vn0).1.toNat = (uHi.toNat * 2 ^ 32 + uLo.toNat) / vn.toNat ∧
    (div128Digit uHi uLo vn vn1 vn0).2.toNat = (uHi.toNat * 2 ^ 32 + uLo.toNat) % vn.toNat ∧
    (div128Digit uHi uLo vn vn1 vn0).1.toNat < 2 ^ 32 ∧
    (div128Digit uHi uLo vn vn1 vn0).2.toNat < vn.toNat := by
  unfold div128Digit
  dsimp only
  have hvnPos : 0 < vn.toNat := by omega
  have hvnSplit : vn.toNat = vn1.toNat * 2 ^ 32 + vn0.toNat := by
    rw [hvn1, hvn0]; exact (Nat.div_add_mod' vn.toNat (2 ^ 32)).symm
  have hvn1Lo : 2 ^ 31 ≤ vn1.toNat := by rw [hvn1]; omega
  have hvn1Lt : vn1.toNat < 2 ^ 32 := by rw [hvn1]; have := vn.toNat_lt; omega
  have hvn0Lt : vn0.toNat < 2 ^ 32 := by rw [hvn0]; exact Nat.mod_lt _ (by decide)
  have hvn1Pos : 0 < vn1.toNat := by omega
  have hB32 : ((0x100000000 : UInt64)).toNat = 2 ^ 32 := by decide
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hTestIff : ∀ (qh rh : UInt64),
      uHi.toNat = qh.toNat * vn1.toNat + rh.toNat →
      rh.toNat < 2 ^ 32 →
      ((qh >= (0x100000000 : UInt64) || qh * vn0 > (rh <<< 32) + uLo) = true ↔
        (uHi.toNat * 2 ^ 32 + uLo.toNat) / vn.toNat < qh.toNat) := by
    intro qh rh hInv hRhLt
    have hqLt := (knuth_trial_bounds hvnSplit hvn1Lo hvn0Lt huHi huLo).1
    have hRhs : ((rh <<< 32) + uLo).toNat = rh.toNat * 2 ^ 32 + uLo.toNat := by
      rw [UInt64.toNat_add, u64_lsh_toNat rh 32 (by decide), h32]
      have h1 : rh.toNat * 2 ^ 32 < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hRhLt (by decide)) (by decide)
      have h2 : rh.toNat * 2 ^ 32 + uLo.toNat < 2 ^ 64 := by
        have hle : (rh.toNat + 1) * 2 ^ 32 ≤ 2 ^ 64 :=
          Nat.le_trans (Nat.mul_le_mul_right (2 ^ 32) hRhLt) (by decide)
        rw [Nat.add_mul, Nat.one_mul] at hle
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left huLo _) hle
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    by_cases hge : qh >= (0x100000000 : UInt64)
    · have hqhGe : 2 ^ 32 ≤ qh.toNat := by rw [← hB32]; exact UInt64.le_iff_toNat_le.mp hge
      exact ⟨fun _ => by omega, fun _ => Or.inl hge⟩
    · have hqhLt : qh.toNat < 2 ^ 32 := by
        have hnot : ¬ (2 ^ 32 ≤ qh.toNat) := fun h => hge (UInt64.le_iff_toNat_le.mpr (by rw [hB32]; exact h))
        omega
      have hMul : (qh * vn0).toNat = qh.toNat * vn0.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 hqhLt hvn0Lt)]
      have hIff := knuth_gt_iff (uLo := uLo.toNat) hvnPos hvnSplit hInv
      constructor
      · intro hor
        rcases hor with h1 | h2
        · exact absurd h1 hge
        · have hgt : ((rh <<< 32) + uLo).toNat < (qh * vn0).toNat := UInt64.lt_iff_toNat_lt.mp h2
          rw [hRhs, hMul] at hgt
          exact hIff.mpr hgt
      · intro hlt
        right
        apply UInt64.lt_iff_toNat_lt.mpr
        rw [hRhs, hMul]
        exact hIff.mp hlt
  have ⟨hqLt, hqLe0, hq0Le2, _⟩ := knuth_trial_bounds hvnSplit hvn1Lo hvn0Lt huHi huLo
  have hq0Nat : (uHi / vn1).toNat = uHi.toNat / vn1.toNat := UInt64.toNat_div uHi vn1
  have hr0Nat : (uHi % vn1).toNat = uHi.toNat % vn1.toNat := UInt64.toNat_mod uHi vn1
  have hInv0 : uHi.toNat = (uHi / vn1).toNat * vn1.toNat + (uHi % vn1).toNat := by
    rw [hq0Nat, hr0Nat]; exact (Nat.div_add_mod' uHi.toNat vn1.toNat).symm
  have hr0Lt : (uHi % vn1).toNat < 2 ^ 32 := by
    rw [hr0Nat]; exact Nat.lt_trans (Nat.mod_lt uHi.toNat hvn1Pos) hvn1Lt
  rw [← hq0Nat] at hqLe0 hq0Le2
  generalize hqDef : (uHi.toNat * 2 ^ 32 + uLo.toNat) / vn.toNat = q at hqLt hqLe0 hq0Le2 hTestIff ⊢
  generalize hq0Eq : uHi / vn1 = qhat0 at hInv0 hqLe0 hq0Le2 ⊢
  generalize hr0Eq : uHi % vn1 = rhat0 at hInv0 hr0Lt ⊢
  clear hq0Nat hr0Nat hq0Eq hr0Eq
  -- Step 1: at most one decrement from `(qhat0, rhat0)` into `(qhat1, rhat1)`
  have hStep1 :
      let p1 := if (qhat0 >= (0x100000000 : UInt64) || qhat0 * vn0 > (rhat0 <<< 32) + uLo) = true
                then (qhat0 - 1, rhat0 + vn1) else (qhat0, rhat0)
      uHi.toNat = p1.1.toNat * vn1.toNat + p1.2.toNat ∧
      q ≤ p1.1.toNat ∧
      p1.1.toNat ≤ q + 1 := by
    dsimp only
    by_cases hc1 : (qhat0 >= (0x100000000 : UInt64) || qhat0 * vn0 > (rhat0 <<< 32) + uLo) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc1)]; dsimp only
      have hGt0 := (hTestIff qhat0 rhat0 hInv0 hr0Lt).mp hc1
      have hSub1 : (qhat0 - 1).toNat = qhat0.toNat - 1 := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
      have hAdd1 : (rhat0 + vn1).toNat = rhat0.toNat + vn1.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : rhat0.toNat + vn1.toNat < 2 ^ 64)]
      rw [hSub1, hAdd1]
      refine ⟨?_, by omega, by omega⟩
      have hMulSub : (qhat0.toNat - 1) * vn1.toNat + vn1.toNat = qhat0.toNat * vn1.toNat := by
        have : qhat0.toNat - 1 + 1 = qhat0.toNat := by omega
        conv => rhs; rw [← this, Nat.add_mul, Nat.one_mul]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1)]; dsimp only
      have hLe0 : ¬ (q < qhat0.toNat) := fun h => hc1 ((hTestIff qhat0 rhat0 hInv0 hr0Lt).mpr h)
      exact ⟨hInv0, hqLe0, by omega⟩
  generalize hp1Eq :
    (if (qhat0 >= (0x100000000 : UInt64) || qhat0 * vn0 > (rhat0 <<< 32) + uLo) = true
     then (qhat0 - 1, rhat0 + vn1) else (qhat0, rhat0)) = p1 at hStep1 ⊢
  rcases p1 with ⟨qhat1, rhat1⟩
  dsimp only at hStep1 ⊢
  clear hp1Eq
  -- Step 2: second decrement if `qhat1 > q` (which automatically guarantees `rhat1 < 2^32`)
  have hq2Eq :
      (if (rhat1 < (0x100000000 : UInt64) &&
            (qhat1 >= (0x100000000 : UInt64) || qhat1 * vn0 > (rhat1 <<< 32) + uLo)) = true
       then qhat1 - 1 else qhat1).toNat = q := by
    by_cases hc2 :
        (rhat1 < (0x100000000 : UInt64) &&
          (qhat1 >= (0x100000000 : UInt64) || qhat1 * vn0 > (rhat1 <<< 32) + uLo)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
      have hAnd : rhat1 < (0x100000000 : UInt64) ∧
          (qhat1 >= (0x100000000 : UInt64) || qhat1 * vn0 > (rhat1 <<< 32) + uLo) = true := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc2
      have hr1Lt : rhat1.toNat < 2 ^ 32 := by rw [← hB32]; exact UInt64.lt_iff_toNat_lt.mp hAnd.1
      have hGt1 := (hTestIff qhat1 rhat1 hStep1.1 hr1Lt).mp hAnd.2
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]
      by_cases hGt1 : q < qhat1.toNat
      · exfalso
        have hIff := knuth_gt_iff (uLo := uLo.toNat) hvnPos hvnSplit hStep1.1
        rw [hqDef] at hIff
        have hMulGt : rhat1.toNat * 2 ^ 32 + uLo.toNat < qhat1.toNat * vn0.toNat := hIff.mp hGt1
        have hp1LeB : qhat1.toNat ≤ 2 ^ 32 := by omega
        have hProdLt : qhat1.toNat * vn0.toNat < 2 ^ 32 * 2 ^ 32 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right vn0.toNat hp1LeB)
            (Nat.mul_lt_mul_of_pos_left hvn0Lt (by decide))
        have hr1Lt : rhat1.toNat < 2 ^ 32 := by
          by_cases h : rhat1.toNat < 2 ^ 32
          · exact h
          · exfalso
            have hge : 2 ^ 32 * 2 ^ 32 ≤ rhat1.toNat * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
            omega
        have hRhLtU : rhat1 < (0x100000000 : UInt64) :=
          UInt64.lt_iff_toNat_lt.mpr (by rw [hB32]; exact hr1Lt)
        have hRight := (hTestIff qhat1 rhat1 hStep1.1 hr1Lt).mpr hGt1
        apply hc2
        simp [hRhLtU, hRight]
      · omega
  generalize hq2Def :
    (if (rhat1 < (0x100000000 : UInt64) &&
          (qhat1 >= (0x100000000 : UInt64) || qhat1 * vn0 > (rhat1 <<< 32) + uLo)) = true
     then qhat1 - 1 else qhat1) = qhat2 at hq2Eq ⊢
  clear hq2Def
  -- Exact wrapping remainder
  have hModLt : (uHi.toNat * 2 ^ 32 + uLo.toNat) % vn.toNat < vn.toNat := Nat.mod_lt _ hvnPos
  have hRemEq : ((uHi <<< 32) + uLo - qhat2 * vn).toNat = (uHi.toNat * 2 ^ 32 + uLo.toNat) % vn.toNat := by
    apply div128Digit_rem_exact uHi uLo qhat2 vn _ (Nat.lt_trans hModLt vn.toNat_lt)
    rw [hq2Eq, ← hqDef]
    exact (Nat.div_add_mod' (uHi.toNat * 2 ^ 32 + uLo.toNat) vn.toNat).symm
  exact ⟨hq2Eq, hRemEq, by omega, by rw [hRemEq]; exact hModLt⟩

/-- **THEOREM (`LeanSVM.Math.div128_exact`)**:
    For every `hi lo v : UInt64` with `hi.toNat < v.toNat`, the loop-free Knuth Algorithm D
    divider `div128 hi lo v` computes the EXACT 128-by-64 unsigned floor quotient
    `(hi.toNat * 2^64 + lo.toNat) / v.toNat`! -/
theorem div128_exact (hi lo v : UInt64) (hhi : hi.toNat < v.toNat) :
    (div128 hi lo v).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) / v.toNat := by
  unfold div128
  dsimp only
  have hvPos : 0 < v.toNat := by omega
  have hNorm := div128Normalize_spec v hvPos
  generalize hNormEq : div128Normalize v = pNorm at hNorm ⊢
  rcases pNorm with ⟨s, vn⟩
  rcases hNorm with ⟨hsLe, hvnHi, hvnEq⟩
  dsimp only at hsLe hvnHi hvnEq ⊢
  have hShift := div128_shift_spec hi lo v s vn hhi hsLe hvnEq
  dsimp only at hShift
  generalize hUn2Eq : (if (s == 0) = true then hi else (hi <<< s) ||| (lo >>> (64 - s))) = un2 at hShift ⊢
  generalize hUn10Eq : (lo <<< s) = un10 at hShift ⊢
  rcases hShift with ⟨hun2Lt, hShiftEq⟩
  have hvn1 : (vn >>> 32).toNat = vn.toNat / 2 ^ 32 := u64_rsh32_toNat vn
  have hvn0 : (vn &&& (0xFFFFFFFF : UInt64)).toNat = vn.toNat % 2 ^ 32 := u64_and_mask32_toNat vn
  have hun1 : (un10 >>> 32).toNat = un10.toNat / 2 ^ 32 := u64_rsh32_toNat un10
  have hun0 : (un10 &&& (0xFFFFFFFF : UInt64)).toNat = un10.toNat % 2 ^ 32 := u64_and_mask32_toNat un10
  have hun1Lt : (un10 >>> 32).toNat < 2 ^ 32 := by rw [hun1]; have := un10.toNat_lt; omega
  have hun0Lt : (un10 &&& (0xFFFFFFFF : UInt64)).toNat < 2 ^ 32 := by
    rw [hun0]; exact Nat.mod_lt _ (by decide)
  have hD1 := div128Digit_spec un2 (un10 >>> 32) vn (vn >>> 32) (vn &&& 0xFFFFFFFF)
    hvnHi hvn1 hvn0 hun2Lt hun1Lt
  generalize hD1Def : div128Digit un2 (un10 >>> 32) vn (vn >>> 32) (vn &&& 0xFFFFFFFF) = d1 at hD1 ⊢
  rcases d1 with ⟨q1, r1⟩
  rcases hD1 with ⟨hq1, hr1, hq1Lt, hr1Lt⟩
  dsimp only at hq1 hr1 hq1Lt hr1Lt ⊢
  have hD0 := div128Digit_spec r1 (un10 &&& 0xFFFFFFFF) vn (vn >>> 32) (vn &&& 0xFFFFFFFF)
    hvnHi hvn1 hvn0 hr1Lt hun0Lt
  generalize hD0Def : div128Digit r1 (un10 &&& 0xFFFFFFFF) vn (vn >>> 32) (vn &&& 0xFFFFFFFF) = d0 at hD0 ⊢
  rcases d0 with ⟨q0, r0⟩
  rcases hD0 with ⟨hq0, hr0, hq0Lt, hr0Lt⟩
  dsimp only at hq0 hr0 hq0Lt hr0Lt ⊢
  clear hNormEq hUn2Eq hUn10Eq hD1Def hD0Def
  rw [u64_lsh32_or_of_lt q1 q0 hq1Lt hq0Lt]
  have hUn10Split : un10.toNat = (un10 >>> 32).toNat * 2 ^ 32 + (un10 &&& (0xFFFFFFFF : UInt64)).toNat := by
    rw [hun1, hun0]; exact (Nat.div_add_mod' un10.toNat (2 ^ 32)).symm
  have hD1Eq : un2.toNat * 2 ^ 32 + (un10 >>> 32).toNat = q1.toNat * vn.toNat + r1.toNat := by
    rw [hq1, hr1]; exact (Nat.div_add_mod' _ vn.toNat).symm
  have hD0Eq : r1.toNat * 2 ^ 32 + (un10 &&& (0xFFFFFFFF : UInt64)).toNat =
      q0.toNat * vn.toNat + r0.toNat := by
    rw [hq0, hr0]; exact (Nat.div_add_mod' _ vn.toNat).symm
  have hFullEq : un2.toNat * 2 ^ 64 + un10.toNat =
      vn.toNat * (q1.toNat * 2 ^ 32 + q0.toNat) + r0.toNat := by
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    calc un2.toNat * 2 ^ 64 + un10.toNat
        = (un2.toNat * 2 ^ 32 + (un10 >>> 32).toNat) * 2 ^ 32 +
            (un10 &&& (0xFFFFFFFF : UInt64)).toNat := by
            rw [h64, hUn10Split, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
      _ = (q1.toNat * vn.toNat + r1.toNat) * 2 ^ 32 +
            (un10 &&& (0xFFFFFFFF : UInt64)).toNat := by rw [hD1Eq]
      _ = q1.toNat * vn.toNat * 2 ^ 32 +
            (r1.toNat * 2 ^ 32 + (un10 &&& (0xFFFFFFFF : UInt64)).toNat) := by
            rw [Nat.add_mul, Nat.add_assoc]
      _ = q1.toNat * vn.toNat * 2 ^ 32 + (q0.toNat * vn.toNat + r0.toNat) := by rw [hD0Eq]
      _ = vn.toNat * (q1.toNat * 2 ^ 32 + q0.toNat) + r0.toNat := by
            rw [Nat.mul_add]
            have h1 : q1.toNat * vn.toNat * 2 ^ 32 = vn.toNat * (q1.toNat * 2 ^ 32) := by
              rw [Nat.mul_comm q1.toNat vn.toNat, Nat.mul_assoc]
            have h2 : q0.toNat * vn.toNat = vn.toNat * q0.toNat := Nat.mul_comm _ _
            rw [h1, h2, Nat.add_assoc]
  have hvnPos : 0 < vn.toNat := by omega
  have hDivNorm : (un2.toNat * 2 ^ 64 + un10.toNat) / vn.toNat =
      q1.toNat * 2 ^ 32 + q0.toNat := by
    rw [hFullEq, Nat.mul_add_div hvnPos, Nat.div_eq_of_lt hr0Lt, Nat.add_zero]
  rw [← hDivNorm, hShiftEq, hvnEq]
  exact Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))

/-- Concrete kernel-checked boundary witnesses for `div128` covering `s = 0`, `s = 1`, `s = 32`,
    `s = 62`, `s = 63`, `v = 1`, `v = 2^63`, `v = 2^64 - 1`, `(2^64 - 1)^2 / (2^64 - 1)`,
    `hi = v - 1`, quotients near `2^64 - 1`, and BOTH Knuth `-1` correction paths
    (both `qhat = 2^32 + 1` and `qhat < 2^32` double-decrement cases). -/
theorem div128_boundary_witnesses :
    div128 0 0xFFFFFFFFFFFFFFFF 1 = 0xFFFFFFFFFFFFFFFF ∧
    div128 1 0xFFFFFFFFFFFFFFFF 2 = 0xFFFFFFFFFFFFFFFF ∧
    div128 0x7FFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0x8000000000000000 = 0xFFFFFFFFFFFFFFFF ∧
    div128 0xFFFFFFFFFFFFFFFE 0x0000000000000001 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFFFFFFFFFF ∧
    div128 0xFFFFFFFFFFFFFFFE 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFFFFFFFFFF ∧
    div128 0x80000000FFFFFFFE 0 0x80000000FFFFFFFF = 0xFFFFFFFFFFFFFFFE ∧
    div128 0x7FFFFFFF80000000 0 0x80000000FFFFFFFF = 0xFFFFFFFD00000007 ∧
    div128 0x3FFFFFFFC0000000 0 0x400000007FFFFFFF = 0xFFFFFFFD00000009 ∧
    div128 0x80000000 0xFFFFFFFFFFFFFFFF 0x80000001 = 0xFFFFFFFFFFFFFFFF ∧
    div128 0x8000000000000000 0 0x8000000000000001 = 0xFFFFFFFFFFFFFFFE := by
  decide

/-- **THEOREM (`LeanSVM.Math.mulDiv64` Exact 128-Bit Floor Division & Memory Frame)**:
    Whenever `mulDiv64 a b denom s = .ok q s'` (on EITHER the 64-bit fast path OR the full
    128-bit `mulDiv128Slow` path):
    1. `denom.toNat > 0` and `q.toNat = (a.toNat * b.toNat) / denom.toNat` EXACTLY!
    2. Every memory byte outside the 8-byte stack scratch `[s.stackSp - 8, s.stackSp)` is
       bit-for-bit preserved (`s'.mem x = s.mem x`)! -/
theorem mulDiv64_ok_spec (a b denom q : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64 a b denom s = .ok q s') :
    0 < denom.toNat ∧
    q.toNat = (a.toNat * b.toNat) / denom.toNat ∧
    (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  unfold mulDiv64 at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require] at h
  by_cases hd : (denom != 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at h
    dsimp only [SolanaM.pure] at h
    have hdPos : 0 < denom.toNat := by
      have hne : denom ≠ 0 := bne_iff_ne.mp hd
      have hne0 : denom.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
      omega
    by_cases hz : (a == 0 || b == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at h
      cases h
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      refine ⟨hdPos, ?_, Or.inl rfl, fun _ _ => rfl⟩
      rcases hz with rfl | rfl <;> simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at h
      by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hsm)] at h
        cases h
        have haLe : a ≤ 0xFFFFFFFF := u64_or_le_u32_left a b hsm
        have hbLe : b ≤ 0xFFFFFFFF := u64_or_le_u32_right a b hsm
        have ha32 : a.toNat < 2 ^ 32 := by
          have := UInt64.le_iff_toNat_le.mp haLe
          have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
          omega
        have hb32 : b.toNat < 2 ^ 32 := by
          have := UInt64.le_iff_toNat_le.mp hbLe
          have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
          omega
        have hmul : (a * b).toNat = a.toNat * b.toNat := by
          rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 ha32 hb32)]
        refine ⟨hdPos, ?_, Or.inl rfl, fun _ _ => rfl⟩
        rw [UInt64.toNat_div, hmul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hsm)] at h
        unfold stackAlloc rawStackAlloc mulDiv128Slow rawStoreU64 rawLoadU64 at h
        simp only [Bind.bind, SolanaM.require] at h
        dsimp only [SolanaM.bind, SolanaM.pure] at h
        have halign : ((8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 8 := by decide
        rw [halign] at h
        have hsplit := mul128_split_exact a b
        dsimp only at hsplit
        let mask32 : UInt64 := 0xFFFFFFFF
        let hi : UInt64 := (a >>> 32) * (b >>> 32) +
          (((a &&& mask32) * (b >>> 32)) >>> 32) +
          (((a >>> 32) * (b &&& mask32)) >>> 32) +
          ((((((a &&& mask32) * (b &&& mask32)) >>> 32) +
            (((a &&& mask32) * (b >>> 32)) &&& mask32) +
            (((a >>> 32) * (b &&& mask32)) &&& mask32))) >>> 32)
        let lo : UInt64 := (((a &&& mask32) * (b &&& mask32)) &&& mask32) |||
          (((((a &&& mask32) * (b &&& mask32)) >>> 32) +
            (((a &&& mask32) * (b >>> 32)) &&& mask32) +
            (((a >>> 32) * (b &&& mask32)) &&& mask32)) <<< 32)
        have hsp_sub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show (8 : UInt64).toNat ≤ s.stackSp.toNat from hsp))]; rfl
        have hsp_le : s.stackSp - 8 ≤ 0xFFFFFFFFFFFFFFF7 := by
          apply UInt64.le_iff_toNat_le.mpr
          rw [hsp_sub]
          have : s.stackSp.toNat < 2 ^ 64 := s.stackSp.toNat_lt
          have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
          omega
        have hsp_add : (s.stackSp - 8) + 8 = s.stackSp := by
          apply UInt64.toBitVec_inj.mp; exact BitVec.sub_add_cancel s.stackSp.toBitVec (8 : UInt64).toBitVec
        by_cases hhi0 : (hi == 0) = true
        · have hhi0' := hhi0
          dsimp only [hi, mask32] at hhi0'
          rw [ite_eq_left_of_eq_true _ _ (eq_true hhi0')] at h
          cases h
          have hhiZero : hi.toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hhi0)
          change hi.toNat * 18446744073709551616 + lo.toNat = a.toNat * b.toNat at hsplit
          rw [hhiZero] at hsplit; simp only [Nat.zero_mul, Nat.zero_add] at hsplit
          refine ⟨hdPos, ?_, Or.inr rfl, ?_⟩
          · rw [SvmState.readU64_writeU64_same, UInt64.toNat_div]
            exact congrArg (· / denom.toNat) hsplit
          · intro x hx
            have hx' : x < s.stackSp - 8 ∨ (s.stackSp - 8) + 8 ≤ x := by rwa [hsp_add]
            exact SvmState.mem_writeU64_outside { s with stackSp := s.stackSp - 8 } (s.stackSp - 8) x _ hsp_le hx'
        · have hhi0' := hhi0
          dsimp only [hi, mask32] at hhi0'
          rw [ite_eq_right_of_eq_false _ _ (eq_false hhi0')] at h
          simp only [decide_eq_true_eq] at h
          by_cases hlt : hi < denom
          · have hlt' := hlt
            dsimp only [hi, mask32] at hlt'
            rw [ite_eq_left_of_eq_true _ _ (eq_true hlt')] at h
            unfold SolanaM.bind at h
            dsimp only [SolanaM.pure] at h
            cases h
            have hhiLt : hi.toNat < denom.toNat := UInt64.lt_iff_toNat_lt.mp hlt
            have hdiv := div128_exact hi lo denom hhiLt
            refine ⟨hdPos, ?_, Or.inr rfl, ?_⟩
            · rw [SvmState.readU64_writeU64_same]
              change (div128 hi lo denom).toNat = _
              rw [hdiv]
              exact congrArg (· / denom.toNat) hsplit
            · intro x hx
              have hx' : x < s.stackSp - 8 ∨ (s.stackSp - 8) + 8 ≤ x := by rwa [hsp_add]
              exact SvmState.mem_writeU64_outside { s with stackSp := s.stackSp - 8 } (s.stackSp - 8) x _ hsp_le hx'
          · have hlt' := hlt
            dsimp only [hi, mask32] at hlt'
            rw [ite_eq_right_of_eq_false _ _ (eq_false hlt')] at h
            unfold SolanaM.bind at h
            dsimp only [SolanaM.fail] at h; cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at h; dsimp only [SolanaM.fail] at h; cases h

/-- **THEOREM (`LeanSVM.Math.mulDiv64Ceil` Exact 128-Bit Ceiling Division & Memory Frame)**:
    Whenever `mulDiv64Ceil a b denom s = .ok q s'`:
    1. `denom.toNat > 0` and `q.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat` (exact ceiling!)
    2. `s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8`.
    3. Every memory byte outside `[s.stackSp - 8, s.stackSp)` is bit-for-bit preserved! -/
theorem mulDiv64Ceil_ok_spec (a b denom q : UInt64) (s s' : SvmState)
    (hsp : 8 ≤ s.stackSp.toNat)
    (h : mulDiv64Ceil a b denom s = .ok q s') :
    0 < denom.toNat ∧
    q.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat ∧
    (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  unfold mulDiv64Ceil at h
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require] at h
  by_cases hd : (denom != 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)] at h
    dsimp only [SolanaM.pure] at h
    have hdPos : 0 < denom.toNat := by
      have hne : denom ≠ 0 := bne_iff_ne.mp hd
      have hne0 : denom.toNat ≠ 0 := fun hz => hne (UInt64.toNat_inj.mp hz)
      omega
    by_cases hz : (a == 0 || b == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at h
      cases h
      simp only [Bool.or_eq_true, beq_iff_eq] at hz
      refine ⟨hdPos, ?_, Or.inl rfl, fun _ _ => rfl⟩
      rcases hz with rfl | rfl <;> simp [Nat.div_eq_of_lt (by omega : denom.toNat - 1 < denom.toNat)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at h
      unfold SolanaM.bind at h
      cases hmd : mulDiv64 a b denom s with
      | err c st => rw [hmd] at h; cases h
      | ok q0 s1 =>
        rw [hmd] at h
        dsimp only at h
        have ⟨_, hq0, hsp1, hmem1⟩ := mulDiv64_ok_spec a b denom q0 s s1 hsp hmd
        have hrem_eq : a.toNat * b.toNat = q0.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat := by
          rw [hq0]; exact (Nat.div_add_mod' _ _).symm
        have hremLt : (a.toNat * b.toNat) % denom.toNat < denom.toNat := Nat.mod_lt _ hdPos
        have hceil_zero : (a.toNat * b.toNat) % denom.toNat = 0 →
            (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat = q0.toNat := by
          intro hr0
          have h1 : a.toNat * b.toNat + denom.toNat - 1 = denom.toNat * q0.toNat + (denom.toNat - 1) := by
            rw [Nat.mul_comm denom.toNat q0.toNat]; omega
          rw [h1, Nat.mul_add_div hdPos, Nat.div_eq_of_lt (by omega : denom.toNat - 1 < denom.toNat)]; omega
        have hceil_pos : (a.toNat * b.toNat) % denom.toNat ≠ 0 →
            (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat = q0.toNat + 1 := by
          intro hrp
          have h1 : a.toNat * b.toNat + denom.toNat - 1 =
              denom.toNat * (q0.toNat + 1) + ((a.toNat * b.toNat) % denom.toNat - 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm denom.toNat q0.toNat]; omega
          rw [h1, Nat.mul_add_div hdPos, Nat.div_eq_of_lt (by omega : (a.toNat * b.toNat) % denom.toNat - 1 < denom.toNat)]
        have hchk : ∀ q' : UInt64, checkedAdd64 q0 1 s1 = .ok q' s' → q'.toNat = q0.toNat + 1 ∧ s' = s1 := by
          intro q' hc
          unfold checkedAdd64 at hc
          simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, decide_eq_true_eq] at hc
          by_cases hov : q0 + 1 ≥ q0
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hov)] at hc
            dsimp only [SolanaM.pure] at hc
            cases hc
            have hle : q0.toNat ≤ (q0 + 1).toNat := UInt64.le_iff_toNat_le.mp hov
            have h1 : (1 : UInt64).toNat = 1 := rfl
            have hlt : q0.toNat + 1 < 2 ^ 64 := by
              rcases Nat.lt_or_ge (q0.toNat + 1) (2 ^ 64) with hlt | hge
              · exact hlt
              · exfalso
                have : (q0 + 1).toNat = 0 := by
                  rw [UInt64.toNat_add, h1]
                  have := q0.toNat_lt; omega
                have := q0.toNat_lt; omega
            exact ⟨by rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hlt], rfl⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hov)] at hc; dsimp only [SolanaM.fail] at hc; cases hc
        by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hsm)] at h
          have haLe : a ≤ 0xFFFFFFFF := u64_or_le_u32_left a b hsm
          have hbLe : b ≤ 0xFFFFFFFF := u64_or_le_u32_right a b hsm
          have ha32 : a.toNat < 2 ^ 32 := by
            have := UInt64.le_iff_toNat_le.mp haLe
            have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
            omega
          have hb32 : b.toNat < 2 ^ 32 := by
            have := UInt64.le_iff_toNat_le.mp hbLe
            have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
            omega
          have hmul : (a * b).toNat = a.toNat * b.toNat := by
            rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 ha32 hb32)]
          by_cases hmod0 : ((a * b) % denom == 0) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmod0)] at h; cases h
            have hr0 : (a.toNat * b.toNat) % denom.toNat = 0 := by
              have := congrArg UInt64.toNat (beq_iff_eq.mp hmod0)
              rwa [UInt64.toNat_mod, hmul] at this
            exact ⟨hdPos, (hceil_zero hr0).symm, hsp1, hmem1⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmod0)] at h
            have ⟨hq', hs'⟩ := hchk q h
            have hrp : (a.toNat * b.toNat) % denom.toNat ≠ 0 := by
              intro hr0
              apply hmod0; apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_mod, hmul]; exact hr0
            exact ⟨hdPos, by rw [hq', hceil_pos hrp], by rw [hs']; exact hsp1, fun x hx => by rw [hs']; exact hmem1 x hx⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hsm)] at h
          have hmod_iff : (q0 * denom == a * b) = true ↔ (a.toNat * b.toNat) % denom.toNat = 0 := by
            rw [beq_iff_eq]
            constructor
            · intro heq
              have htn := congrArg UInt64.toNat heq
              rw [UInt64.toNat_mul, UInt64.toNat_mul] at htn
              have hrLt64 : (a.toNat * b.toNat) % denom.toNat < 2 ^ 64 := Nat.lt_trans hremLt denom.toNat_lt
              have hcongr : (q0.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat) % 2 ^ 64 =
                  (q0.toNat * denom.toNat) % 2 ^ 64 := by rw [← hrem_eq, ← htn]
              omega
            · intro hr0
              apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_mul, UInt64.toNat_mul, hrem_eq, hr0, Nat.add_zero]
          by_cases hqd : (q0 * denom == a * b) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hqd)] at h; cases h
            exact ⟨hdPos, (hceil_zero (hmod_iff.mp hqd)).symm, hsp1, hmem1⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hqd)] at h
            have ⟨hq', hs'⟩ := hchk q h
            have hrp : (a.toNat * b.toNat) % denom.toNat ≠ 0 := fun hr0 => hqd (hmod_iff.mpr hr0)
            exact ⟨hdPos, by rw [hq', hceil_pos hrp], by rw [hs']; exact hsp1, fun x hx => by rw [hs']; exact hmem1 x hx⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at h; dsimp only [SolanaM.fail] at h; cases h

/-- **THEOREM (`LeanSVM.Math.mulDiv64_succeeds` — Liveness & Exact Value)**:
    Whenever `denom ≠ 0`, `a.toNat * b.toNat / denom.toNat < 2 ^ 64`, and `8 ≤ s.stackSp.toNat`,
    `mulDiv64 a b denom s` ALWAYS succeeds with exact floor quotient `q.toNat = a.toNat * b.toNat / denom.toNat`,
    preserving every byte outside `[s.stackSp - 8, s.stackSp)`! -/
theorem mulDiv64_succeeds (a b denom : UInt64) (s : SvmState)
    (hd : denom ≠ 0)
    (hNoOv : a.toNat * b.toNat / denom.toNat < 2 ^ 64)
    (hsp : 8 ≤ s.stackSp.toNat) :
    ∃ q s', mulDiv64 a b denom s = .ok q s' ∧
      q.toNat = a.toNat * b.toNat / denom.toNat ∧
      (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
      (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  have hdPos : 0 < denom.toNat := by
    have hne0 : denom.toNat ≠ 0 := fun hz => hd (UInt64.toNat_inj.mp hz)
    omega
  have hEx : ∃ q s', mulDiv64 a b denom s = .ok q s' := by
    unfold mulDiv64
    have hdT : (denom != 0) = true := bne_iff_ne.mpr hd
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hdT, ↓reduceIte, SolanaM.pure]
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte]; exact ⟨0, s, rfl⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hsm, ↓reduceIte]; exact ⟨(a * b) / denom, s, rfl⟩
      · simp only [hsm, ↓reduceIte]
        unfold stackAlloc rawStackAlloc mulDiv128Slow rawStoreU64 rawLoadU64
        dsimp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure]
        have hsplit := mul128_split_exact a b
        dsimp only at hsplit
        split
        · exact ⟨_, _, rfl⟩
        · have hhiLt :
            ((a >>> 32) * (b >>> 32) +
             (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
             (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
             ((((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
               (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
               (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)))) >>> 32)) < denom := by
            apply UInt64.lt_iff_toNat_lt.mpr
            by_cases hlt :
              ((a >>> 32) * (b >>> 32) +
               (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
               (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
               ((((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                 (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
                 (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)))) >>> 32)).toNat < denom.toNat
            · exact hlt
            · exfalso
              have hge' : denom.toNat ≤
                ((a >>> 32) * (b >>> 32) +
                 (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
                 (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                 ((((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                   (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
                   (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)))) >>> 32)).toNat := Nat.le_of_not_lt hlt
              have hmul : denom.toNat * 2 ^ 64 ≤
                ((a >>> 32) * (b >>> 32) +
                 (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) >>> 32) +
                 (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                 ((((((a &&& (0xFFFFFFFF : UInt64)) * (b &&& (0xFFFFFFFF : UInt64))) >>> 32) +
                   (((a &&& (0xFFFFFFFF : UInt64)) * (b >>> 32)) &&& (0xFFFFFFFF : UInt64)) +
                   (((a >>> 32) * (b &&& (0xFFFFFFFF : UInt64))) &&& (0xFFFFFFFF : UInt64)))) >>> 32)).toNat * 2 ^ 64 :=
                Nat.mul_le_mul_right (2 ^ 64) hge'
              have hmul' : 2 ^ 64 * denom.toNat ≤ a.toNat * b.toNat := by
                rw [Nat.mul_comm]; omega
              have hdiv : 2 ^ 64 ≤ a.toNat * b.toNat / denom.toNat :=
                (Nat.le_div_iff_mul_le hdPos).mpr hmul'
              omega
          exfalso
          rename_i heq
          split at heq
          · cases heq
          · simp only [hhiLt, decide_true, ↓reduceIte, SolanaM.bind, SolanaM.pure] at heq
            cases heq
  rcases hEx with ⟨q, s', hok⟩
  have ⟨_, hq, hsp', hmem⟩ := mulDiv64_ok_spec a b denom q s s' hsp hok
  exact ⟨q, s', hok, hq, hsp', hmem⟩

/-- **THEOREM (`LeanSVM.Math.mulDiv64Ceil_succeeds` — Liveness & Exact Ceiling Value)**:
    Whenever `denom ≠ 0`, `(a.toNat * b.toNat + denom.toNat - 1) / denom.toNat < 2 ^ 64`,
    and `8 ≤ s.stackSp.toNat`, `mulDiv64Ceil a b denom s` ALWAYS succeeds with exact ceiling
    quotient `q.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat`! -/
theorem mulDiv64Ceil_succeeds (a b denom : UInt64) (s : SvmState)
    (hd : denom ≠ 0)
    (hNoOv : (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat < 2 ^ 64)
    (hsp : 8 ≤ s.stackSp.toNat) :
    ∃ q s', mulDiv64Ceil a b denom s = .ok q s' ∧
      q.toNat = (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat ∧
      (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧
      (∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → s'.mem x = s.mem x) := by
  have hdPos : 0 < denom.toNat := by
    have hne0 : denom.toNat ≠ 0 := fun hz => hd (UInt64.toNat_inj.mp hz)
    omega
  have hFloorLt : a.toNat * b.toNat / denom.toNat < 2 ^ 64 := by
    have hle : a.toNat * b.toNat / denom.toNat ≤ (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat :=
      Nat.div_le_div_right (by omega)
    omega
  have hEx : ∃ q s', mulDiv64Ceil a b denom s = .ok q s' := by
    unfold mulDiv64Ceil
    have hdT : (denom != 0) = true := bne_iff_ne.mpr hd
    simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hdT, ↓reduceIte, SolanaM.pure]
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte]; exact ⟨0, s, rfl⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rcases mulDiv64_succeeds a b denom s hd hFloorLt hsp with ⟨q0, s1, hmd, hq0, _, _⟩
      unfold SolanaM.bind
      rw [hmd]
      have hrem_eq : a.toNat * b.toNat = q0.toNat * denom.toNat + (a.toNat * b.toNat) % denom.toNat := by
        rw [hq0]; exact (Nat.div_add_mod' _ _).symm
      have hremLt : (a.toNat * b.toNat) % denom.toNat < denom.toNat := Nat.mod_lt _ hdPos
      have hCeilOfPos : (a.toNat * b.toNat) % denom.toNat ≠ 0 → q0.toNat + 1 < 2 ^ 64 := by
        intro hrp
        have h1 : a.toNat * b.toNat + denom.toNat - 1 =
            denom.toNat * (q0.toNat + 1) + ((a.toNat * b.toNat) % denom.toNat - 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm denom.toNat q0.toNat]; omega
        have hEq : (a.toNat * b.toNat + denom.toNat - 1) / denom.toNat = q0.toNat + 1 := by
          rw [h1, Nat.mul_add_div hdPos, Nat.div_eq_of_lt (by omega : (a.toNat * b.toNat) % denom.toNat - 1 < denom.toNat)]
        omega
      have hAddOk : q0.toNat + 1 < 2 ^ 64 → ∃ q', checkedAdd64 q0 1 s1 = .ok q' s1 := by
        intro hlt
        unfold checkedAdd64 SolanaM.require
        have hge : q0 + 1 ≥ q0 := by
          apply UInt64.le_iff_toNat_le.mpr
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt hlt]; omega
        simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, hge, decide_true, ↓reduceIte]
        exact ⟨q0 + 1, rfl⟩
      by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hsm, ↓reduceIte]
        by_cases hmod0 : ((a * b) % denom == 0) = true
        · simp only [hmod0, ↓reduceIte]; exact ⟨q0, s1, rfl⟩
        · simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
          have ha32 : a.toNat < 2 ^ 32 := by
            have h1 := UInt64.le_iff_toNat_le.mp (u64_or_le_u32_left a b hsm)
            have h2 : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
            omega
          have hb32 : b.toNat < 2 ^ 32 := by
            have h1 := UInt64.le_iff_toNat_le.mp (u64_or_le_u32_right a b hsm)
            have h2 : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
            omega
          have hmul : (a * b).toNat = a.toNat * b.toNat := by
            rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (mul_lt_2p64_of_lt_2p32 ha32 hb32)]
          have hrp : (a.toNat * b.toNat) % denom.toNat ≠ 0 := by
            intro hr0; apply hmod0; apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_mod, hmul]; exact hr0
          rcases hAddOk (hCeilOfPos hrp) with ⟨q', hq'⟩
          exact ⟨q', s1, hq'⟩
      · simp only [hsm, ↓reduceIte]
        by_cases hqd : (q0 * denom == a * b) = true
        · simp only [hqd, ↓reduceIte]; exact ⟨q0, s1, rfl⟩
        · simp only [hqd, Bool.false_eq_true, ↓reduceIte]
          have hrp : (a.toNat * b.toNat) % denom.toNat ≠ 0 := by
            intro hr0; apply hqd; apply beq_iff_eq.mpr; apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_mul, UInt64.toNat_mul, hrem_eq, hr0, Nat.add_zero]
          rcases hAddOk (hCeilOfPos hrp) with ⟨q', hq'⟩
          exact ⟨q', s1, hq'⟩
  rcases hEx with ⟨q, s', hok⟩
  have ⟨_, hq, hsp', hmem⟩ := mulDiv64Ceil_ok_spec a b denom q s s' hsp hok
  exact ⟨q, s', hok, hq, hsp', hmem⟩

/-! ### Exact Floor Integer Square Root (`isqrt64_exact`) Proofs -/

private theorem u64_rsh_toNat_gen (x : UInt64) (k : Nat) (hk : k < 64) :
    (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := by
  have hk64 : k < 2 ^ 64 := by omega
  have hMod : (UInt64.ofNat k).toNat % 64 = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk]
  rw [UInt64.toNat_shiftRight]
  change x.toNat >>> ((UInt64.ofNat k).toNat % 64) = x.toNat / 2 ^ k
  rw [hMod, Nat.shiftRight_eq_div_pow]

/-- Exact `Nat` Newton-Raphson step never drops below `s = Nat.sqrt x`. -/
private theorem newton_ge_sqrt {x y : Nat} (hx : 2 ≤ x) (hy : Nat.sqrt x ≤ y) :
    Nat.sqrt x ≤ (y + x / y) / 2 := by
  let s := Nat.sqrt x
  have hys : s ≤ y := hy
  have hsPos : 1 ≤ s := by
    have hlt : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
    by_cases h0 : s = 0
    · rw [h0] at hlt; omega
    · omega
  have hsq : s * s ≤ x := Nat.sqrt_le x
  by_cases h2s : 2 * Nat.sqrt x ≤ y
  · have : 0 ≤ x / y := Nat.zero_le _
    omega
  · have hle2s : y ≤ 2 * s := by omega
    have hMulLe : (2 * s - y) * y ≤ s * s := by
      let a := 2 * s - y
      let d := y - s
      have hyEq : y = s + d := by omega
      have haEq : a + d = s := by omega
      have hId : a * y + d * d = s * s := by
        calc a * y + d * d
            = a * (s + d) + d * d := by rw [hyEq]
          _ = a * s + a * d + d * d := by rw [Nat.mul_add]
          _ = a * s + (a + d) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
          _ = a * s + s * d := by rw [haEq]
          _ = a * s + d * s := by rw [Nat.mul_comm s d]
          _ = (a + d) * s := by rw [← Nat.add_mul]
          _ = s * s := by rw [haEq]
      change a * y ≤ s * s
      omega
    have hDivGe : 2 * s - y ≤ x / y :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans hMulLe hsq)
    omega

/-- For `y ≥ s + 1`, `x / y ≤ s` (strictly below `s + 1`). -/
private theorem div_le_sqrt_of_gt {x y : Nat} (hy : Nat.sqrt x + 1 ≤ y) :
    x / y ≤ Nat.sqrt x := by
  have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  have hle : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ (Nat.sqrt x + 1) * y :=
    Nat.mul_le_mul_left _ hy
  have hdiv : x / y < Nat.sqrt x + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hlt hle)
  omega

/-- For `y ≥ s` and `x ≥ 2`, `x / y ≤ s + 2` (covers `x = 3, s = 1, y = 1` where `x / y = 3`). -/
private theorem div_le_sqrt_add2_of_ge {x y : Nat} (hx : 2 ≤ x) (hy : Nat.sqrt x ≤ y) :
    x / y ≤ Nat.sqrt x + 2 := by
  by_cases hgt : Nat.sqrt x + 1 ≤ y
  · have := div_le_sqrt_of_gt hgt; omega
  · have heq : y = Nat.sqrt x := by omega
    subst heq
    have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
    have hsPos : 1 ≤ Nat.sqrt x := by
      by_cases h0 : Nat.sqrt x = 0
      · rw [h0] at hlt; omega
      · omega
    have hle : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ (Nat.sqrt x + 3) * Nat.sqrt x := by
      have h1 : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) = Nat.sqrt x * Nat.sqrt x + 2 * Nat.sqrt x + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h2 : (Nat.sqrt x + 3) * Nat.sqrt x = Nat.sqrt x * Nat.sqrt x + 3 * Nat.sqrt x := by
        rw [Nat.add_mul]
      omega
    have hdiv : x / Nat.sqrt x < Nat.sqrt x + 3 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hlt hle)
    omega

/-- Exact stopping criterion: for `y ≥ s`, `(y + x / y) / 2 < y` whenever `y ≥ s + 1`. -/
private theorem newton_lt_of_gt {x y : Nat} (hy : Nat.sqrt x + 1 ≤ y) :
    (y + x / y) / 2 < y := by
  have := div_le_sqrt_of_gt hy
  omega

/-- Exact stopping criterion at fixed point: `(s + x / s) / 2 ≥ s`. -/
private theorem newton_ge_self_at_sqrt {x : Nat} (hx : 2 ≤ x) :
    Nat.sqrt x ≤ (Nat.sqrt x + x / Nat.sqrt x) / 2 :=
  newton_ge_sqrt hx (Nat.le_refl _)

/-- Linear halving of excess: for `y ≥ s + 1`, `next - s ≤ (y - s) / 2`. -/
private theorem newton_linear_shrink {x y : Nat} (hy : Nat.sqrt x + 1 ≤ y) :
    (y + x / y) / 2 - Nat.sqrt x ≤ (y - Nat.sqrt x) / 2 := by
  have := div_le_sqrt_of_gt hy
  omega

/-- Exact single-step convergence from `y = s + 1` to `s`. -/
private theorem newton_from_succ_eq_sqrt {x : Nat} (hx : 2 ≤ x) :
    ((Nat.sqrt x + 1) + x / (Nat.sqrt x + 1)) / 2 = Nat.sqrt x := by
  have hge := newton_ge_sqrt hx (by omega : Nat.sqrt x ≤ Nat.sqrt x + 1)
  have hlt := newton_lt_of_gt (x := x) (y := Nat.sqrt x + 1) (Nat.le_refl _)
  omega

/-- **Quadratic Convergence Step (`newton_quad_shrink`)**:
    For any `y ≥ s + 1`, if `c * (y - (s + 1)) ≤ s`, then for `next = (y + x / y) / 2`:
    `(2 * c * c) * (next - (s + 1)) ≤ s`!
    Zero real numbers or logarithms — pure exact `Nat` algebra! -/
private theorem newton_quad_shrink {x y c : Nat} (hx : 2 ≤ x) (hy : Nat.sqrt x + 1 ≤ y)
    (hc : c * (y - (Nat.sqrt x + 1)) ≤ Nat.sqrt x) :
    (2 * c * c) * ((y + x / y) / 2 - (Nat.sqrt x + 1)) ≤ Nat.sqrt x := by
  let s := Nat.sqrt x
  let next := (y + x / y) / 2
  by_cases hle : next ≤ s + 1
  · have hz : next - (s + 1) = 0 := by omega
    change (2 * c * c) * (next - (s + 1)) ≤ s
    rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  · have hsPos : 1 ≤ s := by
      have hlt := Nat.lt_succ_sqrt x
      by_cases h0 : s = 0
      · rw [show Nat.sqrt x = 0 from h0] at hlt; omega
      · omega
    have hltX : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
    have hNextMul : 2 * next ≤ y + x / y := Nat.mul_div_le (y + x / y) 2
    have hDivMul : y * (x / y) ≤ x := Nat.mul_div_le x y
    have h2yNext : 2 * y * next ≤ y * y + x := by
      calc 2 * y * next
          = y * (2 * next) := by rw [Nat.mul_comm 2 y, Nat.mul_assoc]
        _ ≤ y * (y + x / y) := Nat.mul_le_mul_left y hNextMul
        _ = y * y + y * (x / y) := Nat.mul_add y y (x / y)
        _ ≤ y * y + x := Nat.add_le_add_left hDivMul _
    -- Let e = y - (s + 1). Show 2 * y * (next - (s + 1)) ≤ e * e.
    let e := y - (s + 1)
    have hyEq : y = (s + 1) + e := by omega
    have hQuadKey : 2 * y * (next - (s + 1)) ≤ e * e := by
      have hLHS : 2 * y * (next - (s + 1)) + 2 * y * (s + 1) = 2 * y * next := by
        rw [← Nat.mul_add]; congr 1; omega
      have hRHS : y * y + (s + 1) * (s + 1) = e * e + 2 * y * (s + 1) := by
        have h1 : y * y = (s + 1) * (s + 1) + 2 * ((s + 1) * e) + e * e := by
          calc y * y
              = ((s + 1) + e) * ((s + 1) + e) := by rw [hyEq]
            _ = (s + 1) * ((s + 1) + e) + e * ((s + 1) + e) := Nat.add_mul ..
            _ = ((s + 1) * (s + 1) + (s + 1) * e) + (e * (s + 1) + e * e) := by
                rw [Nat.mul_add (s + 1) (s + 1) e, Nat.mul_add e (s + 1) e]
            _ = (s + 1) * (s + 1) + 2 * ((s + 1) * e) + e * e := by
                rw [Nat.mul_comm e (s + 1)]; omega
        have h2 : 2 * y * (s + 1) = 2 * ((s + 1) * (s + 1)) + 2 * ((s + 1) * e) := by
          calc 2 * y * (s + 1)
              = 2 * (((s + 1) + e) * (s + 1)) := by rw [hyEq, Nat.mul_assoc]
            _ = 2 * ((s + 1) * (s + 1) + e * (s + 1)) := by rw [Nat.add_mul]
            _ = 2 * ((s + 1) * (s + 1)) + 2 * (e * (s + 1)) := Nat.mul_add ..
            _ = 2 * ((s + 1) * (s + 1)) + 2 * ((s + 1) * e) := by rw [Nat.mul_comm e (s + 1)]
        omega
      omega
    have h2sNext : 2 * s * (next - (s + 1)) ≤ e * e := by
      have : 2 * s * (next - (s + 1)) ≤ 2 * y * (next - (s + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
      exact Nat.le_trans this hQuadKey
    have hMulC2 : s * ((2 * c * c) * (next - (s + 1))) ≤ s * s := by
      calc s * ((2 * c * c) * (next - (s + 1)))
          = (c * c) * (2 * s * (next - (s + 1))) := by ac_rfl
        _ ≤ (c * c) * (e * e) := Nat.mul_le_mul_left (c * c) h2sNext
        _ = (c * e) * (c * e) := by ac_rfl
        _ ≤ s * s := Nat.mul_le_mul hc hc
    exact Nat.le_of_mul_le_mul_left hMulC2 hsPos

/-- Doubling-squaring sequence `quadC k`: `1, 2, 8, 128, 32768, 2^31, 2^63`. -/
private def quadC : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * quadC k * quadC k

private theorem quadC_six : 2 ^ 32 ≤ quadC 6 := by decide

/-- One-step `UInt64` unfolding of `isqrtLoop` with zero wraparound. -/
private theorem isqrtLoop_step_eq (x y fuel : UInt64)
    (hx : 2 ≤ x.toNat) (hyGe : Nat.sqrt x.toNat ≤ y.toNat) (hyHi : y.toNat ≤ 2 ^ 40)
    (hFuel : 1 ≤ fuel.toNat) :
    let nxtNat := (y.toNat + x.toNat / y.toNat) / 2
    let nxtU64 := (y + x / y) >>> 1
    nxtU64.toNat = nxtNat ∧
    isqrtLoop x y fuel =
      if nxtNat ≥ y.toNat then y else isqrtLoop x nxtU64 (fuel - 1) := by
  have hsLt : Nat.sqrt x.toNat < 2 ^ 32 := by
    have hsq := Nat.sqrt_le x.toNat
    have hxlt := x.toNat_lt
    by_cases h : Nat.sqrt x.toNat < 2 ^ 32
    · exact h
    · exfalso
      have hge : 2 ^ 32 ≤ Nat.sqrt x.toNat := Nat.le_of_not_lt h
      have hmul : 2 ^ 32 * 2 ^ 32 ≤ Nat.sqrt x.toNat * Nat.sqrt x.toNat := Nat.mul_le_mul hge hge
      omega
  have hDivLe : x.toNat / y.toNat ≤ Nat.sqrt x.toNat + 2 := div_le_sqrt_add2_of_ge hx hyGe
  have hDivEq : (x / y).toNat = x.toNat / y.toNat := UInt64.toNat_div x y
  have hAddNW : y.toNat + (x / y).toNat < 2 ^ 64 := by rw [hDivEq]; omega
  have hAddEq : (y + x / y).toNat = y.toNat + x.toNat / y.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAddNW, hDivEq]
  have hNxtEq : ((y + x / y) >>> 1).toNat = (y.toNat + x.toNat / y.toNat) / 2 := by
    have h1 : (1 : UInt64) = UInt64.ofNat 1 := rfl
    rw [h1, u64_rsh_toNat_gen _ 1 (by decide), hAddEq]
  have hFuelNe : fuel ≠ 0 := fun h0 => by subst h0; simp at hFuel
  refine ⟨hNxtEq, ?_⟩
  rw [isqrtLoop]
  simp only [hFuelNe, ↓reduceDIte]
  have hGeIff : ((y + x / y) >>> 1 ≥ y) ↔ ((y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat) := by
    rw [ge_iff_le, ge_iff_le, UInt64.le_iff_toNat_le, hNxtEq]
  by_cases hge : (y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat
  · have hgeU : (y + x / y) >>> 1 ≥ y := hGeIff.mpr hge
    simp [hge, hgeU]
  · have hgeU : ¬ ((y + x / y) >>> 1 ≥ y) := fun hc => hge (hGeIff.mp hc)
    simp [hge, hgeU]

/-- Quadratic-phase convergence: once `quadC k * (y - (s + 1)) ≤ s`, `isqrtLoop` converges to `s`
    in at most `(6 - k) + 2` fuel steps! -/
private theorem isqrtLoop_quad_converges (x : UInt64) (hx : 2 ≤ x.toNat) :
    ∀ (rem : Nat) (y fuel : UInt64),
      rem ≤ 6 →
      Nat.sqrt x.toNat ≤ y.toNat →
      y.toNat ≤ 2 ^ 40 →
      quadC (6 - rem) * (y.toNat - (Nat.sqrt x.toNat + 1)) ≤ Nat.sqrt x.toNat →
      rem + 2 ≤ fuel.toNat →
      (isqrtLoop x y fuel).toNat = Nat.sqrt x.toNat := by
  have hsLt : Nat.sqrt x.toNat < 2 ^ 32 := by
    have hsq := Nat.sqrt_le x.toNat
    have hxlt := x.toNat_lt
    by_cases h : Nat.sqrt x.toNat < 2 ^ 32
    · exact h
    · exfalso
      have hge : 2 ^ 32 ≤ Nat.sqrt x.toNat := Nat.le_of_not_lt h
      have hmul : 2 ^ 32 * 2 ^ 32 ≤ Nat.sqrt x.toNat * Nat.sqrt x.toNat := Nat.mul_le_mul hge hge
      omega
  intro rem
  induction rem with
  | zero =>
    intro y fuel _ hyGe hyHi hQ hFuel
    have hC6 : 2 ^ 32 ≤ quadC 6 := quadC_six
    have hE0 : y.toNat - (Nat.sqrt x.toNat + 1) = 0 := by
      by_cases hz : y.toNat - (Nat.sqrt x.toNat + 1) = 0
      · exact hz
      · exfalso
        have hpos : 1 ≤ y.toNat - (Nat.sqrt x.toNat + 1) := by omega
        have hmul : quadC 6 * 1 ≤ quadC 6 * (y.toNat - (Nat.sqrt x.toNat + 1)) :=
          Nat.mul_le_mul_left _ hpos
        simp at hQ hmul
        omega
    have hLeS1 : y.toNat ≤ Nat.sqrt x.toNat + 1 := by omega
    rcases isqrtLoop_step_eq x y fuel hx hyGe hyHi (by omega) with ⟨hNxtEq, hStep⟩
    rw [hStep]
    by_cases hEqS : y.toNat = Nat.sqrt x.toNat
    · have hStop : (y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat := by
        rw [hEqS]; exact newton_ge_self_at_sqrt hx
      simp only [hStop, ↓reduceIte]
      exact hEqS
    · have hEqS1 : y.toNat = Nat.sqrt x.toNat + 1 := by omega
      have hNxtS : (y.toNat + x.toNat / y.toNat) / 2 = Nat.sqrt x.toNat := by
        rw [hEqS1]; exact newton_from_succ_eq_sqrt hx
      have hNotStop : ¬ ((y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat) := by omega
      simp only [hNotStop, ↓reduceIte]
      have hFuel1 : 1 ≤ (fuel - 1).toNat := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      rcases isqrtLoop_step_eq x ((y + x / y) >>> 1) (fuel - 1) hx
        (by rw [hNxtEq, hNxtS]; exact Nat.le_refl _) (by rw [hNxtEq, hNxtS]; omega) hFuel1 with ⟨_, hStep2⟩
      rw [hStep2]
      have hStop2 : (((y + x / y) >>> 1).toNat + x.toNat / ((y + x / y) >>> 1).toNat) / 2 ≥
          ((y + x / y) >>> 1).toNat := by
        rw [hNxtEq, hNxtS]; exact newton_ge_self_at_sqrt hx
      simp only [hStop2, ↓reduceIte]
      rw [hNxtEq, hNxtS]
  | succ r ih =>
    intro y fuel hrLe hyGe hyHi hQ hFuel
    rcases isqrtLoop_step_eq x y fuel hx hyGe hyHi (by omega) with ⟨hNxtEq, hStep⟩
    rw [hStep]
    by_cases hEqS : y.toNat = Nat.sqrt x.toNat
    · have hStop : (y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat := by
        rw [hEqS]; exact newton_ge_self_at_sqrt hx
      simp only [hStop, ↓reduceIte]
      exact hEqS
    · have hyGt : Nat.sqrt x.toNat + 1 ≤ y.toNat := by omega
      have hLt : (y.toNat + x.toNat / y.toNat) / 2 < y.toNat := newton_lt_of_gt hyGt
      have hNotStop : ¬ ((y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat) := by omega
      simp only [hNotStop, ↓reduceIte]
      have hQNext : quadC (6 - r) * (((y + x / y) >>> 1).toNat - (Nat.sqrt x.toNat + 1)) ≤ Nat.sqrt x.toNat := by
        rw [hNxtEq, show 6 - r = (6 - (r + 1)) + 1 by omega]
        unfold quadC
        exact newton_quad_shrink hx hyGt hQ
      have hFuel1 : r + 2 ≤ (fuel - 1).toNat := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      exact ih ((y + x / y) >>> 1) (fuel - 1) (by omega)
        (by rw [hNxtEq]; exact newton_ge_sqrt hx hyGe)
        (by rw [hNxtEq]; omega)
        hQNext hFuel1

/-- Linear-halving phase convergence: if `y - s ≤ 2^m * s` and `fuel ≥ m + 8`,
    `isqrtLoop` converges to `Nat.sqrt x.toNat`! -/
private theorem isqrtLoop_linear_converges (x : UInt64) (hx : 2 ≤ x.toNat) :
    ∀ (m : Nat) (y fuel : UInt64),
      Nat.sqrt x.toNat ≤ y.toNat →
      y.toNat ≤ 2 ^ 40 →
      y.toNat - Nat.sqrt x.toNat ≤ 2 ^ m * Nat.sqrt x.toNat →
      m + 8 ≤ fuel.toNat →
      (isqrtLoop x y fuel).toNat = Nat.sqrt x.toNat := by
  intro m
  induction m with
  | zero =>
    intro y fuel hyGe hyHi hExcess hFuel
    have hQ : quadC (6 - 6) * (y.toNat - (Nat.sqrt x.toNat + 1)) ≤ Nat.sqrt x.toNat := by
      simp [quadC] at hExcess ⊢; omega
    exact isqrtLoop_quad_converges x hx 6 y fuel (Nat.le_refl _) hyGe hyHi hQ (by omega)
  | succ m' ih =>
    intro y fuel hyGe hyHi hExcess hFuel
    rcases isqrtLoop_step_eq x y fuel hx hyGe hyHi (by omega) with ⟨hNxtEq, hStep⟩
    rw [hStep]
    by_cases hEqS : y.toNat = Nat.sqrt x.toNat
    · have hStop : (y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat := by
        rw [hEqS]; exact newton_ge_self_at_sqrt hx
      simp only [hStop, ↓reduceIte]
      exact hEqS
    · have hyGt : Nat.sqrt x.toNat + 1 ≤ y.toNat := by omega
      have hLt : (y.toNat + x.toNat / y.toNat) / 2 < y.toNat := newton_lt_of_gt hyGt
      have hNotStop : ¬ ((y.toNat + x.toNat / y.toNat) / 2 ≥ y.toNat) := by omega
      simp only [hNotStop, ↓reduceIte]
      have hShrink : ((y + x / y) >>> 1).toNat - Nat.sqrt x.toNat ≤ 2 ^ m' * Nat.sqrt x.toNat := by
        rw [hNxtEq]
        have hHalf := newton_linear_shrink hyGt
        have hPow : 2 ^ (m' + 1) * Nat.sqrt x.toNat = 2 * (2 ^ m' * Nat.sqrt x.toNat) := by
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ m') 2, Nat.mul_assoc]
        omega
      have hFuel1 : m' + 8 ≤ (fuel - 1).toNat := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; omega)), h1]; omega
      exact ih ((y + x / y) >>> 1) (fuel - 1)
        (by rw [hNxtEq]; exact newton_ge_sqrt hx hyGe)
        (by rw [hNxtEq]; omega)
        hShrink hFuel1

/-- Helper bounding `g0 = (x >>> k) + 1` for each of the 3 upper bit-length-halving branches. -/
private theorem isqrt_branch_bounds (x : UInt64) (k : Nat) (hk : k < 64)
    (hLo : 2 ^ (2 * k) ≤ x.toNat) (hHi : x.toNat < 2 ^ (2 * (k + 8)))
    (hCap : 2 ^ (k + 16) ≤ 2 ^ 40) :
    let g0 := (x >>> UInt64.ofNat k) + 1
    Nat.sqrt x.toNat ≤ g0.toNat ∧
    g0.toNat ≤ 2 ^ 40 ∧
    g0.toNat - Nat.sqrt x.toNat ≤ 512 * Nat.sqrt x.toNat := by
  let s := Nat.sqrt x.toNat
  have hsq : s * s ≤ x.toNat := Nat.sqrt_le x.toNat
  have hlt : x.toNat < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x.toNat
  have hsGe : 2 ^ k ≤ s := by
    by_cases h : 2 ^ k ≤ s
    · exact h
    · exfalso
      have hle : s + 1 ≤ 2 ^ k := by omega
      have hmul : (s + 1) * (s + 1) ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hle hle
      have hpow : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← Nat.pow_add, Nat.two_mul]
      omega
  have hsLt : s < 2 ^ (k + 8) := by
    by_cases h : s < 2 ^ (k + 8)
    · exact h
    · exfalso
      have hge : 2 ^ (k + 8) ≤ s := Nat.le_of_not_lt h
      have hmul : 2 ^ (k + 8) * 2 ^ (k + 8) ≤ s * s := Nat.mul_le_mul hge hge
      have hpow : 2 ^ (k + 8) * 2 ^ (k + 8) = 2 ^ (2 * (k + 8)) := by rw [← Nat.pow_add, Nat.two_mul]
      omega
  have hRsh : (x >>> UInt64.ofNat k).toNat = x.toNat / 2 ^ k := u64_rsh_toNat_gen x k hk
  have hDivHi : x.toNat / 2 ^ k < 2 ^ (k + 16) := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ k * 2 ^ (k + 16) = 2 ^ (2 * (k + 8)) := by rw [← Nat.pow_add]; congr 1; omega
    omega
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hAddNW : (x >>> UInt64.ofNat k).toNat + (1 : UInt64).toNat < 2 ^ 64 := by
    rw [hRsh, h1]; omega
  have hG0 : ((x >>> UInt64.ofNat k) + 1).toNat = x.toNat / 2 ^ k + 1 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hAddNW, hRsh, h1]
  have hPowPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hDivGe : s ≤ x.toNat / 2 ^ k := by
    apply (Nat.le_div_iff_mul_le hPowPos).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left s hsGe) hsq
  have hDivUp : x.toNat / 2 ^ k ≤ 256 * (s + 1) := by
    have hMul : x.toNat < 2 ^ k * (256 * (s + 1) + 1) := by
      have h1' : (s + 1) * (s + 1) ≤ 2 ^ (k + 8) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      have h2' : 2 ^ (k + 8) = 2 ^ k * 256 := Nat.pow_add 2 k 8
      rw [h2', Nat.mul_assoc] at h1'
      have h3' : 2 ^ k * (256 * (s + 1)) ≤ 2 ^ k * (256 * (s + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.lt_of_lt_of_le hlt (Nat.le_trans h1' h3')
    have := Nat.div_lt_of_lt_mul hMul
    omega
  have hsPos : 1 ≤ s := Nat.le_trans (Nat.pow_pos (by decide)) hsGe
  refine ⟨by rw [hG0]; omega, by rw [hG0]; omega, by rw [hG0]; omega⟩

/-- **THEOREM (`isqrt64_exact`)**:
    For EVERY `x : UInt64`, `isqrt64 x` computes the EXACT mathematical floor square root
    `Nat.sqrt x.toNat` (zero overflow, guaranteed convergence within `fuel = 32`)! -/
theorem isqrt64_exact (x : UInt64) : (isqrt64 x).toNat = Nat.sqrt x.toNat := by
  unfold isqrt64
  by_cases h01 : x ≤ 1
  · simp only [h01, ↓reduceIte]
    have hle : x.toNat ≤ 1 := UInt64.le_iff_toNat_le.mp h01
    have hsq := Nat.sqrt_le x.toNat
    have hlt := Nat.lt_succ_sqrt x.toNat
    have hcases : x.toNat = 0 ∨ x.toNat = 1 := by omega
    rcases hcases with h | h
    · rw [h] at hsq hlt ⊢
      by_cases hs0 : Nat.sqrt 0 = 0
      · exact hs0.symm
      · exfalso
        have hge : 1 ≤ Nat.sqrt 0 := by omega
        have := Nat.mul_le_mul hge hge
        omega
    · rw [h] at hsq hlt ⊢
      by_cases hs1 : Nat.sqrt 1 = 1
      · exact hs1.symm
      · exfalso
        by_cases hs0 : Nat.sqrt 1 = 0
        · rw [hs0] at hlt; omega
        · have hge : 2 ≤ Nat.sqrt 1 := by omega
          have := Nat.mul_le_mul hge hge
          omega
  · simp only [h01, ↓reduceIte]
    have hxGe2 : 2 ≤ x.toNat := by
      have : ¬ (x.toNat ≤ 1) := fun h => h01 (UInt64.le_iff_toNat_le.mpr h)
      omega
    have hFuel : 9 + 8 ≤ (32 : UInt64).toNat := by decide
    have hPow9 : 2 ^ 9 = 512 := rfl
    by_cases h32 : x ≥ 0x100000000
    · simp only [h32, ↓reduceIte]
      have hxGe32 : 2 ^ 32 ≤ x.toNat := by
        have := UInt64.le_iff_toNat_le.mp h32
        have hC : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
        omega
      by_cases h48 : x ≥ 0x1000000000000
      · simp only [h48, ↓reduceIte]
        have hxGe48 : 2 ^ 48 ≤ x.toNat := by
          have := UInt64.le_iff_toNat_le.mp h48
          have hC : (0x1000000000000 : UInt64).toNat = 2 ^ 48 := by decide
          omega
        have ⟨hGe, hHi, hEx⟩ := isqrt_branch_bounds x 24 (by decide) hxGe48 x.toNat_lt (by decide)
        exact isqrtLoop_linear_converges x hxGe2 9 ((x >>> 24) + 1) 32 hGe hHi (by rw [hPow9]; exact hEx) hFuel
      · simp only [h48, ↓reduceIte]
        have hxLt48 : x.toNat < 2 ^ 48 := by
          have hC : (0x1000000000000 : UInt64).toNat = 2 ^ 48 := by decide
          have : ¬ (2 ^ 48 ≤ x.toNat) := fun h => h48 (UInt64.le_iff_toNat_le.mpr (by rw [hC]; exact h))
          omega
        have ⟨hGe, hHi, hEx⟩ := isqrt_branch_bounds x 16 (by decide) hxGe32 hxLt48 (by decide)
        exact isqrtLoop_linear_converges x hxGe2 9 ((x >>> 16) + 1) 32 hGe hHi (by rw [hPow9]; exact hEx) hFuel
    · simp only [h32, ↓reduceIte]
      have hxLt32 : x.toNat < 2 ^ 32 := by
        have hC : (0x100000000 : UInt64).toNat = 2 ^ 32 := by decide
        have : ¬ (2 ^ 32 ≤ x.toNat) := fun h => h32 (UInt64.le_iff_toNat_le.mpr (by rw [hC]; exact h))
        omega
      by_cases h16 : x ≥ 0x10000
      · simp only [h16, ↓reduceIte]
        have hxGe16 : 2 ^ 16 ≤ x.toNat := by
          have := UInt64.le_iff_toNat_le.mp h16
          have hC : (0x10000 : UInt64).toNat = 2 ^ 16 := by decide
          omega
        have ⟨hGe, hHi, hEx⟩ := isqrt_branch_bounds x 8 (by decide) hxGe16 hxLt32 (by decide)
        exact isqrtLoop_linear_converges x hxGe2 9 ((x >>> 8) + 1) 32 hGe hHi (by rw [hPow9]; exact hEx) hFuel
      · simp only [h16, ↓reduceIte]
        have hxLt16 : x.toNat < 2 ^ 16 := by
          have hC : (0x10000 : UInt64).toNat = 2 ^ 16 := by decide
          have : ¬ (2 ^ 16 ≤ x.toNat) := fun h => h16 (UInt64.le_iff_toNat_le.mpr (by rw [hC]; exact h))
          omega
        let s := Nat.sqrt x.toNat
        have hsq : s * s ≤ x.toNat := Nat.sqrt_le x.toNat
        have hlt : x.toNat < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x.toNat
        have hsPos : 1 ≤ s := by
          by_cases h0 : s = 0
          · rw [h0] at hlt; omega
          · omega
        have hsLt : s < 256 := by
          by_cases h : s < 256
          · exact h
          · exfalso
            have hge : 256 ≤ s := Nat.le_of_not_lt h
            have hmul : 256 * 256 ≤ s * s := Nat.mul_le_mul hge hge
            omega
        have hRsh : (x >>> 1).toNat = x.toNat / 2 := u64_rsh_toNat_gen x 1 (by decide)
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hG0 : ((x >>> 1) + 1).toNat = x.toNat / 2 + 1 := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [hRsh, h1]; omega), hRsh, h1]
        have hGe : s ≤ ((x >>> 1) + 1).toNat := by
          rw [hG0]
          by_cases hs1 : s = 1
          · omega
          · have h2s : 2 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
            omega
        have hHi : ((x >>> 1) + 1).toNat ≤ 2 ^ 40 := by rw [hG0]; omega
        have hEx : ((x >>> 1) + 1).toNat - s ≤ 512 * s := by
          rw [hG0]
          have h1' : (s + 1) * (s + 1) ≤ 256 * (s + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        exact isqrtLoop_linear_converges x hxGe2 9 ((x >>> 1) + 1) 32 hGe hHi (by rw [hPow9]; exact hEx) hFuel

/-- **THEOREM (`isqrt64_sq_le`)**: `(isqrt64 x)^2 ≤ x` for every `x : UInt64`. -/
theorem isqrt64_sq_le (x : UInt64) : (isqrt64 x).toNat * (isqrt64 x).toNat ≤ x.toNat := by
  rw [isqrt64_exact]
  exact Nat.sqrt_le x.toNat

/-- **THEOREM (`isqrt64_lt_succ_sq`)**: `x < (isqrt64 x + 1)^2` for every `x : UInt64`. -/
theorem isqrt64_lt_succ_sq (x : UInt64) :
    x.toNat < ((isqrt64 x).toNat + 1) * ((isqrt64 x).toNat + 1) := by
  rw [isqrt64_exact]
  exact Nat.lt_succ_sqrt x.toNat

/-- **THEOREM (`isqrt64_spec_bounds`)**:
    Combined exact floor square-root characterization for every `x : UInt64`. -/
theorem isqrt64_spec_bounds (x : UInt64) :
    (isqrt64 x).toNat * (isqrt64 x).toNat ≤ x.toNat ∧
    x.toNat < ((isqrt64 x).toNat + 1) * ((isqrt64 x).toNat + 1) :=
  ⟨isqrt64_sq_le x, isqrt64_lt_succ_sq x⟩

/-- Unique characterization helper: if `r^2 ≤ x < (r + 1)^2`, then `isqrt64 x = r`. -/
theorem isqrt64_eq_of_bounds (x r : UInt64)
    (hLo : r.toNat * r.toNat ≤ x.toNat)
    (hHi : x.toNat < (r.toNat + 1) * (r.toNat + 1)) :
    isqrt64 x = r := by
  apply UInt64.toNat_inj.mp
  have ⟨hSq, hSucc⟩ := isqrt64_spec_bounds x
  by_cases hlt : (isqrt64 x).toNat < r.toNat
  · exfalso
    have hle : (isqrt64 x).toNat + 1 ≤ r.toNat := by omega
    have := Nat.mul_le_mul hle hle
    omega
  · by_cases hgt : r.toNat < (isqrt64 x).toNat
    · exfalso
      have hle : r.toNat + 1 ≤ (isqrt64 x).toNat := by omega
      have := Nat.mul_le_mul hle hle
      omega
    · omega

/-- Concrete boundary witnesses (including the 13-step worst cases `2^48 - 1` and `2^64 - 1`). -/
theorem isqrt64_boundary_witnesses :
    isqrt64 0 = 0 ∧
    isqrt64 1 = 1 ∧
    isqrt64 2 = 1 ∧
    isqrt64 0x0000FFFFFFFFFFFF = 0xFFFFFF ∧
    isqrt64 0xFFFFFFFFFFFFFFFF = 0xFFFFFFFF :=
  ⟨isqrt64_eq_of_bounds 0 0 (by decide) (by decide),
   isqrt64_eq_of_bounds 1 1 (by decide) (by decide),
   isqrt64_eq_of_bounds 2 1 (by decide) (by decide),
   isqrt64_eq_of_bounds 0x0000FFFFFFFFFFFF 0xFFFFFF (by decide) (by decide),
   isqrt64_eq_of_bounds 0xFFFFFFFFFFFFFFFF 0xFFFFFFFF (by decide) (by decide)⟩

end LeanSVM.Math

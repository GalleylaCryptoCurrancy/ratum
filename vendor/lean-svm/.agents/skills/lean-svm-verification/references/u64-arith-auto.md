# §39. Exact checked word arithmetic with `svm_u64_arith`

Use `svm_u64_arith` after peeling a handler, or directly on hypotheses describing successful arithmetic calls.
It extracts result equalities and guards, translates word arithmetic in the hypotheses and goal, and tries `omega`.
A `grind only` fallback transports equalities through terms such as a quotient of a product.
Use `svm_u64_norm` to keep the normalized proof state for another tactic or a domain-specific lemma.
Both tactics are exported by `LeanSVM.Verify`. Each example below is a standalone Lean input.

## From successful execution to an exact balance

For checked addition and multiplication, success supplies the strict upper bound on the mathematical result.
Subtraction supplies the debit guard and the conservation equation. Division supplies a positive divisor.
All four preserve state. Compiled floor and ceiling division require eight bytes of stack room at the call.
The tactic accepts `8 ≤ s.stackSp.toNat` or derives it from a suitable `MathSpecs.StackRoom s n`.
The extracted floor and ceiling facts include both rational sandwiches and the one-unit ceiling gap.
The tactic also recognizes the typed floor, ceiling, basis-point and custom-error wrappers.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.UInt64ArithAuto

#check checkedAdd64_nat
#check checkedSub64_nat
#check checkedMul64_nat
#check checkedDiv64_nat
#check mulDiv64_nat
#check mulDiv64Ceil_nat

example (balance deposit rate scale gross fee net : UInt64) (s t u v : SvmState)
    (credit : checkedAdd64 balance deposit s = .ok gross t)
    (room : MathSpecs.StackRoom s 16)
    (charge : mulDivFloor64 deposit rate scale t = .ok fee u)
    (debit : checkedSub64 gross fee Err.insufficientFunds u = .ok net v) :
    net.toNat + deposit.toNat * rate.toNat / scale.toNat = balance.toNat + deposit.toNat := by
  svm_u64_arith

example (a b d floor ceil : UInt64) (s t u : SvmState) (room : 8 ≤ s.stackSp.toNat)
    (down : Math.mulDiv64 a b d s = .ok floor t) (up : Math.mulDiv64Ceil a b d s = .ok ceil u) :
    floor ≤ ceil ∧ ceil.toNat ≤ floor.toNat + 1 := by svm_u64_arith
```

## Machine operations and guards

`svm_u64_norm` introduces `UInt64.toNat_lt` and both signed range bounds for the projections it encounters.
Addition, subtraction, multiplication and left shift simplify to unbounded arithmetic when their guards hold.
The fallback retains the machine modulus. Shift counts use their low six bits. Signed division uses
`Int.tdiv` and signed remainder uses `Int.tmod`. The quotient of the minimum signed value by `-1` wraps.

```lean
import LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.Verify.UInt64ArithAuto

#check signed_div
#check toNat_shiftLeft_exact
#check beq_toNat

example (x y : UInt64) (eq : (x != y) = false) : x.toNat = y.toNat := by svm_u64_arith
example (x : UInt64) : (x >>> 64).toNat = x.toNat := by svm_u64_arith
example : ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 := by svm_u64_arith
example (x y : Int64) (lo : -(2 ^ 63) ≤ x.toInt * y.toInt) (hi : x.toInt * y.toInt < 2 ^ 63) :
    (x * y).toInt = x.toInt * y.toInt := by svm_u64_arith
```

## Rounding and saturation

`mulDivFloor` and `mulDivCeil` use the widened natural product. With a positive denominator, multiplying
the floor and ceiling by the denominator brackets the exact numerator. The two quotients differ by at most one.
`mulDivSat` caps the floor at `2^64 - 1`. Its word bridge is `mulDiv64Sat_toNat`. All three pure models
return zero at denominator zero. The successful compiled calls carry a positive-denominator guard.
For a machine expression `a * b / d`, `word_mul_div` requires that the intermediate word product fits.

```lean
import LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.Verify LeanSVM.Verify.UInt64ArithAuto

#check word_mul_div
#check mulDiv_rounding
#check mulDivFloor_mono
#check mulDivCeil_mono
#check mulDivSat_mono
#check MathSpecs.floorMulDiv_anti_denom
#check mulDivCeil_anti_denom
#check mulDivSat_anti_denom
#check mulDivSat_bounds
#check mulDivSat_exact_iff
#check mulDivSat_eq_cap_iff
#check mulDiv_cancel_left
#check mulDiv_one_denom
#check MathAuto.mulDiv64CeilSat_toNat

example (a b d : Nat) (hd : 0 < d) : mulDivCeil a b d ≤ mulDivFloor a b d + 1 :=
  (mulDiv_rounding a b d hd).2.2.2

example (a b d : UInt64) (fits : mulDivFloor a.toNat b.toNat d.toNat < 2 ^ 64) :
    (mulDiv64Sat a b d).toNat = mulDivFloor a.toNat b.toNat d.toNat :=
  (mulDiv64Sat_toNat ..).trans ((mulDivSat_exact_iff ..).mpr fits)
```

## Biased funding indices and premium deltas

`BiasedU64.toSigned bias x` subtracts the origin in `Int`, so any word can serve as the bias.
Use `BiasedU64.add` and `sub` for unsigned increments. Use `addSigned_exact` and `subSigned_exact`
for two encoded operands. Their lower and upper bounds apply to the encoded result. Reflection around
the bias has the same representability condition. The sign and magnitude lemmas also apply at the extremes.
`clamp lo hi x` computes `min hi (max lo x)`. The sign bit and magnitude from the SDK's `biasedDelta64`
normalize alongside the direct conditional expression for absolute difference.

```lean
import LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.Verify.UInt64ArithAuto

#check BiasedU64.addSigned_exact
#check BiasedU64.subSigned_exact
#check BiasedU64.neg_exact
#check BiasedU64.nonneg
#check BiasedU64.magnitude
#check BiasedU64.clamp_signed

example (bias entry current : UInt64) (up : entry ≤ current) :
    BiasedU64.toSigned bias current - BiasedU64.toSigned bias entry = ((absDiff current entry).toNat : Int) := by
  svm_u64_arith
```

## Extending the normalizer

Tag a refinement of a project helper with `@[svm_u64_norm]`. Orient it from the machine projection to
the mathematical expression and state its overflow conditions as premises. Lean's `local` and `scoped`
attribute modifiers control where the rule applies. The same rule set works with `simp only [svm_u64_norm]`.

```lean
import LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.Verify LeanSVM.Verify.UInt64ArithAuto

namespace FeeExample

def doubleFee (fee : UInt64) : UInt64 := fee + fee

@[local svm_u64_norm] theorem doubleFee_nat (fee : UInt64) (fits : fee.toNat + fee.toNat < 2 ^ 64) :
    (doubleFee fee).toNat = fee.toNat + fee.toNat := MathAuto.toNat_add_eq fits

#check doubleFee_nat

example (fee : UInt64) (small : fee.toNat < 100) : (doubleFee fee).toNat < 200 := by svm_u64_arith

example (lo hi x : UInt64) : (clamp lo hi x).toNat = min hi.toNat (max lo.toNat x.toNat) := by
  simp only [svm_u64_norm]

end FeeExample
```

## Build-time checks

Each benchmark times the whole tactic call and fails the build at 1,500 heartbeats.
The settlement proof combines checked addition, floor fees, checked subtraction, a clamp, a biased signed
delta and an unsigned distance. The funding proof permits clipping at the upper bound. The per-lot fee proof
threads a checked product through ceiling division and checked division. The signed proof uses native `Int64`.
Hygiene v5 scans the engine namespace, including all four benchmark theorems.

```lean
import LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.Verify.UInt64ArithAuto

#check Bench.settlement
#check Bench.funding
#check Bench.ceilingFee
#check Bench.signedAdjustment
```

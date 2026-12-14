/-
  LeanSVM.Verify.MathAuto
  Reusable automation for `UInt64` / `Nat` DeFi checked arithmetic:

    1. `UInt64.toNat` wrap-free bridge lemmas, `.ok`-lifting lemmas for `checkedAdd64`,
       `checkedSub64`, `checkedMul64`, `mulDiv64`, `mulDiv64Ceil` and the pure saturating
       `mulDiv64CeilSat`, plus the `u64_arith` tactic (UInt64 → Nat, then `omega`);
    2. ceiling/floor/ratio/ADL-bleed algebra over `Nat` (pro-rata truncation floor,
       `ratio_preserved_add`, `ratio_preserved_sub`, floor/ceil roundtrip bleed, saturation
       characterisation).

  Builds on (does not duplicate) `LeanSVM.Verify.MathSpecs.ceilDiv` / `ceilMulDiv` /
  `mulDivCeilSatNat`.  Strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Lean
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.MathAuto

open LeanSVM LeanSVM.Verify
open LeanSVM.Verify.MathSpecs (ceilDiv ceilMulDiv mulDivCeilSatNat)

/-! ### 1. `UInt64.toNat` wrap-free bridges -/

theorem toNat_add_eq {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_eq {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

theorem toNat_mul_eq {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

theorem toNat_div_eq (a b : UInt64) : (a / b).toNat = a.toNat / b.toNat :=
  UInt64.toNat_div a b

theorem le_iff_toNat {a b : UInt64} : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
theorem lt_iff_toNat {a b : UInt64} : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
theorem eq_iff_toNat {a b : UInt64} : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm

/-- `UInt64.max` as a `Nat`. -/
theorem u64_max_eq : UInt64.size - 1 = 2 ^ 64 - 1 := rfl

/-! ### 2. `.ok`-lifting lemmas for compiled checked arithmetic -/

theorem checkedAdd64_lift {a b r : UInt64} {s s' : SvmState}
    (h : checkedAdd64 a b s = .ok r s') :
    r.toNat = a.toNat + b.toNat ∧ a.toNat + b.toNat < 2 ^ 64 ∧ s' = s := by
  have ⟨h1, _, h3, h4⟩ := (checkedAdd64_ok_iff a b r s s').mp h
  exact ⟨h3, h1, h4⟩

theorem checkedSub64_lift {a b err r : UInt64} {s s' : SvmState}
    (h : checkedSub64 a b err s = .ok r s') :
    r.toNat = a.toNat - b.toNat ∧ b.toNat ≤ a.toNat ∧ s' = s := by
  have ⟨h1, _, h3, h4⟩ := (checkedSub64_ok_iff a b err r s s').mp h
  exact ⟨h3, h1, h4⟩

theorem checkedMul64_lift {a b r : UInt64} {s s' : SvmState}
    (h : checkedMul64 a b s = .ok r s') :
    r.toNat = a.toNat * b.toNat ∧ a.toNat * b.toNat < 2 ^ 64 ∧ s' = s := by
  have ⟨h1, _, h3, h4⟩ := (checkedMul64_ok_iff a b r s s').mp h
  exact ⟨h3, h1, h4⟩

/-- `mulDiv64 .ok` ⇒ exact floor quotient (as `Nat`), nonzero divisor, and the floor
    sandwich `q * d ≤ a * b < (q + 1) * d`. Needs the 8-byte stack room the slow path uses. -/
theorem mulDiv64_lift {a b d q : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧
    q.toNat * d.toNat ≤ a.toNat * b.toNat ∧ a.toNat * b.toNat < (q.toNat + 1) * d.toNat := by
  have ⟨hd, hq, _⟩ := Math.mulDiv64_ok_spec a b d q s s' hSp h
  have ⟨h1, h2⟩ := MathSpecs.floorMulDiv_exact_sandwich a.toNat b.toNat d.toNat hd
  exact ⟨hd, hq, by rw [hq]; exact h1, by rw [hq]; exact h2⟩

/-- Fast-path variant: when `a = 0 ∨ b = 0 ∨ (a ||| b) ≤ 0xFFFFFFFF`, `s' = s`. -/
theorem mulDiv64_lift_fast {a b d q : UInt64} {s s' : SvmState}
    (hFast : a = 0 ∨ b = 0 ∨ (a ||| b) ≤ 0xFFFFFFFF)
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64 a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ s' = s :=
  have ⟨hd, hq, _⟩ := mulDiv64_lift hSp h
  ⟨hd, hq, MathSpecs.mulDiv64_fast_preserves_state a b d q s s' hFast h⟩

/-- `mulDiv64Ceil .ok` ⇒ exact ceiling quotient `(a*b + d - 1) / d` and the ceiling sandwich
    `a * b ≤ q * d < a * b + d`. -/
theorem mulDiv64Ceil_lift {a b d q : UInt64} {s s' : SvmState}
    (hSp : 8 ≤ s.stackSp.toNat) (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧
    a.toNat * b.toNat ≤ q.toNat * d.toNat ∧ q.toNat * d.toNat < a.toNat * b.toNat + d.toNat := by
  have ⟨hd, hq, _⟩ := Math.mulDiv64Ceil_ok_spec a b d q s s' hSp h
  have ⟨h1, h2⟩ := MathSpecs.ceilMulDiv_exact_sandwich a.toNat b.toNat d.toNat hd
  have hq' : q.toNat = ceilMulDiv a.toNat b.toNat d.toNat := hq
  exact ⟨hd, hq, by rw [hq']; exact h1, by rw [hq']; exact h2⟩

/-- Pure saturating ceiling multiply-divide: `min (2^64 - 1) ⌈a*b/d⌉` as a `UInt64`
    (`0` when `d = 0`). -/
def mulDiv64CeilSat (a b d : UInt64) : UInt64 :=
  UInt64.ofNat (mulDivCeilSatNat a.toNat b.toNat d.toNat)

theorem mulDiv64CeilSat_toNat (a b d : UInt64) :
    (mulDiv64CeilSat a b d).toNat = min (2 ^ 64 - 1) (ceilDiv (a.toNat * b.toNat) d.toNat) := by
  unfold mulDiv64CeilSat
  rw [UInt64.toNat_ofNat']
  have : mulDivCeilSatNat a.toNat b.toNat d.toNat
      = min (2 ^ 64 - 1) (ceilDiv (a.toNat * b.toNat) d.toNat) := rfl
  rw [this]
  exact Nat.mod_eq_of_lt (by have := Nat.min_le_left (2 ^ 64 - 1) (ceilDiv (a.toNat * b.toNat) d.toNat); omega)

/-- Saturation-free characterisation (`d > 0`):
    `a * b ≤ (2^64 - 1) * d ↔ mulDiv64CeilSat a b d = ⌈a*b/d⌉` (as `Nat`). -/
theorem mulDiv64CeilSat_exact_iff (a b d : UInt64) (hd : 0 < d.toNat) :
    a.toNat * b.toNat ≤ (2 ^ 64 - 1) * d.toNat ↔
      (mulDiv64CeilSat a b d).toNat = ceilDiv (a.toNat * b.toNat) d.toNat := by
  rw [mulDiv64CeilSat_toNat]
  have hMul := MathSpecs.ceilDiv_mul_ge (a.toNat * b.toNat) d.toNat hd
  constructor
  · intro h
    have hle : ceilDiv (a.toNat * b.toNat) d.toNat ≤ 2 ^ 64 - 1 := by
      have h1 := MathSpecs.ceilDiv_mono (d := d.toNat) h
      have h2 : ceilDiv ((2 ^ 64 - 1) * d.toNat) d.toNat = 2 ^ 64 - 1 := by
        unfold ceilDiv
        have : (2 ^ 64 - 1) * d.toNat + d.toNat - 1 = d.toNat * (2 ^ 64 - 1) + (d.toNat - 1) := by
          rw [Nat.mul_comm]; omega
        rw [this, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      omega
    omega
  · intro h
    have hle : ceilDiv (a.toNat * b.toNat) d.toNat ≤ 2 ^ 64 - 1 := by omega
    calc a.toNat * b.toNat ≤ ceilDiv (a.toNat * b.toNat) d.toNat * d.toNat := hMul
      _ ≤ (2 ^ 64 - 1) * d.toNat := Nat.mul_le_mul_right _ hle

/-! ### 3. `u64_arith` tactic -/

open Lean Elab Tactic Meta in
/-- Collect every `UInt64.toNat x` subterm of `e`. -/
private partial def collectToNat (e : Expr) (acc : Array Expr) : Array Expr :=
  match e with
  | .app f a =>
    let acc := if e.isAppOfArity ``UInt64.toNat 1 then
        (if acc.contains a then acc else acc.push a) else acc
    collectToNat a (collectToNat f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectToNat b (collectToNat t acc)
  | .letE _ t v b _ => collectToNat b (collectToNat v (collectToNat t acc))
  | .mdata _ b | .proj _ _ b => collectToNat b acc
  | _ => acc

open Lean Elab Tactic Meta in
/-- `u64_arith`: rewrite every `UInt64` comparison / equality / `+ - * /` / literal in the goal
    and all hypotheses to `Nat` (`UInt64.toNat`, with the exact `% 2^64` wrap semantics), add
    `x.toNat < 2^64` for every atom `x`, and finish with `omega`. Products of two variables stay
    opaque atoms (as in `omega`). Wrapping products with large literals can exceed `omega`'s
    elimination power: discharge those with `toNat_mul_eq` first. -/
elab "u64_arith" : tactic => do
  evalTactic (← `(tactic| try simp only [lt_iff_toNat, le_iff_toNat, eq_iff_toNat,
    UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_div,
    UInt64.toNat_ofNat, UInt64.toNat_ofNat', ne_eq, gt_iff_lt, ge_iff_le, Nat.reducePow, Nat.reduceMod] at *))
  if (← getGoals).isEmpty then return
  let mut atoms : Array Expr := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    atoms := collectToNat (← instantiateMVars d.type) atoms
  atoms := collectToNat (← instantiateMVars (← getMainTarget)) atoms
  for x in atoms do
    let stx ← `(tactic| have := UInt64.toNat_lt $(← Lean.Elab.Term.exprToSyntax x))
    evalTactic stx
  evalTactic (← `(tactic| omega))

/-! ### 4. Ceiling / floor algebra (`Nat`) -/

theorem ceilDiv_eq (a d : Nat) : ceilDiv a d = (a + d - 1) / d := rfl

theorem le_ceilDiv_mul (a d : Nat) (hd : 0 < d) : a ≤ ceilDiv a d * d :=
  MathSpecs.ceilDiv_mul_ge a d hd

theorem ceilDiv_mul_lt (a d : Nat) (hd : 0 < d) : ceilDiv a d * d < a + d :=
  (MathSpecs.ceilDiv_exact_sandwich a d hd).2

theorem floorDiv_le_ceilDiv (a d : Nat) (hd : 0 < d) : a / d ≤ ceilDiv a d :=
  MathSpecs.floor_le_ceil a d hd

theorem ceilDiv_le_floorDiv_add_one (a d : Nat) (hd : 0 < d) : ceilDiv a d ≤ a / d + 1 :=
  MathSpecs.ceil_le_floor_add_one a d hd

theorem ceilDiv_mono {a₁ a₂ : Nat} (d : Nat) (h : a₁ ≤ a₂) : ceilDiv a₁ d ≤ ceilDiv a₂ d :=
  MathSpecs.ceilDiv_mono h

/-- Least-upper-bound characterisation: `⌈a/d⌉ ≤ k ↔ a ≤ k * d`. -/
theorem ceilDiv_le_iff (a d k : Nat) (hd : 0 < d) : ceilDiv a d ≤ k ↔ a ≤ k * d := by
  constructor
  · intro h
    exact Nat.le_trans (le_ceilDiv_mul a d hd) (Nat.mul_le_mul_right _ h)
  · intro h
    unfold ceilDiv
    have h2 : a + d - 1 < d * (k + 1) := by rw [Nat.mul_succ, Nat.mul_comm d k]; omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h2)

/-- `⌈k*d/d⌉ = k`. -/
theorem ceilDiv_mul_self (k d : Nat) (hd : 0 < d) : ceilDiv (k * d) d = k :=
  Nat.le_antisymm ((ceilDiv_le_iff _ _ _ hd).mpr (Nat.le_refl _))
    (Nat.le_of_mul_le_mul_right (le_ceilDiv_mul _ _ hd) hd)

/-! ### 5. Pro-rata / share-pool truncation floor -/

/-- Exact truncation bound for a pro-rata floor `f = ⌊b * I / S⌋`, `S > 0`:
    `f * S ≤ b * I < f * S + S` (the "+1 share" truncation: `b * I / S < f + 1`), and
    `f ≥ 1` as soon as `S ≤ b * I`. -/
theorem prorata_floor_trunc (b I S : Nat) (hS : 0 < S) :
    b * I / S * S ≤ b * I ∧ b * I < b * I / S * S + S ∧ (S ≤ b * I → 1 ≤ b * I / S) := by
  have hEq := Nat.div_add_mod (b * I) S
  have hMod := Nat.mod_lt (b * I) hS
  have hc : S * (b * I / S) = b * I / S * S := Nat.mul_comm _ _
  refine ⟨by omega, by omega, fun h => ?_⟩
  exact (Nat.le_div_iff_mul_le hS).mpr (by omega)

/-- Floor lower bound: `k * S ≤ b * I → k ≤ ⌊b * I / S⌋` (so any share count whose value does
    not exceed the deposit is below the floor). -/
theorem prorata_floor_ge (b I S k : Nat) (hS : 0 < S) (h : k * S ≤ b * I) :
    k ≤ b * I / S :=
  (Nat.le_div_iff_mul_le hS).mpr h

/-- Value redeemable for the floor shares never exceeds the deposit, and the deposit loses
    strictly less than one share's worth `⌈S/I⌉`-wise: `b * I < (f + 1) * S`. -/
theorem prorata_floor_value (b I S : Nat) (hS : 0 < S) :
    b * I / S * S ≤ b * I ∧ b * I < (b * I / S + 1) * S := by
  have ⟨h1, h2, _⟩ := prorata_floor_trunc b I S hS
  exact ⟨h1, by rw [Nat.add_mul, Nat.one_mul]; exact h2⟩

/-! ### 6. Ratio / ADL-floor preservation -/

/-- Adding `qty` to the denominator side `a` with the floor-proportional `add = ⌊qty*b/a⌋`
    keeps the floor `a * S ≥ M * b`. -/
theorem ratio_preserved_add (a b S M qty add : Nat)
    (h : M * b ≤ a * S) (hAdd : add = qty * b / a) :
    M * (b + add) ≤ (a + qty) * S := by
  by_cases ha : a = 0
  · subst ha
    have : add = 0 := by rw [hAdd]; exact Nat.div_zero _
    subst this
    have : M * b = 0 := by omega
    rw [Nat.add_zero, Nat.zero_add, this]; exact Nat.zero_le _
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have h1 : add * a ≤ qty * b := by rw [hAdd]; exact Nat.div_mul_le_self _ _
    have h2 : a * (M * add) ≤ a * (qty * S) := by
      calc a * (M * add) = M * (add * a) := by ac_rfl
        _ ≤ M * (qty * b) := Nat.mul_le_mul_left _ h1
        _ = qty * (M * b) := by ac_rfl
        _ ≤ qty * (a * S) := Nat.mul_le_mul_left _ h
        _ = a * (qty * S) := by ac_rfl
    have h3 : M * add ≤ qty * S := Nat.le_of_mul_le_mul_left h2 hpos
    rw [Nat.mul_add, Nat.add_mul]
    omega

/-- Proportional close: removing `qty ≤ a` from `a` while removing the ceiling-proportional
    `red = ⌈qty*b/a⌉` from `b` keeps the floor `a * S ≥ M * b`. -/
theorem ratio_preserved_sub (a b S M qty red : Nat)
    (h : M * b ≤ a * S) (hq : qty ≤ a) (hRed : red = ceilDiv (qty * b) a) :
    M * (b - red) ≤ (a - qty) * S := by
  by_cases ha : a = 0
  · subst ha
    have : qty = 0 := by omega
    subst this
    have hr0 : red = 0 := by rw [hRed]; simp [ceilDiv]
    rw [hr0, Nat.sub_zero, Nat.sub_self, Nat.zero_mul]
    omega
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have hRedGe : qty * b ≤ red * a := by rw [hRed]; exact le_ceilDiv_mul _ _ hpos
    have hRedLe : red ≤ b := by
      rw [hRed, ceilDiv_le_iff _ _ _ hpos]
      calc qty * b ≤ a * b := Nat.mul_le_mul_right _ hq
        _ = b * a := Nat.mul_comm _ _
    obtain ⟨r, hr⟩ : ∃ r, b = red + r := ⟨b - red, by omega⟩
    have hsub : b - red = r := by omega
    obtain ⟨c, hc⟩ : ∃ c, a = qty + c := ⟨a - qty, by omega⟩
    have hsub2 : a - qty = c := by omega
    rw [hsub, hsub2]
    -- a * (M * r) ≤ a * (c * S)
    have key : a * (M * r) ≤ a * (c * S) := by
      have e1 : M * (qty * b) ≤ M * (red * a) := Nat.mul_le_mul_left _ hRedGe
      have e2 : c * (M * b) ≤ c * (a * S) := Nat.mul_le_mul_left _ h
      have e3 : a * (M * r) + M * (red * a) = M * (a * b) := by
        rw [hr]; simp only [Nat.mul_add]; ac_rfl
      have e4 : M * (a * b) = M * (qty * b) + c * (M * b) := by
        have : a * b = qty * b + c * b := by rw [hc]; exact Nat.add_mul _ _ _
        rw [this, Nat.mul_add]; ac_rfl
      have e5 : a * (c * S) = c * (a * S) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left key hpos

/-! ### 7. Roundtrip floor / ceil bleed -/

/-- Per-unit bleed: `⌈n/d⌉ - ⌊n/d⌋ ≤ 1`. -/
theorem bleed_le_one (n d : Nat) (hd : 0 < d) : ceilDiv n d - n / d ≤ 1 := by
  have := ceilDiv_le_floorDiv_add_one n d hd
  omega

/-- Exact (unreduced) amounts bleed nothing: `d ∣ n → ⌈n/d⌉ = ⌊n/d⌋`. -/
theorem bleed_zero_of_dvd (n d : Nat) (hd : 0 < d) (h : n % d = 0) :
    ceilDiv n d - n / d = 0 := by
  rw [MathSpecs.ceilDiv_eq_floor_of_dvd hd h]; omega

/-- Bleed is exactly one iff the division is inexact. -/
theorem bleed_eq_one_of_mod_pos (n d : Nat) (hd : 0 < d) (h : n % d ≠ 0) :
    ceilDiv n d - n / d = 1 := by
  rw [MathSpecs.ceilDiv_eq_floor_add_one_of_mod_pos hd h]; omega

theorem bleed_eq_zero_iff (n d : Nat) (hd : 0 < d) :
    ceilDiv n d - n / d = 0 ↔ n % d = 0 := by
  constructor
  · intro h
    by_cases hz : n % d = 0
    · exact hz
    · have := bleed_eq_one_of_mod_pos n d hd hz
      omega
  · exact bleed_zero_of_dvd n d hd

/-- Roundtrip over `k` units: charging `⌈·⌉` per unit and paying `⌊·⌋` per unit loses at most
    one per unit (`k * ⌊n/d⌋ ≤ k * ⌈n/d⌉ ≤ k * ⌊n/d⌋ + k`). -/
theorem bleed_units_le (k n d : Nat) (hd : 0 < d) :
    k * (n / d) ≤ k * ceilDiv n d ∧ k * ceilDiv n d ≤ k * (n / d) + k := by
  have h1 := floorDiv_le_ceilDiv n d hd
  have h2 := ceilDiv_le_floorDiv_add_one n d hd
  exact ⟨Nat.mul_le_mul_left _ h1, by
    calc k * ceilDiv n d ≤ k * (n / d + 1) := Nat.mul_le_mul_left _ h2
      _ = k * (n / d) + k := by rw [Nat.mul_add, Nat.mul_one]⟩

/-- Mul-div form: `⌈a*b/d⌉ - ⌊a*b/d⌋ ≤ 1`. -/
theorem bleed_mulDiv_le_one (a b d : Nat) (hd : 0 < d) :
    ceilMulDiv a b d - a * b / d ≤ 1 := bleed_le_one _ _ hd

/-! ### 8. Unit examples -/

example (a b : UInt64) (h : a < b) : a.toNat < b.toNat := by u64_arith
example (a b : UInt64) (h : a ≤ b) (hb : b < 10) : a + 5 < 15 := by u64_arith
example (a b : UInt64) (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat := by u64_arith
example (a : UInt64) (h : a < 1000) : a + 5 < 1005 := by u64_arith
example (a : UInt64) (h : a < 1000) : (a * 3).toNat = a.toNat * 3 :=
  toNat_mul_eq (by u64_arith)
example (a b c : UInt64) (h1 : a + b = c) (h2 : c ≥ a) : b.toNat + a.toNat = c.toNat := by
  u64_arith
example (a : UInt64) (h : a = 7) : a / 2 = 3 := by
  subst h; u64_arith

example (a b : UInt64) (s s' : SvmState) (r : UInt64) (h : checkedAdd64 a b s = .ok r s') :
    r.toNat = a.toNat + b.toNat ∧ s' = s :=
  ⟨(checkedAdd64_lift h).1, (checkedAdd64_lift h).2.2⟩

example (a b : UInt64) (hd : 0 < b.toNat) (h : a.toNat * 7 ≤ (2 ^ 64 - 1) * b.toNat) :
    (mulDiv64CeilSat a 7 b).toNat = ceilDiv (a.toNat * 7) b.toNat := by
  have := (mulDiv64CeilSat_exact_iff a 7 b hd).mp (by simpa using h)
  simpa using this

example (a b S M qty : Nat) (h : M * b ≤ a * S) :
    M * (b + qty * b / a) ≤ (a + qty) * S :=
  ratio_preserved_add a b S M qty _ h rfl

example (a b S M qty : Nat) (h : M * b ≤ a * S) (hq : qty ≤ a) :
    M * (b - ceilDiv (qty * b) a) ≤ (a - qty) * S :=
  ratio_preserved_sub a b S M qty _ h hq rfl

example (n d : Nat) (hd : 0 < d) : ceilDiv n d - n / d ≤ 1 := bleed_le_one n d hd

open Lean Meta in
#eval show MetaM Unit from do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.MathAuto."

end LeanSVM.Verify.MathAuto

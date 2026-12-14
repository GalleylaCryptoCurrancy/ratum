import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.HandlerStepAuto

/-! Exact arithmetic for machine words, biased indices and successful checked operations. -/

namespace LeanSVM.Verify.UInt64ArithAuto

open LeanSVM LeanSVM.Verify

/-! ### Word operations and comparisons -/

def clamp (lo hi x : UInt64) : UInt64 := min hi (max lo x)

def absDiff (a b : UInt64) : UInt64 := if a ≥ b then a - b else b - a

theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat :=
  minU64_toNat a b

theorem toNat_max (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  simp only [UInt64.max_def, apply_ite UInt64.toNat, UInt64.le_iff_toNat_le, Nat.max_def]

theorem toNat_clamp (lo hi x : UInt64) : (clamp lo hi x).toNat = min hi.toNat (max lo.toNat x.toNat) := by
  rw [clamp, toNat_min, toNat_max]

theorem clamp_in_range {lo hi x : UInt64} (lower : lo.toNat ≤ x.toNat) (upper : x.toNat ≤ hi.toNat) :
    clamp lo hi x = x := by
  apply UInt64.toNat_inj.mp
  rw [toNat_clamp, Nat.max_eq_right lower, Nat.min_eq_right upper]

theorem toNat_absDiff (a b : UInt64) : (absDiff a b).toNat = MathSpecs.natAbsDiff a.toNat b.toNat := by
  unfold absDiff MathSpecs.natAbsDiff
  split <;> rename_i h
  · have le := UInt64.le_iff_toNat_le.mp h
    rw [ite_eq_left le, MathAuto.toNat_sub_eq le]
  · have lt : ¬ b.toNat ≤ a.toNat := fun le => h (UInt64.le_iff_toNat_le.mpr le)
    rw [ite_eq_right lt, MathAuto.toNat_sub_eq (by omega)]

theorem toNat_shiftRight (x k : UInt64) : (x >>> k).toNat = x.toNat / 2 ^ (k.toNat % 64) := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_shiftLeft (x k : UInt64) :
    (x <<< k).toNat = x.toNat * 2 ^ (k.toNat % 64) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem toNat_shiftLeft_exact {x k : UInt64} (fits : x.toNat * 2 ^ (k.toNat % 64) < 2 ^ 64) :
    (x <<< k).toNat = x.toNat * 2 ^ (k.toNat % 64) := by
  rw [toNat_shiftLeft, Nat.mod_eq_of_lt fits]

theorem beq_toNat (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, MathAuto.eq_iff_toNat]

theorem bne_toNat (a b : UInt64) : (a != b) = decide (a.toNat ≠ b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, MathAuto.eq_iff_toNat]

theorem decide_lt_toNat (a b : UInt64) : decide (a < b) = decide (a.toNat < b.toNat) :=
  rfl

theorem decide_le_toNat (a b : UInt64) : decide (a ≤ b) = decide (a.toNat ≤ b.toNat) :=
  rfl

theorem signed_eq {a b : Int64} : a = b ↔ a.toInt = b.toInt := Int64.toInt_inj.symm

theorem signed_beq (a b : Int64) : (a == b) = decide (a.toInt = b.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, signed_eq]

theorem signed_bne (a b : Int64) : (a != b) = decide (a.toInt ≠ b.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, signed_eq]

theorem signed_exact {z : Int} (lo : -(2 ^ 63) ≤ z) (hi : z < 2 ^ 63) : z.bmod (2 ^ 64) = z :=
  Int.bmod_eq_of_le lo hi

theorem signed_add {a b : Int64} (lo : -(2 ^ 63) ≤ a.toInt + b.toInt) (hi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := (Int64.toInt_add ..).trans (signed_exact lo hi)

theorem signed_sub {a b : Int64} (lo : -(2 ^ 63) ≤ a.toInt - b.toInt) (hi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := (Int64.toInt_sub ..).trans (signed_exact lo hi)

theorem signed_mul {a b : Int64} (lo : -(2 ^ 63) ≤ a.toInt * b.toInt) (hi : a.toInt * b.toInt < 2 ^ 63) :
    (a * b).toInt = a.toInt * b.toInt := (Int64.toInt_mul ..).trans (signed_exact lo hi)

theorem signed_div {a b : Int64} (fits : a ≠ Int64.minValue ∨ b ≠ -1) :
    (a / b).toInt = a.toInt.tdiv b.toInt :=
  fits.elim (Int64.toInt_div_of_ne_left a b) (Int64.toInt_div_of_ne_right a b)

theorem toInt_reinterpret (x : UInt64) : x.toInt64.toInt = (x.toNat : Int).bmod (2 ^ 64) :=
  BitVec.toInt_eq_toNat_bmod x.toBitVec

/-! ### Widened products, directed rounding and saturation

The operands are natural numbers. A machine product may wrap before division.
The word bridge below therefore requires a bound on the product itself.
-/

abbrev mulDivFloor := MathSpecs.floorMulDiv
abbrev mulDivCeil := MathSpecs.ceilMulDiv

def mulDivSat (a b d : Nat) : Nat := min (2 ^ 64 - 1) (mulDivFloor a b d)

def mulDiv64Sat (a b d : UInt64) : UInt64 := UInt64.ofNat (mulDivSat a.toNat b.toNat d.toNat)

theorem mulDiv64Sat_toNat (a b d : UInt64) :
    (mulDiv64Sat a b d).toNat = mulDivSat a.toNat b.toNat d.toNat := by
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)

theorem word_mul_div {a b : UInt64} (d : UInt64) (fits : a.toNat * b.toNat < 2 ^ 64) :
    (a * b / d).toNat = mulDivFloor a.toNat b.toNat d.toNat := by
  rw [UInt64.toNat_div, MathAuto.toNat_mul_eq fits]
  rfl

theorem mulDivFloor_mono {a b c e : Nat} (d : Nat) (ha : a ≤ c) (hb : b ≤ e) :
    mulDivFloor a b d ≤ mulDivFloor c e d :=
  Nat.div_le_div_right (Nat.mul_le_mul ha hb)

theorem mulDivCeil_mono {a b c e : Nat} (d : Nat) (ha : a ≤ c) (hb : b ≤ e) :
    mulDivCeil a b d ≤ mulDivCeil c e d :=
  MathSpecs.ceilDiv_mono (Nat.mul_le_mul ha hb)

theorem mulDivSat_mono {a b c e : Nat} (d : Nat) (ha : a ≤ c) (hb : b ≤ e) :
    mulDivSat a b d ≤ mulDivSat c e d := by
  have := mulDivFloor_mono d ha hb
  unfold mulDivSat
  omega

theorem mulDivCeil_anti_denom (a b : Nat) {d e : Nat} (hd : 0 < d) (h : d ≤ e) :
    mulDivCeil a b e ≤ mulDivCeil a b d := by
  apply (MathAuto.ceilDiv_le_iff _ _ _ (Nat.lt_of_lt_of_le hd h)).mpr
  exact Nat.le_trans (MathSpecs.ceilMulDiv_mul_ge a b d hd) (Nat.mul_le_mul_left _ h)

theorem mulDivSat_anti_denom (a b : Nat) {d e : Nat} (hd : 0 < d) (h : d ≤ e) :
    mulDivSat a b e ≤ mulDivSat a b d := by
  have : mulDivFloor a b e ≤ mulDivFloor a b d := MathSpecs.floorMulDiv_anti_denom hd h
  unfold mulDivSat
  omega

theorem mulDivSat_bounds (a b d : Nat) :
    mulDivSat a b d ≤ mulDivFloor a b d ∧ mulDivSat a b d < 2 ^ 64 :=
  ⟨Nat.min_le_right .., Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)⟩

theorem mulDivSat_exact_iff (a b d : Nat) :
    mulDivSat a b d = mulDivFloor a b d ↔ mulDivFloor a b d < 2 ^ 64 := by
  unfold mulDivSat
  omega

theorem mulDiv_rounding (a b d : Nat) (hd : 0 < d) :
    mulDivFloor a b d * d ≤ a * b ∧ a * b ≤ mulDivCeil a b d * d ∧
    mulDivFloor a b d ≤ mulDivCeil a b d ∧ mulDivCeil a b d ≤ mulDivFloor a b d + 1 :=
  ⟨MathSpecs.floorMulDiv_mul_le a b d hd, MathSpecs.ceilMulDiv_mul_ge a b d hd,
    MathSpecs.mulDiv_ceil_sub_floor_le_one a b d hd⟩

theorem mulDivCeil_zero_left (b d : Nat) : mulDivCeil 0 b d = 0 := by
  simp [MathSpecs.ceilMulDiv, MathSpecs.ceilDiv_zero]

theorem mulDivCeil_zero_right (a d : Nat) : mulDivCeil a 0 d = 0 := by
  simp [MathSpecs.ceilMulDiv, MathSpecs.ceilDiv_zero]

theorem mulDivCeil_zero_denom (a b : Nat) : mulDivCeil a b 0 = 0 := by
  simp [MathSpecs.ceilMulDiv, MathSpecs.ceilDiv]

theorem mulDivSat_zero_left (b d : Nat) : mulDivSat 0 b d = 0 := by
  simp [mulDivSat, MathSpecs.floorMulDiv]

theorem mulDivSat_zero_right (a d : Nat) : mulDivSat a 0 d = 0 := by
  simp [mulDivSat, MathSpecs.floorMulDiv]

theorem mulDivSat_zero_denom (a b : Nat) : mulDivSat a b 0 = 0 := by
  simp [mulDivSat, MathSpecs.floorMulDiv]

theorem mulDivFloor_cancel (a d : Nat) (hd : 0 < d) : mulDivFloor a d d = a := Nat.mul_div_cancel a hd

theorem mulDivCeil_cancel (a d : Nat) (hd : 0 < d) : mulDivCeil a d d = a :=
  MathAuto.ceilDiv_mul_self a d hd

theorem mulDivSat_cancel (a d : Nat) (hd : 0 < d) : mulDivSat a d d = min (2 ^ 64 - 1) a := by
  rw [mulDivSat, mulDivFloor_cancel a d hd]

theorem mulDiv_one_denom (a b : Nat) :
    mulDivFloor a b 1 = a * b ∧ mulDivCeil a b 1 = a * b ∧ mulDivSat a b 1 = min (2 ^ 64 - 1) (a * b) := by
  simp [mulDivSat, MathSpecs.floorMulDiv, MathSpecs.ceilMulDiv, MathSpecs.ceilDiv]

theorem mulDivCeil_le_left {a b d : Nat} (hb : b ≤ d) : mulDivCeil a b d ≤ a := by
  cases d with
  | zero => rw [mulDivCeil_zero_denom]; exact Nat.zero_le _
  | succ d => exact (MathAuto.ceilDiv_le_iff _ _ _ (Nat.succ_pos d)).mpr (Nat.mul_le_mul_left a hb)

theorem mulDivCeil_le_right {a b d : Nat} (ha : a ≤ d) : mulDivCeil a b d ≤ b := by
  unfold mulDivCeil MathSpecs.ceilMulDiv
  rw [Nat.mul_comm]
  exact mulDivCeil_le_left ha

theorem mulDivSat_eq_cap_iff (a b d : Nat) :
    mulDivSat a b d = 2 ^ 64 - 1 ↔ 2 ^ 64 - 1 ≤ mulDivFloor a b d := by
  unfold mulDivSat
  omega

theorem mulDiv_cancel_left (a d : Nat) (hd : 0 < d) :
    mulDivFloor d a d = a ∧ mulDivCeil d a d = a ∧ mulDivSat d a d = min (2 ^ 64 - 1) a := by
  simpa only [mulDivSat, MathSpecs.floorMulDiv, MathSpecs.ceilMulDiv, Nat.mul_comm d a] using
    And.intro (mulDivFloor_cancel a d hd) (And.intro (mulDivCeil_cancel a d hd) (mulDivSat_cancel a d hd))

/-! ### Biased indices -/

namespace BiasedU64

def toSigned (bias x : UInt64) : Int := (x.toNat : Int) - bias.toNat

theorem add {x d : UInt64} (bias : UInt64) (fits : x.toNat + d.toNat < 2 ^ 64) :
    toSigned bias (x + d) = toSigned bias x + d.toNat := by
  simp only [toSigned, MathAuto.toNat_add_eq fits, Int.natCast_add]
  omega

theorem sub {x d : UInt64} (bias : UInt64) (fits : d.toNat ≤ x.toNat) :
    toSigned bias (x - d) = toSigned bias x - d.toNat := by
  simp only [toSigned, MathAuto.toNat_sub_eq fits]
  omega

/-- Add or subtract an encoded signed operand using an unsigned magnitude in each branch. -/
def addSigned (bias x y : UInt64) : UInt64 :=
  if bias ≤ y then x + (y - bias) else x - (bias - y)

def subSigned (bias x y : UInt64) : UInt64 :=
  if bias ≤ y then x - (y - bias) else x + (bias - y)

theorem addSigned_exact {bias x y : UInt64}
    (lo : 0 ≤ (x.toNat : Int) + toSigned bias y)
    (hi : (x.toNat : Int) + toSigned bias y < 2 ^ 64) :
    toSigned bias (addSigned bias x y) = toSigned bias x + toSigned bias y := by
  unfold addSigned
  unfold toSigned at lo hi
  split <;> rename_i h
  · have le := UInt64.le_iff_toNat_le.mp h
    rw [add bias (by rw [MathAuto.toNat_sub_eq le]; omega), MathAuto.toNat_sub_eq le]
    unfold toSigned
    omega
  · have nle : ¬ bias.toNat ≤ y.toNat := fun le => h (UInt64.le_iff_toNat_le.mpr le)
    have le : y.toNat ≤ bias.toNat := by omega
    rw [sub bias (by rw [MathAuto.toNat_sub_eq le]; omega), MathAuto.toNat_sub_eq le]
    unfold toSigned
    omega

theorem subSigned_exact {bias x y : UInt64}
    (lo : 0 ≤ (x.toNat : Int) - toSigned bias y)
    (hi : (x.toNat : Int) - toSigned bias y < 2 ^ 64) :
    toSigned bias (subSigned bias x y) = toSigned bias x - toSigned bias y := by
  unfold subSigned
  unfold toSigned at lo hi
  split <;> rename_i h
  · have le := UInt64.le_iff_toNat_le.mp h
    rw [sub bias (by rw [MathAuto.toNat_sub_eq le]; omega), MathAuto.toNat_sub_eq le]
    unfold toSigned
    omega
  · have nle : ¬ bias.toNat ≤ y.toNat := fun le => h (UInt64.le_iff_toNat_le.mpr le)
    have le : y.toNat ≤ bias.toNat := by omega
    rw [add bias (by rw [MathAuto.toNat_sub_eq le]; omega), MathAuto.toNat_sub_eq le]
    unfold toSigned
    omega

theorem zero_iff (bias x : UInt64) : toSigned bias x = 0 ↔ x.toNat = bias.toNat := by unfold toSigned; omega

theorem positive (bias x : UInt64) : 0 < toSigned bias x ↔ bias.toNat < x.toNat := by unfold toSigned; omega

theorem clamp_signed (bias lo hi x : UInt64) :
    toSigned bias (clamp lo hi x) = min (toSigned bias hi) (max (toSigned bias lo) (toSigned bias x)) := by
  simp only [toSigned, toNat_clamp]
  omega

/-- Reflect around the origin using a difference first, so doubling the bias cannot overflow. -/
def neg (bias x : UInt64) : UInt64 :=
  if bias ≤ x then bias - (x - bias) else bias + (bias - x)

theorem neg_exact {bias x : UInt64} (lo : 0 ≤ (2 : Int) * bias.toNat - x.toNat)
    (hi : (2 : Int) * bias.toNat - x.toNat < 2 ^ 64) :
    toSigned bias (neg bias x) = -toSigned bias x := by
  unfold neg toSigned
  split <;> rename_i h
  · have le := UInt64.le_iff_toNat_le.mp h
    rw [MathAuto.toNat_sub_eq (b := x - bias) (by rw [MathAuto.toNat_sub_eq le]; omega),
      MathAuto.toNat_sub_eq le]
    omega
  · have nle : ¬ bias.toNat ≤ x.toNat := fun le => h (UInt64.le_iff_toNat_le.mpr le)
    have le : x.toNat ≤ bias.toNat := by omega
    rw [MathAuto.toNat_add_eq (b := bias - x) (by rw [MathAuto.toNat_sub_eq le]; omega),
      MathAuto.toNat_sub_eq le]
    omega

theorem nonneg (bias x : UInt64) : 0 ≤ toSigned bias x ↔ bias.toNat ≤ x.toNat := by unfold toSigned; omega

theorem negative (bias x : UInt64) : toSigned bias x < 0 ↔ x.toNat < bias.toNat := by unfold toSigned; omega

theorem magnitude (bias x : UInt64) : (toSigned bias x).natAbs = (absDiff x bias).toNat := by
  rw [toNat_absDiff]
  unfold toSigned MathSpecs.natAbsDiff
  split <;> omega

theorem delta (bias x entry : UInt64) :
    toSigned bias x - toSigned bias entry = (x.toNat : Int) - entry.toNat := by unfold toSigned; omega

theorem positive_delta (bias x entry : UInt64) :
    (toSigned bias x - toSigned bias entry).toNat = x.toNat - entry.toNat := by
  rw [delta]
  omega

end BiasedU64

/-! ### Successful runs -/

variable {a b d err r : UInt64} {s t : SvmState}

theorem checkedAdd64_nat (run : checkedAdd64 a b s = .ok r t) :
    r.toNat = a.toNat + b.toNat ∧ a.toNat + b.toNat < 2 ^ 64 ∧ t = s := MathAuto.checkedAdd64_lift run

theorem checkedAdd64Err_nat (run : checkedAdd64Err a b err s = .ok r t) :
    r.toNat = a.toNat + b.toNat ∧ a.toNat + b.toNat < 2 ^ 64 ∧ t = s := by
  obtain ⟨fit, _, eq, st⟩ := (checkedAdd64Err_ok_iff ..).mp run
  exact ⟨eq, fit, st⟩

theorem checkedSub64_nat (run : checkedSub64 a b err s = .ok r t) :
    r.toNat = a.toNat - b.toNat ∧ a.toNat - b.toNat < 2 ^ 64 ∧ b.toNat ≤ a.toNat ∧
    r.toNat + b.toNat = a.toNat ∧ t = s := by
  obtain ⟨eq, le, st⟩ := MathAuto.checkedSub64_lift run
  exact ⟨eq, eq ▸ r.toNat_lt, le, by omega, st⟩

theorem checkedMul64_nat (run : checkedMul64 a b s = .ok r t) :
    r.toNat = a.toNat * b.toNat ∧ a.toNat * b.toNat < 2 ^ 64 ∧ t = s := MathAuto.checkedMul64_lift run

theorem checkedDiv64_nat (run : HandlerStepAuto.checkedDiv64 a b err s = .ok r t) :
    r.toNat = a.toNat / b.toNat ∧ a.toNat / b.toNat < 2 ^ 64 ∧ 0 < b.toNat ∧ t = s := by
  obtain ⟨_, _, hg, hp⟩ := (bind_ok_iff ..).mp run
  obtain ⟨nz, rfl⟩ := (require_ok_iff ..).mp hg
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
  have ne : b.toNat ≠ 0 := fun h => bne_iff_ne.mp nz (UInt64.toNat_inj.mp h)
  exact ⟨UInt64.toNat_div .., (UInt64.toNat_div ..) ▸ (a / b).toNat_lt, by omega, rfl⟩

theorem mulDiv64_nat (room : 8 ≤ s.stackSp.toNat) (run : Math.mulDiv64 a b d s = .ok r t) :
    r.toNat = a.toNat * b.toNat / d.toNat ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64 ∧ 0 < d.toNat ∧
    r.toNat * d.toNat ≤ a.toNat * b.toNat ∧ a.toNat * b.toNat < (r.toNat + 1) * d.toNat := by
  obtain ⟨pos, eq, sandwich⟩ := MathAuto.mulDiv64_lift room run
  exact ⟨eq, eq ▸ r.toNat_lt, pos, sandwich⟩

theorem mulDiv64Ceil_nat (room : 8 ≤ s.stackSp.toNat) (run : Math.mulDiv64Ceil a b d s = .ok r t) :
    r.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧
    (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧ 0 < d.toNat ∧
    a.toNat * b.toNat / d.toNat ≤ r.toNat ∧ r.toNat ≤ a.toNat * b.toNat / d.toNat + 1 ∧
    a.toNat * b.toNat ≤ r.toNat * d.toNat ∧ r.toNat * d.toNat < a.toNat * b.toNat + d.toNat := by
  obtain ⟨pos, eq, sandwich⟩ := MathAuto.mulDiv64Ceil_lift room run
  obtain ⟨lower, upper⟩ := MathSpecs.mulDiv_ceil_sub_floor_le_one a.toNat b.toNat d.toNat pos
  exact ⟨eq, eq ▸ r.toNat_lt, pos, eq ▸ lower, eq ▸ upper, sandwich⟩

/-- Natural subtraction truncates, so exactly one summand can contribute to the distance. -/
theorem natAbsDiff_eq (x y : Nat) : MathSpecs.natAbsDiff x y = (x - y) + (y - x) := by
  unfold MathSpecs.natAbsDiff
  split <;> omega

theorem neg_toNat {bias x : UInt64} (lo : 0 ≤ (2 : Int) * bias.toNat - x.toNat)
    (hi : (2 : Int) * bias.toNat - x.toNat < 2 ^ 64) :
    (BiasedU64.neg bias x).toNat = 2 * bias.toNat - x.toNat := by
  have h := BiasedU64.neg_exact lo hi
  unfold BiasedU64.toSigned at h
  omega

theorem biasedDelta_magnitude (x entry : UInt64) :
    (biasedDelta64 x entry).2.toNat = MathSpecs.natAbsDiff x.toNat entry.toNat :=
  (biasedDelta64_spec x entry).1

theorem biasedDelta_sign (x entry : UInt64) : (biasedDelta64 x entry).1 = decide (entry.toNat ≤ x.toNat) :=
  Bool.eq_iff_iff.mpr ((biasedDelta64_spec x entry).2.1.trans decide_eq_true_eq.symm.to_iff)

theorem raw_absDiff (a b : UInt64) :
    (if a ≥ b then a - b else b - a).toNat = MathSpecs.natAbsDiff a.toNat b.toNat := toNat_absDiff a b

theorem toNat_ite (p : Prop) [Decidable p] (a b : UInt64) :
    (if p then a else b).toNat = if p then a.toNat else b.toNat := apply_ite UInt64.toNat p a b

/-! ### Normalization rules

A Lean attribute becomes available when its defining module is imported. Compile the initial simp
index once here, so the same rules are available both to this module's benchmarks and to direct
importers. Downstream additions use Lean's usual global, scoped and local simp attributes.
-/

open Lean Meta Elab Tactic

private structure WordRule where
  name : Name
  proofName : Name
  keys : Array DiscrTree.Key
  post : Bool
  perm : Bool
  isRfl : Bool
  backwardRfl : Bool
  deriving ToExpr

private def WordRule.toTheorem (r : WordRule) : SimpTheorem :=
  { origin := .decl r.name r.post, post := r.post, proof := mkConst r.proofName,
    keys := r.keys, perm := r.perm,
    rfl := r.isRfl, backwardRfl := r.backwardRfl }

local elab "word_rules% " pre:("↓")? "[" ids:ident,* "]" : term => do
  let mut rules : Array WordRule := #[]
  for id in ids.getElems do
    let name ← realizeGlobalConstNoOverloadWithInfo id
    for thm in ← mkSimpTheoremFromConst name (post := pre.isNone) (checkLhs := true) do
      rules := rules.push ⟨name, thm.proof.constName!, thm.keys, thm.post, thm.perm, thm.rfl, thm.backwardRfl⟩
  return toExpr rules

private def baseRules : SimpTheorems :=
  (word_rules% ↓ [raw_absDiff, BiasedU64.positive_delta, BiasedU64.delta, BiasedU64.magnitude,
    BiasedU64.addSigned_exact, BiasedU64.subSigned_exact, Int64.toInt_div_of_ne_left, Int64.toInt_div_of_ne_right,
    signed_add, signed_sub, signed_mul, MathSpecs.floorMulDiv_exact_sandwich, MathSpecs.ceilMulDiv_exact_sandwich,
    MathSpecs.mulDiv_ceil_sub_floor_le_one, mulDivFloor_mono, mulDivCeil_mono, mulDivSat_mono,
    MathSpecs.floorMulDiv_anti_denom, mulDivCeil_anti_denom, mulDivSat_anti_denom, mulDivSat_bounds,
    mulDivSat_exact_iff, mulDivSat_eq_cap_iff] ++ word_rules% [
    MathAuto.lt_iff_toNat, MathAuto.le_iff_toNat, MathAuto.eq_iff_toNat, beq_toNat, bne_toNat,
    decide_lt_toNat, decide_le_toNat, MathAuto.toNat_add_eq, MathAuto.toNat_sub_eq, MathAuto.toNat_mul_eq,
    UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, UInt64.toNat_ofNat', toNat_shiftLeft_exact, toNat_shiftLeft,
    toNat_shiftRight, toNat_min, toNat_max, minU64_toNat, maxU64_toNat, toNat_clamp, clamp_in_range, toNat_ite,
    toNat_absDiff, satAdd64_toNat, satSub64_toNat, kAddClamped64_toNat, kSubClamped64_toNat,
    biasedDelta_sign, biasedDelta_magnitude, BiasedU64.neg_exact,
    BiasedU64.toSigned.eq_def, neg_toNat, natAbsDiff_eq,
    mulDiv64Sat_toNat, MathAuto.mulDiv64CeilSat_toNat, mulDivSat.eq_def, MathSpecs.floorMulDiv.eq_def,
    MathSpecs.ceilMulDiv.eq_def, MathSpecs.ceilDiv.eq_def, MathSpecs.floorMulDiv_zero_left,
    MathSpecs.floorMulDiv_zero_right, MathSpecs.floorMulDiv_zero_denom, mulDivCeil_zero_left,
    mulDivCeil_zero_right, mulDivCeil_zero_denom, mulDivSat_zero_left, mulDivSat_zero_right,
    mulDivSat_zero_denom, mulDivFloor_cancel, mulDivCeil_cancel, mulDivSat_cancel,
    signed_eq, signed_beq, signed_bne, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le,
    Int64.toInt_add, Int64.toInt_sub, Int64.toInt_mul, Int64.toInt_neg, Int64.toInt_div, Int64.toInt_mod,
    Int64.toInt_ofInt, signed_exact, toInt_reinterpret, decide_eq_true_eq, decide_eq_false_iff_not,
    ne_eq, ge_iff_le, gt_iff_lt
  ]).foldl (fun set rule => set.addSimpTheorem rule.toTheorem) ({} : SimpTheorems)

initialize wordSimpExt : SimpExtension ← do
  let ext ← registerSimpleScopedEnvExtension {
    initial := baseRules
    addEntry := SimpTheorems.addSimpEntry
  }
  mkSimpAttr `svm_u64_norm "exact machine word arithmetic" ext
  simpExtensionMapRef.modify (·.insert `svm_u64_norm ext)
  return ext

syntax (name := Parser.Attr.svm_u64_norm) "svm_u64_norm"
  (Parser.Tactic.simpPre <|> Parser.Tactic.simpPost)? unicode(" ←", " <-")? (prio)? : attr

private def runRule? (op : Name) : Option (Name × Bool) :=
  match op with
  | ``checkedAdd64 => some (``checkedAdd64_nat, false)
  | ``checkedAdd64Err => some (``checkedAdd64Err_nat, false)
  | ``checkedSub64 | ``checkedSub64Err => some (``checkedSub64_nat, false)
  | ``checkedMul64 => some (``checkedMul64_nat, false)
  | ``HandlerStepAuto.checkedDiv64 => some (``checkedDiv64_nat, false)
  | ``Math.mulDiv64 | ``mulDivFloor64 | ``bpsFloor64 => some (``mulDiv64_nat, true)
  | ``Math.mulDiv64Ceil | ``mulDivCeil64 | ``bpsCeil64 => some (``mulDiv64Ceil_nat, true)
  | _ => none

private def stackBound? (s : Expr) : TacticM (Option Expr) := do
  let bound := mkNatLE (mkNatLit 8) (mkApp (mkConst ``UInt64.toNat) (mkApp (mkConst ``SvmState.stackSp) s))
  if let some id ← findLocalDeclWithType? bound then return some (mkFVar id)
  let saved ← saveState
  let msgCount := (← Core.getMessageLog).toList.length
  let goal ← mkFreshExprSyntheticOpaqueMVar bound
  let tac ← `(tactic| simp -failIfUnchanged only [MathSpecs.StackRoom, UInt64.le_iff_toNat_le,
    UInt64.reduceToNat] at * <;> first | omega | grind only)
  let res ← withoutRecover (observing? (Tactic.run goal.mvarId! (evalTactic tac)))
  match res with
  | some [] =>
    let pf ← instantiateMVars goal
    if !pf.hasSorry && !pf.hasMVar && (← Core.getMessageLog).toList.length == msgCount then
      return some pf
    saved.restore
    return none
  | _ =>
    saved.restore
    return none

/-- Project right-associated postconditions without eliminating a run that other hypotheses depend on. -/
private partial def projectFacts (proof type : Expr) : Array Expr :=
  if type.isAppOfArity ``And 2 then
    #[mkProj ``And 0 proof] ++ projectFacts (mkProj ``And 1 proof) type.appArg!
  else #[proof]

private def checkedFacts (stackOps : Bool) : TacticM (Array Expr) := do
  let mut facts := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := decl.type.eq? | continue
    unless rhs.isAppOf ``SvmStep.ok do continue
    let .const op _ := lhs.getAppFn | continue
    let some (lemmaName, needsRoom) := runRule? op | continue
    if needsRoom != stackOps then continue
    let mut args := #[]
    if needsRoom then
      let some room ← stackBound? lhs.appArg! | continue
      args := #[room]
    let proof ← withTransparency .default <| mkAppM lemmaName (args.push decl.toExpr)
    facts := facts ++ projectFacts proof (← inferType proof)
  return facts

/-- Collect only closed-in-context projections. A projection under a binder can mention a loose index. -/
private def wordBounds : TacticM (Array Expr) := do
  let mut types := #[← getMainTarget]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do types := types.push decl.type
  let words ← IO.mkRef ({} : Std.HashSet Expr)
  for type in types do
    type.forEach fun e => do
      if !e.hasLooseBVars && (e.isAppOfArity ``UInt64.toNat 1 || e.isAppOfArity ``Int64.toInt 1) then
        words.modify (·.insert e)
  let mut facts := #[]
  for e in ← words.get do
    let x := e.appArg!
    if e.isAppOf ``UInt64.toNat then facts := facts.push (mkApp (mkConst ``UInt64.toNat_lt) x)
    else
      facts := facts.push (mkApp (mkConst ``Int64.le_toInt) x)
      facts := facts.push (mkApp (mkConst ``Int64.toInt_lt) x)
  return facts

private def addFacts (proofs : Array Expr) : TacticM Unit := do
  let mut seen : Std.HashSet Expr := {}
  for decl in ← getLCtx do seen := seen.insert decl.type
  let mut hs := #[]
  for proof in proofs do
    let type ← inferType proof
    unless seen.contains type do
      seen := seen.insert type
      hs := hs.push { userName := ← mkFreshUserName `hu64, type, value := proof : Hypothesis }
  unless hs.isEmpty do replaceMainGoal [(← (← getMainGoal).assertHypotheses hs).2]

private def normalizeWords : TacticM Unit := withMainContext do
  -- Pure operations preserve state, so their equalities may establish room at a later call.
  for stackOps in [false, true] do
    withMainContext do addFacts (← checkedFacts stackOps)
  let stx ← `(tactic| simp -failIfUnchanged (discharger := first | assumption | omega) only [UInt64.reduceToNat,
    Int64.size, Int64.reduceToInt, Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Int.reducePow, Int.reduceBmod,
    Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false])
  let cfg ← mkSimpContext stx (eraseLocal := false)
  let mut rules := baseRules
  if let some ext ← getSimpExtension? `svm_u64_norm then rules ← ext.getTheorems
  let ctx := cfg.ctx.setSimpTheorems (cfg.ctx.simpTheorems.push rules)
  cfg.dischargeWrapper.with fun discharge => discard <| simpLocation ctx cfg.simprocs discharge .wildcard
  unless (← getGoals).isEmpty do
    withMainContext do addFacts (← wordBounds)
    -- Preserve modular semantics when a non-wrapping side condition is unavailable.
    evalTactic (← `(tactic| simp -failIfUnchanged (discharger := first | assumption | omega) only [
      UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, Nat.mod_eq_of_lt, Int.bmod_eq_of_le,
      Nat.min_eq_left, Nat.min_eq_right, Nat.max_eq_left, Nat.max_eq_right, Nat.reducePow, Nat.reduceMod,
      UInt64.reduceToNat, Int64.reduceToInt] at *))

/-- Extract successful runs and normalize machine arithmetic in local hypotheses and the target. -/
elab "svm_u64_norm" : tactic => focus normalizeWords

/-- Normalize and try `omega`. Congruence closure also transports equalities into products and quotients. -/
macro "svm_u64_arith" : tactic => `(tactic| (svm_u64_norm <;> first | assumption | omega | grind only))

/-! ### Build-time benchmarks -/

namespace Bench

local elab "arith_budget " label:str : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic (← `(tactic| svm_u64_arith))
  let used := (← IO.getNumHeartbeats) - start
  unless (← getGoals).isEmpty do throwError "arithmetic benchmark left an unsolved goal"
  if used ≥ 1500 * 1000 then throwError "{label.getString} exceeded its budget ({used} raw heartbeats)"
  logInfo m!"{label.getString} used {used / 1000} heartbeats ({used} raw)"

theorem settlement (bias cash deposit rate scale gross fee net cap : UInt64) (s t u v : SvmState)
    (room : 8 ≤ t.stackSp.toNat) (credit : checkedAdd64 cash deposit s = .ok gross t)
    (price : Math.mulDiv64 deposit rate scale t = .ok fee u)
    (debit : checkedSub64 gross fee Err.insufficientFunds u = .ok net v)
    (affordable : fee ≤ deposit) (inBand : net ≤ cap) :
    BiasedU64.toSigned bias (clamp cash cap net) - BiasedU64.toSigned bias cash =
      (deposit.toNat : Int) - (deposit.toNat * rate.toNat / scale.toNat : Nat) ∧
    (absDiff (clamp cash cap net) cash).toNat + deposit.toNat * rate.toNat / scale.toNat = deposit.toNat := by
  arith_budget "settlement"

theorem funding (bias entry funding lo hi : UInt64) (s t : SvmState) (updated : UInt64)
    (pay : checkedAdd64 entry funding s = .ok updated t) (lower : lo ≤ entry) (upper : entry ≤ hi) :
    (absDiff (clamp lo hi updated) entry).toNat =
      (BiasedU64.toSigned bias (clamp lo hi updated) - BiasedU64.toSigned bias entry).toNat ∧
    (absDiff (clamp lo hi updated) entry).toNat ≤ funding.toNat := by
  arith_budget "funding clamp"

theorem ceilingFee (units price rate scale lots notional fee perLot : UInt64) (s t u v : SvmState)
    (room : MathSpecs.StackRoom s 16) (fill : checkedMul64 units price s = .ok notional t)
    (charge : mulDivCeil64 notional rate scale t = .ok fee u)
    (share : HandlerStepAuto.checkedDiv64 fee lots Err.invalidArgument u = .ok perLot v) :
    perLot.toNat = ((units.toNat * price.toNat * rate.toNat + scale.toNat - 1) / scale.toNat) / lots.toNat ∧
    0 < lots.toNat := by
  arith_budget "ceiling fee per lot"

theorem signedAdjustment (premium adjustment : Int64) (lo : -1000 ≤ premium.toInt) (hi : premium.toInt ≤ 1000)
    (bounded : -100 ≤ adjustment.toInt ∧ adjustment.toInt ≤ 100) :
    (premium + adjustment - premium).toInt = adjustment.toInt := by
  arith_budget "signed adjustment"

/-- Normalizing one conjunct preserves the caller's other goals. -/
example (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat ∧ (a + b).toNat < 2 ^ 64 := by
  constructor
  svm_u64_norm
  guard_target = (a + b).toNat < 2 ^ 64
  exact (a + b).toNat_lt

/-- Missing or wrong-state `StackRoom` must never synthesize `sorryAx` or close an invalid goal. -/
example (a b d r : UInt64) (s t u : SvmState)
    (_wrongRoom : MathSpecs.StackRoom s 16)
    (_run : Math.mulDiv64 a b d t = .ok r u) : True := by
  fail_if_success (have _ : r.toNat = a.toNat * b.toNat / d.toNat := by svm_u64_arith)
  trivial

end Bench

end LeanSVM.Verify.UInt64ArithAuto

open LeanSVM.Verify in
#eval Hygiene.auditNamespace "LeanSVM.Verify.UInt64ArithAuto."

/-
  LeanSVM.Verify.MathSpecs
  Reusable pure rational floor/ceil/abs-diff toolkit AND exact compiled arithmetic,
  rational-sandwich, metadata-preservation, read-non-interference, and stack/account
  memory-frame specifications for ALL `LeanSVM.Math` (`mulDiv64`, `mulDiv64Ceil`, `isqrt64`)
  and `LeanSVM` checked-arithmetic (`checkedAdd64`, `checkedSub64`, `checkedMul64`,
  `addU64At`, `subU64At`) primitives.

  Pure Lean 4 kernel: 0 `sorry`, 0 `bv_decide`, 0 `native_decide`,
  strictly `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Math
import LeanSVM.Verify.Footprint
import LeanSVM.Verify.ProRata

namespace LeanSVM.Verify.MathSpecs

open LeanSVM
open LeanSVM.Verify

/-! ### 1. Pure Rational Floor / Ceil & Absolute-Difference Toolkit (`Nat`) -/

/-- Exact integer floor multiply-divide `⌊(a * b) / d⌋` (`0` when `d = 0`). -/
def floorMulDiv (a b d : Nat) : Nat := (a * b) / d

/-- Exact integer ceiling division `⌈a / d⌉` (`0` when `d = 0`). -/
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d

/-- Exact integer ceiling multiply-divide `⌈(a * b) / d⌉` (`0` when `d = 0`). -/
def ceilMulDiv (a b d : Nat) : Nat := ceilDiv (a * b) d

/-- Exact unsigned absolute difference `|a - b|` on `Nat`. -/
def natAbsDiff (a b : Nat) : Nat := if a ≥ b then a - b else b - a

/-! #### 1.1 Bridges to `LeanSVM.Verify.ProRata` & Floor Laws -/

theorem floorMulDiv_eq_mulDivNat (a b d : Nat) : floorMulDiv a b d = mulDivNat a b d := rfl

theorem ceilMulDiv_eq_mulDivCeilNat (a b d : Nat) (hd : 0 < d) :
    ceilMulDiv a b d = mulDivCeilNat a b d := by
  unfold ceilMulDiv ceilDiv mulDivCeilNat; congr 1; omega

theorem floorMulDiv_comm (a b d : Nat) : floorMulDiv a b d = floorMulDiv b a d := by
  unfold floorMulDiv; rw [Nat.mul_comm]

theorem floorMulDiv_zero_left (b d : Nat) : floorMulDiv 0 b d = 0 := by simp [floorMulDiv]
theorem floorMulDiv_zero_right (a d : Nat) : floorMulDiv a 0 d = 0 := by simp [floorMulDiv]
theorem floorMulDiv_zero_denom (a b : Nat) : floorMulDiv a b 0 = 0 := by simp [floorMulDiv]

/-- Floor product bound: `d > 0 → ⌊a * b / d⌋ * d ≤ a * b`. -/
theorem floorMulDiv_mul_le (a b d : Nat) (_hd : 0 < d) :
    floorMulDiv a b d * d ≤ a * b :=
  Nat.div_mul_le_self (a * b) d

/-- Exact rational sandwich: `⌊a * b / d⌋ * d ≤ a * b < (⌊a * b / d⌋ + 1) * d`. -/
theorem floorMulDiv_exact_sandwich (a b d : Nat) (hd : 0 < d) :
    floorMulDiv a b d * d ≤ a * b ∧ a * b < (floorMulDiv a b d + 1) * d := by
  unfold floorMulDiv
  have hEq := Nat.div_add_mod (a * b) d
  have hMod := Nat.mod_lt (a * b) hd
  have hComm : (a * b) / d * d = d * ((a * b) / d) := Nat.mul_comm _ _
  have hSucc : ((a * b) / d + 1) * d = d * ((a * b) / d) + d := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

theorem floorMulDiv_le_of_mul_le {a b d k : Nat} (hd : 0 < d) (h : a * b ≤ k * d) :
    floorMulDiv a b d ≤ k := mulDivNat_le_of_mul_le hd h

theorem floorMulDiv_mono_left {a1 a2 b d : Nat} (h : a1 ≤ a2) :
    floorMulDiv a1 b d ≤ floorMulDiv a2 b d := mulDivNat_mono_left h

theorem floorMulDiv_mono_right {a b1 b2 d : Nat} (h : b1 ≤ b2) :
    floorMulDiv a b1 d ≤ floorMulDiv a b2 d := mulDivNat_mono_right h

theorem floorMulDiv_anti_denom {a b d1 d2 : Nat} (hd1 : 0 < d1) (h : d1 ≤ d2) :
    floorMulDiv a b d2 ≤ floorMulDiv a b d1 := Nat.div_le_div_left h hd1

/-- Pro-rata cap on left operand: `b ≤ d → ⌊a * b / d⌋ ≤ a`. -/
theorem floorMulDiv_le_left (a b d : Nat) (h : b ≤ d) : floorMulDiv a b d ≤ a := by
  cases d with
  | zero => simp [floorMulDiv]
  | succ d' => exact floorMulDiv_le_of_mul_le (Nat.succ_pos d') (Nat.mul_le_mul_left a h)

/-- Pro-rata cap on right operand: `a ≤ d → ⌊a * b / d⌋ ≤ b`. -/
theorem floorMulDiv_le_right (a b d : Nat) (h : a ≤ d) : floorMulDiv a b d ≤ b := by
  rw [floorMulDiv_comm]; exact floorMulDiv_le_left b a d h

/-- Exact complementary split: `b ≤ d → ⌊a * b / d⌋ + (a - ⌊a * b / d⌋) = a`. -/
theorem floorMulDiv_sub_exact (a b d : Nat) (h : b ≤ d) :
    floorMulDiv a b d + (a - floorMulDiv a b d) = a := by
  have hle := floorMulDiv_le_left a b d h; omega

/-- Floor-then-floor round-trip never exceeds principal: `⌊⌊a * b / d⌋ * d / b⌋ ≤ a`. -/
theorem floorMulDiv_roundtrip_le (a b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    floorMulDiv (floorMulDiv a b d) d b ≤ a := mulDivNat_roundtrip_le a b d hb hd

/-- Two-stage floor multiply-divide rounds strictly down against the exact rational product. -/
theorem floorMulDiv_chained_le (a b c d1 d2 : Nat) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    floorMulDiv (floorMulDiv a b d1) c d2 * (d1 * d2) ≤ a * b * c := by
  have h1 := floorMulDiv_mul_le a b d1 hd1
  have h2 := floorMulDiv_mul_le (floorMulDiv a b d1) c d2 hd2
  calc floorMulDiv (floorMulDiv a b d1) c d2 * (d1 * d2)
      = (floorMulDiv (floorMulDiv a b d1) c d2 * d2) * d1 := by ac_rfl
    _ ≤ (floorMulDiv a b d1 * c) * d1 := Nat.mul_le_mul_right d1 h2
    _ = (floorMulDiv a b d1 * d1) * c := by ac_rfl
    _ ≤ (a * b) * c := Nat.mul_le_mul_right c h1

/-! #### 1.2 Exact Ceiling Division & Ceiling Multiply-Divide Laws -/

theorem ceilDiv_zero (d : Nat) : ceilDiv 0 d = 0 := by
  unfold ceilDiv; cases d with | zero => simp | succ _ => exact Nat.div_eq_of_lt (by omega)

/-- Exact ceiling lower bound: `d > 0 → a ≤ ⌈a / d⌉ * d`. -/
theorem ceilDiv_mul_ge (a d : Nat) (hd : 0 < d) : a ≤ ceilDiv a d * d := by
  unfold ceilDiv
  have hEq := Nat.div_add_mod (a + d - 1) d
  have hMod := Nat.mod_lt (a + d - 1) hd
  have hComm : (a + d - 1) / d * d = d * ((a + d - 1) / d) := Nat.mul_comm _ _
  omega

/-- Exact rational sandwich: `a ≤ ⌈a / d⌉ * d < a + d` for all `d > 0`. -/
theorem ceilDiv_exact_sandwich (a d : Nat) (hd : 0 < d) :
    a ≤ ceilDiv a d * d ∧ ceilDiv a d * d < a + d := by
  unfold ceilDiv
  have hEq := Nat.div_add_mod (a + d - 1) d
  have hMod := Nat.mod_lt (a + d - 1) hd
  have hComm : (a + d - 1) / d * d = d * ((a + d - 1) / d) := Nat.mul_comm _ _
  omega

/-- Floor never exceeds ceiling: `d > 0 → ⌊a / d⌋ ≤ ⌈a / d⌉`. -/
theorem floor_le_ceil (a d : Nat) (hd : 0 < d) : a / d ≤ ceilDiv a d := by
  unfold ceilDiv; exact Nat.div_le_div_right (by omega)

/-- Ceiling exceeds floor by at most 1: `d > 0 → ⌈a / d⌉ ≤ ⌊a / d⌋ + 1`. -/
theorem ceil_le_floor_add_one (a d : Nat) (hd : 0 < d) : ceilDiv a d ≤ a / d + 1 := by
  unfold ceilDiv
  have hEq := Nat.div_add_mod a d
  have hMod := Nat.mod_lt a hd
  have hLe : a + d - 1 < (a / d + 2) * d := by
    rw [Nat.add_mul]; have : a / d * d = d * (a / d) := Nat.mul_comm _ _; omega
  have hLt : (a + d - 1) / d < a / d + 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hLe)
  omega

theorem ceilDiv_mono {a1 a2 d : Nat} (h : a1 ≤ a2) : ceilDiv a1 d ≤ ceilDiv a2 d := by
  unfold ceilDiv; exact Nat.div_le_div_right (by omega)

/-- Anti-dust positivity: any positive numerator yields `⌈a / d⌉ ≥ 1`. -/
theorem ceilDiv_pos_of_pos {a d : Nat} (ha : 0 < a) (hd : 0 < d) : 1 ≤ ceilDiv a d := by
  have hGe := ceilDiv_mul_ge a d hd
  by_cases h0 : ceilDiv a d = 0
  · rw [h0, Nat.zero_mul] at hGe; omega
  · omega

theorem ceilDiv_eq_floor_of_dvd {a d : Nat} (hd : 0 < d) (h : a % d = 0) :
    ceilDiv a d = a / d := by
  unfold ceilDiv
  have hEq := Nat.div_add_mod a d
  have h1 : a + d - 1 = d * (a / d) + (d - 1) := by omega
  have hlt : d - 1 < d := by omega
  rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem ceilDiv_eq_floor_add_one_of_mod_pos {a d : Nat} (hd : 0 < d) (h : a % d ≠ 0) :
    ceilDiv a d = a / d + 1 := by
  unfold ceilDiv
  have hEq := Nat.div_add_mod a d; have hMod := Nat.mod_lt a hd
  have h1 : a + d - 1 = d * (a / d + 1) + (a % d - 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hlt : a % d - 1 < d := by omega
  rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem ceilMulDiv_mul_ge (a b d : Nat) (hd : 0 < d) : a * b ≤ ceilMulDiv a b d * d :=
  ceilDiv_mul_ge (a * b) d hd

theorem ceilMulDiv_exact_sandwich (a b d : Nat) (hd : 0 < d) :
    a * b ≤ ceilMulDiv a b d * d ∧ ceilMulDiv a b d * d < a * b + d :=
  ceilDiv_exact_sandwich (a * b) d hd

theorem ceilMulDiv_mono_left {a1 a2 b d : Nat} (h : a1 ≤ a2) :
    ceilMulDiv a1 b d ≤ ceilMulDiv a2 b d := ceilDiv_mono (Nat.mul_le_mul_right b h)

theorem ceilMulDiv_mono_right {a b1 b2 d : Nat} (h : b1 ≤ b2) :
    ceilMulDiv a b1 d ≤ ceilMulDiv a b2 d := ceilDiv_mono (Nat.mul_le_mul_left a h)

theorem ceilMulDiv_pos_of_pos (a b d : Nat) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    1 ≤ ceilMulDiv a b d := ceilDiv_pos_of_pos (Nat.mul_pos ha hb) hd

theorem floorMulDiv_le_ceilMulDiv (a b d : Nat) (hd : 0 < d) :
    floorMulDiv a b d ≤ ceilMulDiv a b d := floor_le_ceil (a * b) d hd

theorem ceilMulDiv_sub_floorMulDiv_le_one (a b d : Nat) (hd : 0 < d) :
    floorMulDiv a b d ≤ ceilMulDiv a b d ∧ ceilMulDiv a b d ≤ floorMulDiv a b d + 1 :=
  ⟨floor_le_ceil (a * b) d hd, ceil_le_floor_add_one (a * b) d hd⟩

/-- Two-stage ceiling multiply-divide rounds strictly up against the exact rational product. -/
theorem ceilMulDiv_chained_ge (a b c d1 d2 : Nat) (hd1 : 0 < d1) (hd2 : 0 < d2) :
    a * b * c ≤ ceilMulDiv (ceilMulDiv a b d1) c d2 * (d1 * d2) := by
  have h1 := ceilMulDiv_mul_ge a b d1 hd1
  have h2 := ceilMulDiv_mul_ge (ceilMulDiv a b d1) c d2 hd2
  calc a * b * c
      ≤ (ceilMulDiv a b d1 * d1) * c := Nat.mul_le_mul_right c h1
    _ = (ceilMulDiv a b d1 * c) * d1 := by ac_rfl
    _ ≤ (ceilMulDiv (ceilMulDiv a b d1) c d2 * d2) * d1 := Nat.mul_le_mul_right d1 h2
    _ = ceilMulDiv (ceilMulDiv a b d1) c d2 * (d1 * d2) := by ac_rfl

/-! #### 1.3 Unsigned Absolute Difference (`natAbsDiff`) -/

theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by simp [natAbsDiff]

theorem natAbsDiff_symm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; split <;> split <;> omega

theorem natAbsDiff_eq_zero_iff (a b : Nat) : natAbsDiff a b = 0 ↔ a = b := by
  unfold natAbsDiff; split <;> omega

theorem natAbsDiff_triangle (a b c : Nat) :
    natAbsDiff a c ≤ natAbsDiff a b + natAbsDiff b c := by
  unfold natAbsDiff; split <;> split <;> split <;> omega

theorem natAbsDiff_add_le (a b : Nat) :
    a ≤ b + natAbsDiff a b ∧ b ≤ a + natAbsDiff a b := by
  unfold natAbsDiff; split <;> omega

theorem natAbsDiff_le_of_bounds {a b k : Nat} (h1 : a ≤ b + k) (h2 : b ≤ a + k) :
    natAbsDiff a b ≤ k := by
  unfold natAbsDiff; split <;> omega

/-! ### 2. Stack-Budget, Metadata & Non-Interference for `LeanSVM.Math` -/

/-- Available stack room `need ≤ stackSp ≤ STACK_MEM_HI`. -/
def StackRoom (s : SvmState) (need : Nat) : Prop :=
  need ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat

/-- Stack pointer change bounded by at most `spent` bytes downward. -/
def StackStep (s s' : SvmState) (spent : Nat) : Prop :=
  s.stackSp.toNat - spent ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

theorem StackRoom.mono {s : SvmState} {n1 n2 : Nat} (h : StackRoom s n2) (hle : n1 ≤ n2) :
    StackRoom s n1 := ⟨Nat.le_trans hle h.1, h.2⟩

theorem StackStep.refl (s : SvmState) (k : Nat) : StackStep s s k := ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem StackStep.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat}
    (h1 : StackStep s1 s2 k1) (h2 : StackStep s2 s3 k2) : StackStep s1 s3 (k1 + k2) := by
  have := h1.1; have := h1.2; have := h2.1; have := h2.2; exact ⟨by omega, by omega⟩

theorem StackStep.room_after {s1 s2 : SvmState} {need k : Nat}
    (hr : StackRoom s1 (need + k)) (hs : StackStep s1 s2 k) : StackRoom s2 need := by
  have := hr.1; have := hr.2; have := hs.1; have := hs.2; exact ⟨by omega, by omega⟩

theorem StackStep.of_mulDiv {s s' : SvmState} (hSp : StackRoom s 8)
    (h : s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) : StackStep s s' 8 := by
  rcases h with hEq | hSub
  · unfold StackStep; rw [hEq]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    have hS := u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by rw [h8]; exact hSp.1)
    unfold StackStep; rw [hSub, hS, h8]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩

private theorem bool_rec_split {P : Prop} {α : Type}
    (f : Bool.Reflects false P → α) (t : Bool.Reflects true P → α)
    (b : Bool) (hb : b.Reflects P) (Q : α → Prop)
    (hf : ∀ h, Q (f h)) (ht : ∀ h, Q (t h)) :
    Q (Bool.rec (motive := fun x => x.Reflects P → α) f t b hb) := by
  cases b
  · exact hf hb
  · exact ht hb

private theorem writeU64_meta_eq (s : SvmState) (addr v : UInt64) :
    (s.writeU64 addr v).stackSp = s.stackSp ∧
    (s.writeU64 addr v).slot = s.slot ∧
    (s.writeU64 addr v).epochStartTimestamp = s.epochStartTimestamp ∧
    (s.writeU64 addr v).epoch = s.epoch ∧
    (s.writeU64 addr v).leaderScheduleEpoch = s.leaderScheduleEpoch ∧
    (s.writeU64 addr v).unixTimestamp = s.unixTimestamp ∧
    (s.writeU64 addr v).rent = s.rent ∧
    (s.writeU64 addr v).callerProgramId = s.callerProgramId ∧
    (s.writeU64 addr v).cpiHandler = s.cpiHandler :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact Post-State Characterization of `Math.mulDiv64`**:
    On success, `Math.mulDiv64` either leaves `SvmState` unchanged (fast path) or allocates
    8 stack bytes and writes `q` into `s.stackSp - 8` (128-bit slow path), altering nothing else. -/
theorem mulDiv64_state_eq (a b denom q : UInt64) (s s' : SvmState)
    (h : Math.mulDiv64 a b denom s = .ok q s') :
    s' = s ∨ s' = { s with stackSp := s.stackSp - 8 }.writeU64 (s.stackSp - 8) q := by
  unfold Math.mulDiv64 at h
  by_cases hd : (denom != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte] at h; cases h; exact Or.inl rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
      · simp only [hsm, ↓reduceIte] at h; cases h; exact Or.inl rfl
      · simp only [hsm, ↓reduceIte] at h
        have hAlign : ((8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 8 := by decide
        unfold stackAlloc rawStackAlloc rawLoadU64 at h
        dsimp only [SolanaM.bind] at h; rw [hAlign] at h
        split at h
        · rename_i u st heq
          conv at heq => lhs; whnf
          cases h; right; revert heq
          refine bool_rec_split (α := SolanaM Unit)
            (Q := fun m => m { s with stackSp := s.stackSp - 8 } = SvmStep.ok u s' →
              s' = { s with stackSp := s.stackSp - 8 }.writeU64 (s.stackSp - 8) (s'.readU64 (s.stackSp - 8)))
            _ _ _ _ ?_ ?_
          · intro _ heq
            simp only [Bind.bind, SolanaM.bind, SolanaM.require] at heq
            split at heq
            · rename_i u1 st1 hreq
              split at hreq
              · cases hreq; cases heq; rw [SvmState.readU64_writeU64_same]
              · cases hreq
            · cases heq
          · intro _ heq; cases heq; rw [SvmState.readU64_writeU64_same]
        · cases h
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h

theorem mulDiv64_preservesMeta (a b denom : UInt64) :
    PreservesMeta (Math.mulDiv64 a b denom) := by
  intro s q s' h
  rcases mulDiv64_state_eq a b denom q s s' h with rfl | rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (writeU64_meta_eq { s with stackSp := s.stackSp - 8 } (s.stackSp - 8) q).2

theorem mulDiv64Ceil_preservesMeta (a b denom : UInt64) :
    PreservesMeta (Math.mulDiv64Ceil a b denom) := by
  intro s q s' h
  unfold Math.mulDiv64Ceil at h
  by_cases hd : (denom != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      unfold SolanaM.bind at h
      cases hmd : Math.mulDiv64 a b denom s with
      | err c st => rw [hmd] at h; cases h
      | ok q0 s1 =>
        rw [hmd] at h; dsimp only at h
        have hMeta1 := mulDiv64_preservesMeta a b denom s q0 s1 hmd
        split at h
        · split at h
          · cases h; exact hMeta1
          · have hs' := PureM.checkedAdd64 q0 1 s1 q s' h; subst hs'; exact hMeta1
        · split at h
          · cases h; exact hMeta1
          · have hs' := PureM.checkedAdd64 q0 1 s1 q s' h; subst hs'; exact hMeta1
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h

private theorem writeU8_pointwise (s1 s2 : SvmState) (p x : UInt64) (v : UInt8)
    (h : s1.mem x = s2.mem x) : (s1.writeU8 p v).mem x = (s2.writeU8 p v).mem x := by
  unfold SvmState.writeU8; dsimp only; by_cases hxp : x == p <;> simp [hxp, h]

private theorem writeU16_pointwise (s1 s2 : SvmState) (p x : UInt64) (v : UInt16)
    (h : s1.mem x = s2.mem x) : (s1.writeU16 p v).mem x = (s2.writeU16 p v).mem x :=
  writeU8_pointwise _ _ _ _ _ (writeU8_pointwise s1 s2 p x _ h)

private theorem writeU32_pointwise (s1 s2 : SvmState) (p x : UInt64) (v : UInt32)
    (h : s1.mem x = s2.mem x) : (s1.writeU32 p v).mem x = (s2.writeU32 p v).mem x :=
  writeU16_pointwise _ _ _ _ _ (writeU16_pointwise s1 s2 p x _ h)

private theorem writeU64_pointwise (s1 s2 : SvmState) (p x v : UInt64)
    (h : s1.mem x = s2.mem x) : (s1.writeU64 p v).mem x = (s2.writeU64 p v).mem x :=
  writeU32_pointwise _ _ _ _ _ (writeU32_pointwise s1 s2 p x _ h)

private theorem storeLoadU64_readsWithin_empty (p v : UInt64) :
    ReadsWithin (fun _ => False) (rawStoreU64 p v >>= fun _ => rawLoadU64 p) := by
  intro s1 s2 hag
  dsimp only [Bind.bind, SolanaM.bind, rawStoreU64, rawLoadU64]
  rw [SvmState.readU64_writeU64_same, SvmState.readU64_writeU64_same]
  exact ⟨rfl, hag.writeU64 p v, fun x hx => writeU64_pointwise s1 s2 p x v hx⟩

/-- **Non-Interference**: `Math.mulDiv64` never depends on any pre-existing byte in `s.mem`. -/
theorem mulDiv64_readsWithin_empty (a b denom : UInt64) :
    ReadsWithin (fun _ => False) (Math.mulDiv64 a b denom) := by
  unfold Math.mulDiv64
  refine ReadsWithin.bind (ReadsWithin.require _ _ _) fun _ =>
    ReadsWithin.cond _ (fun _ => ReadsWithin.pure _ _) fun _ =>
    ReadsWithin.ite _ (fun _ => ReadsWithin.pure _ _) fun _ =>
    ReadsWithin.bind (ReadsWithin.stackAlloc 8) fun outBuf => ?_
  conv => arg 2; arg 1; whnf
  refine bool_rec_split (α := SolanaM Unit)
    (Q := fun m => ReadsWithin (fun _ => False) (m >>= fun _ => rawLoadU64 outBuf))
    _ _ _ _ ?_ ?_
  · intro _
    rw [LawfulMonad.bind_assoc]
    exact ReadsWithin.bind (ReadsWithin.require _ _ _) fun _ => storeLoadU64_readsWithin_empty outBuf _
  · intro _
    exact storeLoadU64_readsWithin_empty outBuf _

/-- **Non-Interference**: `Math.mulDiv64Ceil` never depends on any pre-existing byte in `s.mem`. -/
theorem mulDiv64Ceil_readsWithin_empty (a b denom : UInt64) :
    ReadsWithin (fun _ => False) (Math.mulDiv64Ceil a b denom) := by
  unfold Math.mulDiv64Ceil
  refine ReadsWithin.bind (ReadsWithin.require _ _ _) fun _ =>
    ReadsWithin.cond _ (fun _ => ReadsWithin.pure _ _) fun _ =>
    ReadsWithin.bind (mulDiv64_readsWithin_empty a b denom) fun q =>
    ReadsWithin.ite _
      (fun _ => ReadsWithin.cond _ (fun _ => ReadsWithin.pure _ _) fun _ => ReadsWithin.checkedAdd64 q 1)
      (fun _ => ReadsWithin.cond _ (fun _ => ReadsWithin.pure _ _) fun _ => ReadsWithin.checkedAdd64 q 1)

/-! ### 3. Compiled `LeanSVM.Math.mulDiv64` & `mulDiv64Ceil` Master Specs -/

/-- **Compiled `Math.mulDiv64` Master Spec**: exact floor value, rational sandwich,
    `StackStep 8`, zero writes outside stack `[0, STACK_MEM_HI)` (hence all `x ≥ ACC_MEM_LO`),
    and `s'.slot = s.slot`. -/
theorem mulDiv64_full_spec (a b denom q : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hOk : Math.mulDiv64 a b denom s = .ok q s') :
    0 < denom.toNat ∧
    q.toNat = floorMulDiv a.toNat b.toNat denom.toNat ∧
    q.toNat * denom.toNat ≤ a.toNat * b.toNat ∧
    a.toNat * b.toNat < (q.toNat + 1) * denom.toNat ∧
    StackStep s s' 8 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    (∀ x : UInt64, ACC_MEM_LO ≤ x → s'.mem x = s.mem x) ∧
    s'.slot = s.slot := by
  have ⟨hdPos, hEq, hSp', _⟩ := Math.mulDiv64_ok_spec a b denom q s s' hSp.1 hOk
  have hFrame := WritesWithin.mulDiv64_stack_frame a b denom q s s' hSp.1 hSp.2 hOk
  have ⟨hLo, hHi⟩ := floorMulDiv_exact_sandwich a.toNat b.toNat denom.toNat hdPos
  have hMeta := mulDiv64_preservesMeta a b denom s q s' hOk
  refine ⟨hdPos, hEq, ?_, ?_, StackStep.of_mulDiv hSp hSp', hFrame, ?_, hMeta.1⟩
  · rwa [hEq]
  · rwa [hEq]
  · intro x hx
    apply hFrame x
    have hxN : ACC_MEM_LO.toNat ≤ x.toNat := UInt64.le_iff_toNat_le.mp hx
    have hBound : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega

/-- Fast-path purity: when `a = 0`, `b = 0`, or `(a ||| b) ≤ 0xFFFFFFFF`, `s' = s`. -/
theorem mulDiv64_fast_preserves_state (a b denom q : UInt64) (s s' : SvmState)
    (hFast : a = 0 ∨ b = 0 ∨ (a ||| b) ≤ 0xFFFFFFFF)
    (hOk : Math.mulDiv64 a b denom s = .ok q s') : s' = s := by
  unfold Math.mulDiv64 at hOk
  by_cases hd : (denom != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at hOk
    rcases hFast with rfl | rfl | hSm
    · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hOk; cases hOk; rfl
    · simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hOk; cases hOk; rfl
    · by_cases hz : (a == 0 || b == 0) = true
      · simp only [hz, ↓reduceIte] at hOk; cases hOk; rfl
      · simp only [hz, Bool.false_eq_true, hSm, ↓reduceIte] at hOk; cases hOk; rfl
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at hOk
    cases hOk

/-- **Compiled `Math.mulDiv64Ceil` Master Spec**: exact ceiling value, rational sandwich,
    strict anti-dust positivity (`1 ≤ q` for positive inputs), `StackStep 8`, zero writes
    outside stack `[0, STACK_MEM_HI)` (hence all `x ≥ ACC_MEM_LO`), and `s'.slot = s.slot`. -/
theorem mulDiv64Ceil_full_spec (a b denom q : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 8) (hOk : Math.mulDiv64Ceil a b denom s = .ok q s') :
    0 < denom.toNat ∧
    q.toNat = ceilMulDiv a.toNat b.toNat denom.toNat ∧
    a.toNat * b.toNat ≤ q.toNat * denom.toNat ∧
    q.toNat * denom.toNat < a.toNat * b.toNat + denom.toNat ∧
    (0 < a.toNat → 0 < b.toNat → 1 ≤ q.toNat) ∧
    StackStep s s' 8 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    (∀ x : UInt64, ACC_MEM_LO ≤ x → s'.mem x = s.mem x) ∧
    s'.slot = s.slot := by
  have ⟨hdPos, hEq, hSp', _⟩ := Math.mulDiv64Ceil_ok_spec a b denom q s s' hSp.1 hOk
  have hFrame := WritesWithin.mulDiv64Ceil_stack_frame a b denom q s s' hSp.1 hSp.2 hOk
  have hCeilDef : q.toNat = ceilMulDiv a.toNat b.toNat denom.toNat := hEq
  have ⟨hGe, hLt⟩ := ceilMulDiv_exact_sandwich a.toNat b.toNat denom.toNat hdPos
  have hMeta := mulDiv64Ceil_preservesMeta a b denom s q s' hOk
  refine ⟨hdPos, hCeilDef, ?_, ?_, ?_, StackStep.of_mulDiv hSp hSp', hFrame, ?_, hMeta.1⟩
  · rwa [hCeilDef]
  · rwa [hCeilDef]
  · intro ha hb; rw [hCeilDef]; exact ceilMulDiv_pos_of_pos a.toNat b.toNat denom.toNat ha hb hdPos
  · intro x hx
    apply hFrame x
    have hxN : ACC_MEM_LO.toNat ≤ x.toNat := UInt64.le_iff_toNat_le.mp hx
    have hBound : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega

/-- Compiled floor-vs-ceil relationship: `qFloor ≤ qCeil ≤ qFloor + 1`. -/
theorem mulDiv64_le_mulDiv64Ceil (a b denom qF qC : UInt64) (s s1 s2 : SvmState)
    (hSp : 8 ≤ s.stackSp.toNat)
    (hF : Math.mulDiv64 a b denom s = .ok qF s1)
    (hC : Math.mulDiv64Ceil a b denom s = .ok qC s2) :
    qF.toNat ≤ qC.toNat ∧ qC.toNat ≤ qF.toNat + 1 := by
  have ⟨hdPos, hEqF, _, _⟩ := Math.mulDiv64_ok_spec a b denom qF s s1 hSp hF
  have ⟨_, hEqC, _, _⟩ := Math.mulDiv64Ceil_ok_spec a b denom qC s s2 hSp hC
  rw [hEqF, hEqC]; exact ceilMulDiv_sub_floorMulDiv_le_one a.toNat b.toNat denom.toNat hdPos

/-- Liveness + full spec for `Math.mulDiv64` under `StackRoom s 8`. -/
theorem mulDiv64_succeeds_full (a b denom : UInt64) (s : SvmState)
    (hd : denom ≠ 0) (hNoOv : floorMulDiv a.toNat b.toNat denom.toNat < 2 ^ 64)
    (hSp : StackRoom s 8) :
    ∃ q s', Math.mulDiv64 a b denom s = .ok q s' ∧
      q.toNat = floorMulDiv a.toNat b.toNat denom.toNat ∧
      q.toNat * denom.toNat ≤ a.toNat * b.toNat ∧
      StackStep s s' 8 ∧
      memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      s'.slot = s.slot := by
  rcases Math.mulDiv64_succeeds a b denom s hd hNoOv hSp.1 with ⟨q, s', hOk, _, _, _⟩
  have ⟨_, hEq, hLe, _, hStep, hFrame, _, hSlot⟩ := mulDiv64_full_spec a b denom q s s' hSp hOk
  exact ⟨q, s', hOk, hEq, hLe, hStep, hFrame, hSlot⟩

/-- Liveness + full spec for `Math.mulDiv64Ceil` under `StackRoom s 8`. -/
theorem mulDiv64Ceil_succeeds_full (a b denom : UInt64) (s : SvmState)
    (hd : denom ≠ 0) (hNoOv : ceilMulDiv a.toNat b.toNat denom.toNat < 2 ^ 64)
    (hSp : StackRoom s 8) :
    ∃ q s', Math.mulDiv64Ceil a b denom s = .ok q s' ∧
      q.toNat = ceilMulDiv a.toNat b.toNat denom.toNat ∧
      a.toNat * b.toNat ≤ q.toNat * denom.toNat ∧
      StackStep s s' 8 ∧
      memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      s'.slot = s.slot := by
  rcases Math.mulDiv64Ceil_succeeds a b denom s hd hNoOv hSp.1 with ⟨q, s', hOk, _, _, _⟩
  have ⟨_, hEq, hGe, _, _, hStep, hFrame, _, hSlot⟩ := mulDiv64Ceil_full_spec a b denom q s s' hSp hOk
  exact ⟨q, s', hOk, hEq, hGe, hStep, hFrame, hSlot⟩

/-! ### 4. Compiled `LeanSVM.Math.isqrt64` Algebraic Specs -/

theorem isqrt64_exact_sandwich (x : UInt64) :
    (Math.isqrt64 x).toNat * (Math.isqrt64 x).toNat ≤ x.toNat ∧
    x.toNat < ((Math.isqrt64 x).toNat + 1) * ((Math.isqrt64 x).toNat + 1) :=
  Math.isqrt64_spec_bounds x

theorem isqrt64_zero : Math.isqrt64 0 = 0 := Math.isqrt64_boundary_witnesses.1
theorem isqrt64_one : Math.isqrt64 1 = 1 := Math.isqrt64_boundary_witnesses.2.1

theorem isqrt64_mono {x y : UInt64} (h : x ≤ y) : Math.isqrt64 x ≤ Math.isqrt64 y := by
  apply UInt64.le_iff_toNat_le.mpr
  have hxy := UInt64.le_iff_toNat_le.mp h
  have hxSq := Math.isqrt64_sq_le x; have hySucc := Math.isqrt64_lt_succ_sq y
  by_cases hle : (Math.isqrt64 x).toNat ≤ (Math.isqrt64 y).toNat
  · exact hle
  · exfalso
    have hge : (Math.isqrt64 y).toNat + 1 ≤ (Math.isqrt64 x).toNat := by omega
    have := Nat.mul_le_mul hge hge; omega

theorem isqrt64_le_self (x : UInt64) : Math.isqrt64 x ≤ x := by
  apply UInt64.le_iff_toNat_le.mpr
  have hSq := Math.isqrt64_sq_le x
  by_cases hx0 : x.toNat = 0
  · have hEq : x = 0 := UInt64.toNat_inj.mp hx0
    subst hEq; rw [isqrt64_zero]; exact Nat.le_refl _
  · by_cases hle : (Math.isqrt64 x).toNat ≤ x.toNat
    · exact hle
    · exfalso
      have hge : x.toNat + 1 ≤ (Math.isqrt64 x).toNat := by omega
      have hmul := Nat.mul_le_mul hge hge; rw [Nat.add_mul, Nat.mul_add] at hmul
      have := Nat.le_mul_self x.toNat; omega

theorem isqrt64_lt_pow32 (x : UInt64) : (Math.isqrt64 x).toNat < 2 ^ 32 := by
  have hSq := Math.isqrt64_sq_le x; have hxLt := x.toNat_lt
  by_cases h : (Math.isqrt64 x).toNat < 2 ^ 32
  · exact h
  · exfalso
    have hGe : 2 ^ 32 ≤ (Math.isqrt64 x).toNat := Nat.le_of_not_lt h
    have := Nat.mul_le_mul hGe hGe; omega

/-- Product of any two `isqrt64` outputs never overflows `UInt64`. -/
theorem isqrt64_mul_no_overflow (x y : UInt64) :
    (Math.isqrt64 x).toNat * (Math.isqrt64 y).toNat < 2 ^ 64 := by
  have hx := isqrt64_lt_pow32 x; have hy := isqrt64_lt_pow32 y
  calc (Math.isqrt64 x).toNat * (Math.isqrt64 y).toNat
      ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    _ < 2 ^ 64 := by decide

theorem isqrt64_pos_of_pos {x : UInt64} (hx : 0 < x.toNat) : 0 < (Math.isqrt64 x).toNat := by
  have hLt := Math.isqrt64_lt_succ_sq x
  by_cases h0 : (Math.isqrt64 x).toNat = 0
  · rw [h0] at hLt; omega
  · omega

/-- Exact square inverse for 32-bit roots: `r < 2^32 → isqrt64 (r * r) = r`. -/
theorem isqrt64_sq_exact (r : UInt64) (hr : r.toNat < 2 ^ 32) : Math.isqrt64 (r * r) = r := by
  have hMulLt : r.toNat * r.toNat < 2 ^ 64 := by
    calc r.toNat * r.toNat ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2 ^ 64 := by decide
  have hProd : (r * r).toNat = r.toNat * r.toNat := by rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hMulLt]
  apply Math.isqrt64_eq_of_bounds
  · rw [hProd]; exact Nat.le_refl _
  · rw [hProd, Nat.add_mul, Nat.mul_add]; omega

/-! ### 5. Compiled Checked Arithmetic (`checkedAdd/Sub/Mul64`, `add/subU64At`) -/

theorem preservesMeta_of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : PreservesMeta m :=
  fun s r s' h => by rw [hp s r s' h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem preservesStackSp_of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : PreservesStackSp m :=
  fun s r s' h => by rw [hp s r s' h]

theorem checkedAdd64_exact_spec (a b r : UInt64) (s s' : SvmState)
    (h : checkedAdd64 a b s = .ok r s') :
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat ∧ s' = s :=
  (checkedAdd64_ok_iff a b r s s').mp h

theorem checkedAdd64_err_iff (a b e : UInt64) (s s' : SvmState) :
    checkedAdd64 a b s = .err e s' ↔
      2 ^ 64 ≤ a.toNat + b.toNat ∧ e = Err.arithmeticOverflow ∧ s' = s := by
  constructor
  · exact fun hErr => triple_err (checkedAdd64_spec a b s) rfl hErr
  · rintro ⟨hOv, rfl, rfl⟩
    cases hm : checkedAdd64 a b s' with
    | ok r st => have ⟨hLt, _, _, _⟩ := (checkedAdd64_ok_iff a b r s' st).mp hm; omega
    | err e' st => have ⟨_, he, hst⟩ := triple_err (checkedAdd64_spec a b s') rfl hm; subst he; subst hst; rfl

theorem checkedSub64_exact_spec (a b err r : UInt64) (s s' : SvmState)
    (h : checkedSub64 a b err s = .ok r s') :
    b.toNat ≤ a.toNat ∧ r = a - b ∧ r.toNat = a.toNat - b.toNat ∧ s' = s :=
  (checkedSub64_ok_iff a b err r s s').mp h

theorem checkedSub64_err_iff (a b err e : UInt64) (s s' : SvmState) :
    checkedSub64 a b err s = .err e s' ↔ a.toNat < b.toNat ∧ e = err ∧ s' = s := by
  constructor
  · exact fun hErr => triple_err (checkedSub64_spec a b err s) rfl hErr
  · rintro ⟨hLt, rfl, rfl⟩
    cases hm : checkedSub64 a b e s' with
    | ok r st => have ⟨hGe, _, _, _⟩ := (checkedSub64_ok_iff a b e r s' st).mp hm; omega
    | err e' st => have ⟨_, he, hst⟩ := triple_err (checkedSub64_spec a b e s') rfl hm; subst he; subst hst; rfl

theorem checkedMul64_exact_spec (a b r : UInt64) (s s' : SvmState)
    (h : checkedMul64 a b s = .ok r s') :
    a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b ∧ r.toNat = a.toNat * b.toNat ∧ s' = s :=
  (checkedMul64_ok_iff a b r s s').mp h

theorem checkedMul64_err_iff (a b e : UInt64) (s s' : SvmState) :
    checkedMul64 a b s = .err e s' ↔
      2 ^ 64 ≤ a.toNat * b.toNat ∧ e = Err.arithmeticOverflow ∧ s' = s := by
  constructor
  · exact fun hErr => triple_err (checkedMul64_spec a b s) rfl hErr
  · rintro ⟨hOv, rfl, rfl⟩
    cases hm : checkedMul64 a b s' with
    | ok r st => have ⟨hLt, _, _, _⟩ := (checkedMul64_ok_iff a b r s' st).mp hm; omega
    | err e' st => have ⟨_, he, hst⟩ := triple_err (checkedMul64_spec a b s') rfl hm; subst he; subst hst; rfl

theorem addU64At_preservesMeta (ptr off delta : UInt64) : PreservesMeta (addU64At ptr off delta) := by
  intro s r s' h; rcases (addU64At_ok_iff ptr off delta r s s').mp h with ⟨_, _, _, rfl⟩
  exact (writeU64_meta_eq s (ptr + off) r).2

theorem subU64At_preservesMeta (ptr off delta : UInt64) (err : UInt64 := Err.arithmeticOverflow) :
    PreservesMeta (subU64At ptr off delta err) := by
  intro s r s' h; rcases (subU64At_ok_iff ptr off delta err r s s').mp h with ⟨_, _, _, rfl⟩
  exact (writeU64_meta_eq s (ptr + off) r).2

theorem addU64At_exact_spec (ptr off delta r : UInt64) (s s' : SvmState)
    (hNoWrap : (ptr + off).toNat + 8 ≤ 2 ^ 64) (h : addU64At ptr off delta s = .ok r s') :
    (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64 ∧
    r.toNat = (s.readU64 (ptr + off)).toNat + delta.toNat ∧
    s'.readU64 (ptr + off) = r ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 8) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  rcases (addU64At_ok_iff ptr off delta r s s').mp h with ⟨hNoOv, _, hNat, rfl⟩
  exact ⟨hNoOv, hNat, SvmState.readU64_writeU64_same s (ptr + off) r,
    fun x hx => mem_writeU64_outside_span s (ptr + off) x r hNoWrap hx, rfl, rfl⟩

theorem subU64At_exact_spec (ptr off delta err r : UInt64) (s s' : SvmState)
    (hNoWrap : (ptr + off).toNat + 8 ≤ 2 ^ 64) (h : subU64At ptr off delta err s = .ok r s') :
    delta.toNat ≤ (s.readU64 (ptr + off)).toNat ∧
    r.toNat = (s.readU64 (ptr + off)).toNat - delta.toNat ∧
    s'.readU64 (ptr + off) = r ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 8) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  rcases (subU64At_ok_iff ptr off delta err r s s').mp h with ⟨hLe, _, hNat, rfl⟩
  exact ⟨hLe, hNat, SvmState.readU64_writeU64_same s (ptr + off) r,
    fun x hx => mem_writeU64_outside_span s (ptr + off) x r hNoWrap hx, rfl, rfl⟩

/-! ### 6. Chained Compiled Rounding & Anti-Extraction Combinators -/

/-- Two sequential `Math.mulDiv64Ceil` calls round strictly UP (`a * b * c ≤ r * (d1 * d2)`),
    guarantee `1 ≤ r` for positive inputs, bound stack by `≤ 16`, and preserve account memory & `slot`. -/
theorem chained_mulDiv64Ceil_rounds_up
    (a b d1 c d2 r : UInt64) (s s' : SvmState) (hSp : StackRoom s 16)
    (hOk : (do let t ← Math.mulDiv64Ceil a b d1; Math.mulDiv64Ceil t c d2) s = .ok r s') :
    0 < d1.toNat ∧ 0 < d2.toNat ∧
    r.toNat = ceilMulDiv (ceilMulDiv a.toNat b.toNat d1.toNat) c.toNat d2.toNat ∧
    a.toNat * b.toNat * c.toNat ≤ r.toNat * (d1.toNat * d2.toNat) ∧
    (0 < a.toNat → 0 < b.toNat → 0 < c.toNat → 1 ≤ r.toNat) ∧
    StackStep s s' 16 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    s'.slot = s.slot := by
  rcases (bind_ok_iff _ _ r s s').mp hOk with ⟨t, s1, h1, h2⟩
  have ⟨hd1, htEq, _, _, htPos, hStep1, hFr1, _, hSlot1⟩ :=
    mulDiv64Ceil_full_spec a b d1 t s s1 (hSp.mono (by decide)) h1
  have ⟨hd2, hrEq, _, _, hrPos, hStep2, hFr2, _, hSlot2⟩ :=
    mulDiv64Ceil_full_spec t c d2 r s1 s' (hStep1.room_after hSp) h2
  have hREq : r.toNat = ceilMulDiv (ceilMulDiv a.toNat b.toNat d1.toNat) c.toNat d2.toNat := by
    rw [hrEq, htEq]
  refine ⟨hd1, hd2, hREq, ?_, ?_, hStep1.trans hStep2, memEqOutside_trans hFr2 hFr1, hSlot2.trans hSlot1⟩
  · rw [hREq]; exact ceilMulDiv_chained_ge a.toNat b.toNat c.toNat d1.toNat d2.toNat hd1 hd2
  · intro ha hb hc; exact hrPos (Nat.lt_of_lt_of_le (by decide) (htPos ha hb)) hc

/-- Two sequential `Math.mulDiv64` calls round strictly DOWN (`r * (d1 * d2) ≤ a * b * c`),
    bound stack by `≤ 16`, and preserve account memory & `slot`. -/
theorem chained_mulDiv64_rounds_down
    (a b d1 c d2 r : UInt64) (s s' : SvmState) (hSp : StackRoom s 16)
    (hOk : (do let t ← Math.mulDiv64 a b d1; Math.mulDiv64 t c d2) s = .ok r s') :
    0 < d1.toNat ∧ 0 < d2.toNat ∧
    r.toNat = floorMulDiv (floorMulDiv a.toNat b.toNat d1.toNat) c.toNat d2.toNat ∧
    r.toNat * (d1.toNat * d2.toNat) ≤ a.toNat * b.toNat * c.toNat ∧
    StackStep s s' 16 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    s'.slot = s.slot := by
  rcases (bind_ok_iff _ _ r s s').mp hOk with ⟨t, s1, h1, h2⟩
  have ⟨hd1, htEq, _, _, hStep1, hFr1, _, hSlot1⟩ :=
    mulDiv64_full_spec a b d1 t s s1 (hSp.mono (by decide)) h1
  have ⟨hd2, hrEq, _, _, hStep2, hFr2, _, hSlot2⟩ :=
    mulDiv64_full_spec t c d2 r s1 s' (hStep1.room_after hSp) h2
  have hREq : r.toNat = floorMulDiv (floorMulDiv a.toNat b.toNat d1.toNat) c.toNat d2.toNat := by
    rw [hrEq, htEq]
  refine ⟨hd1, hd2, hREq, ?_, hStep1.trans hStep2, memEqOutside_trans hFr2 hFr1, hSlot2.trans hSlot1⟩
  rw [hREq]; exact floorMulDiv_chained_le a.toNat b.toNat c.toNat d1.toNat d2.toNat hd1 hd2

/-- Compiled floor-then-floor round-trip never extracts value (`back ≤ a`). -/
theorem compiled_mulDiv64_roundtrip_le
    (a b d back : UInt64) (s s' : SvmState) (hSp : StackRoom s 16)
    (hOk : (do let q ← Math.mulDiv64 a b d; Math.mulDiv64 q d b) s = .ok back s') :
    back.toNat ≤ a.toNat ∧ StackStep s s' 16 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    s'.slot = s.slot := by
  have ⟨hd, hb, hEq, _, hStep, hFr, hSlot⟩ :=
    chained_mulDiv64_rounds_down a b d d b back s s' hSp hOk
  exact ⟨by rw [hEq]; exact floorMulDiv_roundtrip_le a.toNat b.toNat d.toNat hb hd, hStep, hFr, hSlot⟩

/-! ### 7. Fixed-Point Saturation, Overflow Caps & Rounding-Direction Lemmas -/

/-- Overflow-saturated ceiling multiply-divide `min (UInt64.size - 1) ⌈(a * b) / d⌉`. -/
def mulDivCeilSatNat (a b d : Nat) : Nat :=
  min (UInt64.size - 1) (ceilMulDiv a b d)

theorem mulDivCeilSatNat_eq_min_mulDivCeilNat (a b d : Nat) :
    mulDivCeilSatNat a b d = min (UInt64.size - 1) (mulDivCeilNat a b d) := by
  unfold mulDivCeilSatNat ceilMulDiv ceilDiv mulDivCeilNat
  cases d with
  | zero => simp
  | succ d' => rw [Nat.add_sub_assoc (Nat.succ_pos d')]

theorem mulDivCeilSatNat_le_ceil (a b d : Nat) :
    mulDivCeilSatNat a b d ≤ ceilMulDiv a b d :=
  Nat.min_le_right _ _

theorem mulDivCeilSatNat_le_u64Max (a b d : Nat) :
    mulDivCeilSatNat a b d ≤ UInt64.size - 1 :=
  Nat.min_le_left _ _

/-- When `(a * b + d - 1) / d ≤ UInt64.size - 1`, `mulDivCeilSatNat` does not saturate
    and equals `(a * b + d - 1) / d`. -/
theorem mulDivCeilSatNat_exact_of_le {a b d : Nat}
    (hLe : (a * b + d - 1) / d ≤ UInt64.size - 1) :
    mulDivCeilSatNat a b d = (a * b + d - 1) / d := by
  unfold mulDivCeilSatNat ceilMulDiv ceilDiv
  exact Nat.min_eq_right hLe

/-- If `a ≤ A`, `b ≤ B`, `0 < d`, and `A * B + (d - 1) ≤ (UInt64.size - 1) * d`,
    then `⌈(a * b) / d⌉` cannot overflow `UInt64` and `mulDivCeilSatNat` is exact. -/
theorem mulDivCeilSatNat_noSat_of_caps {a b A B d : Nat}
    (ha : a ≤ A) (hb : b ≤ B) (hd : 0 < d)
    (hCap : A * B + (d - 1) ≤ (UInt64.size - 1) * d) :
    (a * b + d - 1) / d ≤ UInt64.size - 1 ∧
    mulDivCeilSatNat a b d = (a * b + d - 1) / d := by
  have hMul : a * b ≤ A * B := Nat.mul_le_mul ha hb
  have hNum : a * b + d - 1 ≤ d * (UInt64.size - 1) := by
    rw [Nat.mul_comm d (UInt64.size - 1)]
    omega
  have hLe : (a * b + d - 1) / d ≤ UInt64.size - 1 :=
    Nat.div_le_of_le_mul hNum
  exact ⟨hLe, mulDivCeilSatNat_exact_of_le hLe⟩

/-- When `a * b ≤ (UInt64.size - 1) * d` and `0 < d`, `mulDivCeilSatNat` never saturates
    and preserves the ceiling lower bound `a * b ≤ mulDivCeilSatNat a b d * d`. -/
theorem mulDivCeilSatNat_mul_ge_of_le {a b d : Nat} (hd : 0 < d)
    (hLe : a * b ≤ (UInt64.size - 1) * d) :
    mulDivCeilSatNat a b d = (a * b + d - 1) / d ∧
    a * b ≤ mulDivCeilSatNat a b d * d := by
  have hU64 : 0 < UInt64.size := by decide
  have hLt : a * b + d - 1 < UInt64.size * d := by
    have hEq : UInt64.size * d = (UInt64.size - 1) * d + d := by
      calc UInt64.size * d = ((UInt64.size - 1) + 1) * d := rfl
        _ = (UInt64.size - 1) * d + d := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hDivLt : (a * b + d - 1) / d < UInt64.size :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm d UInt64.size]; exact hLt)
  have hExact := mulDivCeilSatNat_exact_of_le (Nat.le_pred_of_lt hDivLt)
  exact ⟨hExact, by rw [hExact]; exact ceilMulDiv_mul_ge a b d hd⟩

/-- Floor rounds strictly down against the exact rational product (deficit `< d`). -/
theorem mulDiv_floor_le_exact (a b d : Nat) (hd : 0 < d) :
    floorMulDiv a b d * d ≤ a * b ∧ a * b < (floorMulDiv a b d + 1) * d :=
  floorMulDiv_exact_sandwich a b d hd

/-- Ceil rounds strictly up against the exact rational product (excess `< d`). -/
theorem exact_le_mulDiv_ceil (a b d : Nat) (hd : 0 < d) :
    a * b ≤ ceilMulDiv a b d * d ∧ ceilMulDiv a b d * d < a * b + d :=
  ceilMulDiv_exact_sandwich a b d hd

/-- Ceil exceeds floor by at most 1 atom (`floor ≤ ceil ≤ floor + 1`). -/
theorem mulDiv_ceil_sub_floor_le_one (a b d : Nat) (hd : 0 < d) :
    floorMulDiv a b d ≤ ceilMulDiv a b d ∧ ceilMulDiv a b d ≤ floorMulDiv a b d + 1 :=
  ceilMulDiv_sub_floorMulDiv_le_one a b d hd

/-- Generic anti-dust bound for any positive basis denominator and positive fee rate:
    `ceil(notional * feeBps / basis) ≥ 1`, round-trip fees `≥ 2`, and once `basis ≤ notional`,
    `feeBps + spreadBps ≤ ceil(notional * feeBps / basis) + floor(notional * spreadBps / basis)`. -/
theorem fee_plus_spread_ge_dust (notional feeBps spreadBps basis : Nat)
    (hBasis : 0 < basis) (hNotPos : 0 < notional) (hFeePos : 0 < feeBps) :
    let openFee := ceilMulDiv notional feeBps basis
    let closeFee := ceilMulDiv notional feeBps basis
    let spreadEdge := floorMulDiv notional spreadBps basis
    1 ≤ openFee ∧
    2 ≤ openFee + closeFee ∧
    (basis ≤ notional → feeBps + spreadBps ≤ openFee + spreadEdge) := by
  intro openFee closeFee spreadEdge
  have hF1 : 1 ≤ openFee := ceilMulDiv_pos_of_pos notional feeBps basis hNotPos hFeePos hBasis
  refine ⟨hF1, by omega, fun hNotGe => ?_⟩
  have hFeeFloor : feeBps ≤ floorMulDiv notional feeBps basis := by
    have hMul : feeBps * basis ≤ notional * feeBps := by
      rw [Nat.mul_comm feeBps basis]
      exact Nat.mul_le_mul_right feeBps hNotGe
    exact (Nat.le_div_iff_mul_le hBasis).mpr hMul
  have hFeeLe : feeBps ≤ openFee :=
    Nat.le_trans hFeeFloor (floorMulDiv_le_ceilMulDiv notional feeBps basis hBasis)
  have hSpreadLe : spreadBps ≤ spreadEdge := by
    have hMul : spreadBps * basis ≤ notional * spreadBps := by
      rw [Nat.mul_comm spreadBps basis]
      exact Nat.mul_le_mul_right spreadBps hNotGe
    exact (Nat.le_div_iff_mul_le hBasis).mpr hMul
  omega

end LeanSVM.Verify.MathSpecs

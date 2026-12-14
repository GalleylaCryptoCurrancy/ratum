/-
  LeanSVM.Verify.ChainLegSum
  Reusable 1D/2D finite-key & fixed-arity leg summation, active-leg counting,
  multi-domain & two-program trace composition, compounded oracle price bounds,
  and single-leg wind-down invariants (for multi-leg portfolio, cross-market
  isolation, and callee-linked verification).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  zero `sorry`, zero `axiom`, zero `bv_decide`, zero `native_decide`, zero warnings.
-/

namespace LeanSVM.Verify.ChainLegSum

/-! ### 1. Fixed-Arity Sums & Active-Slot Counts (`sumN`, `countN`) -/

/-- Fixed-arity sum `∑_{i=0}^{n-1} f i` (e.g., 8-slot portfolio legs). -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- Fixed-arity count `#{i < n | p i = true}`. -/
def countN (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countN p n + (if p n then 1 else 0)

theorem sumN_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem sumN_le_of_pointwise (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) :
    sumN f n ≤ sumN g n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    simp only [sumN]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

theorem sumN_eq_zero_iff (f : Nat → Nat) (n : Nat) :
    sumN f n = 0 ↔ ∀ i, i < n → f i = 0 := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ m ih =>
    simp only [sumN]
    constructor
    · intro h i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hi) with rfl | hi'
      · omega
      · exact ih.mp (by omega) i hi'
    · intro h
      have h1 := ih.mpr (fun i hi => h i (by omega))
      have h2 := h m (by omega)
      omega

theorem sumN_le_at (f : Nat → Nat) (n i : Nat) (hi : i < n) :
    f i ≤ sumN f n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h : i = m
    · subst h; exact Nat.le_add_left _ _
    · exact Nat.le_add_right_of_le (ih (by omega))

theorem sumN_pos_exists (f : Nat → Nat) (n : Nat) (h : 0 < sumN f n) :
    ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero => simp [sumN] at h
  | succ m ih =>
    by_cases hm : 0 < sumN f m
    · obtain ⟨i, hi, hf⟩ := ih hm
      exact ⟨i, Nat.lt_succ_of_lt hi, hf⟩
    · have h0 : sumN f m = 0 := by omega
      have hstep : sumN f (m + 1) = sumN f m + f m := rfl
      exact ⟨m, Nat.lt_succ_self m, by omega⟩

theorem sumN_update_at (f : Nat → Nat) (n idx v : Nat) (hi : idx < n) :
    sumN (fun i => if i = idx then v else f i) n + f idx = sumN f n + v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumN]
    by_cases h : m = idx
    · subst h
      have hc : sumN (fun i => if i = m then v else f i) m = sumN f m :=
        sumN_congr _ _ m (fun i hi' => by simp [Nat.ne_of_lt hi'])
      simp only [hc, ite_true]
      omega
    · have hsub := ih (by omega)
      simp only [h, ite_false]
      omega

theorem sumN_zero_at (f : Nat → Nat) (n idx : Nat) (hi : idx < n) :
    sumN (fun i => if i = idx then 0 else f i) n = sumN f n - f idx := by
  have h := sumN_update_at f n idx 0 hi
  omega

theorem countN_congr (p q : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → p i = q i) :
    countN p n = countN q n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [countN]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem countN_eq_zero_iff (p : Nat → Bool) (n : Nat) :
    countN p n = 0 ↔ ∀ i, i < n → p i = false := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ m ih =>
    simp only [countN]
    constructor
    · intro h i hi
      have hpm : p m = false := by
        cases hval : p m
        · rfl
        · simp [hval] at h
      have h0 : countN p m = 0 := by simp [hpm] at h; exact h
      by_cases him : i = m
      · subst him; exact hpm
      · exact ih.mp h0 i (by omega)
    · intro h
      have h0 := ih.mpr (fun i hi => h i (by omega))
      have hm := h m (by omega)
      simp [h0, hm]

theorem countN_pos_exists (p : Nat → Bool) (n : Nat) (h : 0 < countN p n) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [countN] at h
  | succ m ih =>
    by_cases hp : p m = true
    · exact ⟨m, Nat.lt_succ_self m, hp⟩
    · have hcount : countN p (m + 1) = countN p m := by simp [countN, hp]
      rw [hcount] at h
      obtain ⟨i, hi, hpi⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

theorem countN_clear_at (p : Nat → Bool) (n idx : Nat)
    (hi : idx < n) (ht : p idx = true) :
    countN (fun i => if i = idx then false else p i) n + 1 = countN p n := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countN]
    by_cases h : m = idx
    · subst h
      have hc : countN (fun i => if i = m then false else p i) m = countN p m :=
        countN_congr _ _ m (fun i hi' => by simp [Nat.ne_of_lt hi'])
      simp only [hc, ite_true, Bool.false_eq_true, ite_false, ht]
    · have hsub := ih (by omega)
      simp only [h, ite_false]
      omega

theorem countN_set_at (p : Nat → Bool) (n idx : Nat)
    (hi : idx < n) (hf : p idx = false) :
    countN (fun i => if i = idx then true else p i) n = countN p n + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [countN]
    by_cases h : m = idx
    · subst h
      have hc : countN (fun i => if i = m then true else p i) m = countN p m :=
        countN_congr _ _ m (fun i hi' => by simp [Nat.ne_of_lt hi'])
      simp only [hc, ite_true, hf, Bool.false_eq_true, ite_false]
    · have hsub := ih (by omega)
      simp only [h, ite_false]
      omega

/-! ### 2. Finite-Key Sums & Counts (`sumListMap`, `sumKeys`, `countKeys`) -/

/-- Sum of `f k` over a finite key list `ks` (used for chain-wide sums). -/
def sumListMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | k :: ks => f k + sumListMap f ks

/-- Alias of `sumListMap` for finite key lists. -/
abbrev sumKeys {α : Type} (f : α → Nat) (ks : List α) : Nat :=
  sumListMap f ks

/-- Count of keys in `ks` satisfying Boolean predicate `p`. -/
def countKeys {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | k :: ks => (if p k then 1 else 0) + countKeys p ks

theorem sumListMap_congr {α : Type} (f g : α → Nat) (ks : List α)
    (h : ∀ k, k ∈ ks → f k = g k) :
    sumListMap f ks = sumListMap g ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [sumListMap]
    rw [h k List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem k hj))]

theorem sumListMap_le_of_pointwise {α : Type} (f g : α → Nat) (ks : List α)
    (h : ∀ k, k ∈ ks → f k ≤ g k) :
    sumListMap f ks ≤ sumListMap g ks := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    simp only [sumListMap]
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h2 := h a List.mem_cons_self
    omega

theorem sumListMap_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumListMap f (xs ++ ys) = sumListMap f xs + sumListMap f ys := by
  induction xs with
  | nil => simp [sumListMap]
  | cons x xs ih =>
    simp only [List.cons_append, sumListMap, ih]
    omega

theorem sumListMap_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumListMap (fun x => f x + g x) xs = sumListMap f xs + sumListMap g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListMap, ih]
    omega

theorem sumListMap_eq_zero_iff {α : Type} (f : α → Nat) (ks : List α) :
    sumListMap f ks = 0 ↔ ∀ k, k ∈ ks → f k = 0 := by
  induction ks with
  | nil => simp [sumListMap]
  | cons k ks ih =>
    simp only [sumListMap]
    constructor
    · intro h j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact ih.mp (by omega) j hj
    · intro h
      have h1 := h k List.mem_cons_self
      have h2 := ih.mpr (fun j hj => h j (List.mem_cons_of_mem k hj))
      omega

theorem sumListMap_mem_le {α : Type} (f : α → Nat) (ks : List α) {k : α}
    (hk : k ∈ ks) :
    f k ≤ sumListMap f ks := by
  induction ks with
  | nil => cases hk
  | cons k' ks' ih =>
    rcases List.mem_cons.mp hk with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem sumListMap_pos_exists {α : Type} (f : α → Nat) (ks : List α)
    (hpos : 0 < sumListMap f ks) :
    ∃ k, k ∈ ks ∧ 0 < f k := by
  induction ks with
  | nil => simp [sumListMap] at hpos
  | cons k ks ih =>
    simp only [sumListMap] at hpos
    by_cases hk : 0 < f k
    · exact ⟨k, List.mem_cons_self, hk⟩
    · obtain ⟨a, ha, ha'⟩ := ih (by omega)
      exact ⟨a, List.mem_cons_of_mem k ha, ha'⟩

theorem sumListMap_update_not_mem {α : Type} [DecidableEq α] (f : α → Nat) (ks : List α)
    (k0 : α) (v : Nat) (hnmem : k0 ∉ ks) :
    sumListMap (fun k => if k = k0 then v else f k) ks = sumListMap f ks := by
  apply sumListMap_congr
  intro k hk
  have hne : k ≠ k0 := fun h => hnmem (h ▸ hk)
  simp [hne]

theorem sumListMap_update_nodup {α : Type} [DecidableEq α] (f : α → Nat) (ks : List α)
    (k0 : α) (v : Nat) (hnd : ks.Nodup) (hmem : k0 ∈ ks) :
    sumListMap (fun k => if k = k0 then v else f k) ks + f k0 = sumListMap f ks + v := by
  induction ks with
  | nil => cases hmem
  | cons a as ih =>
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hka : a = k0
    · subst hka
      have hsum := sumListMap_update_not_mem f as a v hnot
      simp only [sumListMap, ite_true, hsum]
      omega
    · have hmem' : k0 ∈ as := (List.mem_cons.mp hmem).resolve_left (fun h => hka h.symm)
      have hsum := ih hnd' hmem'
      simp only [sumListMap, hka, ite_false]
      omega

theorem sumListMap_zero_one_nodup {α : Type} [DecidableEq α] (f : α → Nat) (ks : List α)
    (k0 : α) (hnd : ks.Nodup) (hmem : k0 ∈ ks) :
    sumListMap (fun k => if k = k0 then 0 else f k) ks = sumListMap f ks - f k0 := by
  have h := sumListMap_update_nodup f ks k0 0 hnd hmem
  omega

theorem sumKeys_congr {α : Type} (f g : α → Nat) (ks : List α)
    (h : ∀ k, k ∈ ks → f k = g k) :
    sumKeys f ks = sumKeys g ks :=
  sumListMap_congr f g ks h

theorem sumKeys_eq_zero_iff {α : Type} (f : α → Nat) (ks : List α) :
    sumKeys f ks = 0 ↔ ∀ k, k ∈ ks → f k = 0 :=
  sumListMap_eq_zero_iff f ks

theorem sumKeys_mem_le {α : Type} (f : α → Nat) (ks : List α) {k : α}
    (hk : k ∈ ks) :
    f k ≤ sumKeys f ks :=
  sumListMap_mem_le f ks hk

theorem sumKeys_pos_exists_mem_pos {α : Type} (f : α → Nat) (ks : List α)
    (hpos : 0 < sumKeys f ks) :
    ∃ k, k ∈ ks ∧ 0 < f k :=
  sumListMap_pos_exists f ks hpos

theorem sumKeys_update_not_mem {α : Type} [DecidableEq α] (f : α → Nat) (ks : List α)
    (k0 : α) (v : Nat) (hnmem : k0 ∉ ks) :
    sumKeys (fun k => if k = k0 then v else f k) ks = sumKeys f ks :=
  sumListMap_update_not_mem f ks k0 v hnmem

theorem sumKeys_update_nodup {α : Type} [DecidableEq α] (f : α → Nat) (ks : List α)
    (k0 : α) (v : Nat) (hnd : ks.Nodup) (hmem : k0 ∈ ks) :
    sumKeys (fun k => if k = k0 then v else f k) ks + f k0 = sumKeys f ks + v :=
  sumListMap_update_nodup f ks k0 v hnd hmem

theorem sumKeys_zero_one_nodup {α : Type} [DecidableEq α] (f : α → Nat) (ks : List α)
    (k0 : α) (hnd : ks.Nodup) (hmem : k0 ∈ ks) :
    sumKeys (fun k => if k = k0 then 0 else f k) ks = sumKeys f ks - f k0 :=
  sumListMap_zero_one_nodup f ks k0 hnd hmem

theorem countKeys_congr {α : Type} (p q : α → Bool) (ks : List α)
    (h : ∀ k, k ∈ ks → p k = q k) :
    countKeys p ks = countKeys q ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [countKeys]
    rw [h k List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem k hj))]

theorem countKeys_eq_zero_iff {α : Type} (p : α → Bool) (ks : List α) :
    countKeys p ks = 0 ↔ ∀ k, k ∈ ks → p k = false := by
  induction ks with
  | nil => simp [countKeys]
  | cons k ks ih =>
    simp only [countKeys]
    constructor
    · intro h k' hk'
      have hkfalse : p k = false := by
        cases hval : p k
        · rfl
        · simp [hval] at h
      have h2 : countKeys p ks = 0 := by simp [hkfalse] at h; exact h
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact hkfalse
      · exact ih.mp h2 k' hk'
    · intro h
      have hkfalse := h k List.mem_cons_self
      have hks := ih.mpr (fun a ha => h a (List.mem_cons_of_mem k ha))
      simp [hkfalse, hks]

theorem countKeys_pos_exists_true {α : Type} (p : α → Bool) (ks : List α)
    (hpos : 0 < countKeys p ks) :
    ∃ k, k ∈ ks ∧ p k = true := by
  induction ks with
  | nil => simp [countKeys] at hpos
  | cons k ks ih =>
    by_cases hk : p k = true
    · exact ⟨k, List.mem_cons_self, hk⟩
    · have hstep : countKeys p (k :: ks) = countKeys p ks := by simp [countKeys, hk]
      rw [hstep] at hpos
      obtain ⟨x, hx1, hx2⟩ := ih hpos
      exact ⟨x, List.mem_cons_of_mem k hx1, hx2⟩

theorem countKeys_clear_one_nodup {α : Type} [DecidableEq α] (p : α → Bool) (ks : List α)
    (k0 : α) (hnd : ks.Nodup) (hmem : k0 ∈ ks) (ht : p k0 = true) :
    countKeys (fun k => if k = k0 then false else p k) ks + 1 = countKeys p ks := by
  induction ks with
  | nil => cases hmem
  | cons k ks' ih =>
    obtain ⟨hkn, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hk0 : k = k0
    · subst hk0
      have htail : countKeys (fun x => if x = k then false else p x) ks' = countKeys p ks' :=
        countKeys_congr _ _ ks' (fun x hx => by
          have hne : x ≠ k := fun h => hkn (h ▸ hx)
          simp [hne])
      simp only [countKeys, ite_true, Bool.false_eq_true, ite_false, ht, htail]
      omega
    · have hmem' : k0 ∈ ks' := (List.mem_cons.mp hmem).resolve_left (fun h => hk0 h.symm)
      have ih' := ih hnd' hmem'
      simp only [countKeys, hk0, ite_false]
      omega

theorem countKeys_set_one_nodup {α : Type} [DecidableEq α] (p : α → Bool) (ks : List α)
    (k0 : α) (hnd : ks.Nodup) (hmem : k0 ∈ ks) (hf : p k0 = false) :
    countKeys (fun k => if k = k0 then true else p k) ks = countKeys p ks + 1 := by
  induction ks with
  | nil => cases hmem
  | cons k ks' ih =>
    obtain ⟨hkn, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hk0 : k = k0
    · subst hk0
      have htail : countKeys (fun x => if x = k then true else p x) ks' = countKeys p ks' :=
        countKeys_congr _ _ ks' (fun x hx => by
          have hne : x ≠ k := fun h => hkn (h ▸ hx)
          simp [hne])
      simp only [countKeys, ite_true, hf, Bool.false_eq_true, ite_false, htail]
      omega
    · have hmem' : k0 ∈ ks' := (List.mem_cons.mp hmem).resolve_left (fun h => hk0 h.symm)
      have ih' := ih hnd' hmem'
      simp only [countKeys, hk0, ite_false]
      omega

/-! ### 3. 2D Chain-Wide Leg Sums & Active-Leg Counts (`sumChainLegs`, `countChainLegs`) -/

/-- 2D chain-wide leg sum: `∑_{k ∈ ks} ∑_{i < n} legVal k i`. -/
def sumChainLegs {α : Type} (legVal : α → Nat → Nat) (n : Nat) (ks : List α) : Nat :=
  sumListMap (fun k => sumN (legVal k) n) ks

/-- 2D chain-wide active-leg count: `∑_{k ∈ ks} #{i < n | legAct k i}`. -/
def countChainLegs {α : Type} (legAct : α → Nat → Bool) (n : Nat) (ks : List α) : Nat :=
  sumListMap (fun k => countN (legAct k) n) ks

theorem sumChainLegs_congr {α : Type} (f g : α → Nat → Nat) (n : Nat) (ks : List α)
    (h : ∀ k, k ∈ ks → ∀ i, i < n → f k i = g k i) :
    sumChainLegs f n ks = sumChainLegs g n ks :=
  sumListMap_congr _ _ ks (fun k hk => sumN_congr _ _ n (fun i hi => h k hk i hi))

theorem sumChainLegs_le_of_pointwise {α : Type} (f g : α → Nat → Nat) (n : Nat) (ks : List α)
    (h : ∀ k, k ∈ ks → ∀ i, i < n → f k i ≤ g k i) :
    sumChainLegs f n ks ≤ sumChainLegs g n ks :=
  sumListMap_le_of_pointwise _ _ ks (fun k hk => sumN_le_of_pointwise _ _ n (fun i hi => h k hk i hi))

theorem sumChainLegs_mem_le {α : Type} (f : α → Nat → Nat) (n : Nat) (ks : List α)
    {k : α} {i : Nat} (hk : k ∈ ks) (hi : i < n) :
    f k i ≤ sumChainLegs f n ks :=
  Nat.le_trans (sumN_le_at (f k) n i hi) (sumListMap_mem_le (fun k => sumN (f k) n) ks hk)

theorem sumChainLegs_eq_zero_iff {α : Type} (f : α → Nat → Nat) (n : Nat) (ks : List α) :
    sumChainLegs f n ks = 0 ↔ ∀ k, k ∈ ks → ∀ i, i < n → f k i = 0 := by
  unfold sumChainLegs
  rw [sumListMap_eq_zero_iff]
  constructor
  · intro h k hk
    exact (sumN_eq_zero_iff (f k) n).mp (h k hk)
  · intro h k hk
    exact (sumN_eq_zero_iff (f k) n).mpr (h k hk)

theorem sumChainLegs_pos_exists {α : Type} (f : α → Nat → Nat) (n : Nat) (ks : List α)
    (h : 0 < sumChainLegs f n ks) :
    ∃ k, k ∈ ks ∧ ∃ i, i < n ∧ 0 < f k i := by
  obtain ⟨k, hk, hkn⟩ := sumListMap_pos_exists (fun k => sumN (f k) n) ks h
  obtain ⟨i, hi, hpos⟩ := sumN_pos_exists (f k) n hkn
  exact ⟨k, hk, i, hi, hpos⟩

theorem sumChainLegs_add_fresh_key {α : Type} (f : α → Nat → Nat) (n : Nat)
    (ks : List α) (kNew : α) (hZero : ∀ i, i < n → f kNew i = 0) :
    sumChainLegs f n (kNew :: ks) = sumChainLegs f n ks := by
  simp only [sumChainLegs, sumListMap]
  have hz : sumN (f kNew) n = 0 := (sumN_eq_zero_iff (f kNew) n).mpr hZero
  omega

theorem sumChainLegs_update_one_nodup {α : Type} [DecidableEq α]
    (f : α → Nat → Nat) (n : Nat) (ks : List α) (k0 : α) (idx v : Nat)
    (hnd : ks.Nodup) (hmem : k0 ∈ ks) (hi : idx < n) :
    sumChainLegs (fun k i => if k = k0 ∧ i = idx then v else f k i) n ks + f k0 idx =
      sumChainLegs f n ks + v := by
  let v' := sumN (fun i => if i = idx then v else f k0 i) n
  have h1 : sumChainLegs (fun k i => if k = k0 ∧ i = idx then v else f k i) n ks =
      sumListMap (fun k => if k = k0 then v' else sumN (f k) n) ks := by
    apply sumListMap_congr
    intro k _
    by_cases hk : k = k0
    · subst hk
      simp only [ite_true]
      exact sumN_congr _ _ n (fun i _ => by simp)
    · simp only [hk, ite_false]
      exact sumN_congr _ _ n (fun i _ => by simp)
  have h2 := sumListMap_update_nodup (fun k => sumN (f k) n) ks k0 v' hnd hmem
  have h3 := sumN_update_at (f k0) n idx v hi
  change sumListMap (fun k => if k = k0 then v' else sumN (f k) n) ks + sumN (f k0) n =
    sumChainLegs f n ks + v' at h2
  omega

theorem sumChainLegs_zero_one_nodup {α : Type} [DecidableEq α]
    (f : α → Nat → Nat) (n : Nat) (ks : List α) (k0 : α) (idx : Nat)
    (hnd : ks.Nodup) (hmem : k0 ∈ ks) (hi : idx < n) :
    sumChainLegs (fun k i => if k = k0 ∧ i = idx then 0 else f k i) n ks =
      sumChainLegs f n ks - f k0 idx := by
  have h := sumChainLegs_update_one_nodup f n ks k0 idx 0 hnd hmem hi
  omega

theorem sumChainLegs_update_two_distinct_nodup {α : Type} [DecidableEq α]
    (f : α → Nat → Nat) (n : Nat) (ks : List α) (k1 k2 : α) (i1 i2 v1 v2 : Nat)
    (hnd : ks.Nodup) (hm1 : k1 ∈ ks) (hm2 : k2 ∈ ks) (hne : k1 ≠ k2)
    (hi1 : i1 < n) (hi2 : i2 < n) :
    sumChainLegs (fun k i => if k = k1 ∧ i = i1 then v1 else if k = k2 ∧ i = i2 then v2 else f k i) n ks
      + f k1 i1 + f k2 i2 = sumChainLegs f n ks + v1 + v2 := by
  let f2 : α → Nat → Nat := fun k i => if k = k2 ∧ i = i2 then v2 else f k i
  have h1 := sumChainLegs_update_one_nodup f2 n ks k1 i1 v1 hnd hm1 hi1
  have h2 := sumChainLegs_update_one_nodup f n ks k2 i2 v2 hnd hm2 hi2
  have hf2 : f2 k1 i1 = f k1 i1 := by simp [f2, hne]
  rw [hf2] at h1
  change sumChainLegs (fun k i => if k = k1 ∧ i = i1 then v1 else if k = k2 ∧ i = i2 then v2 else f k i) n ks
    + f k1 i1 = sumChainLegs f2 n ks + v1 at h1
  change sumChainLegs f2 n ks + f k2 i2 = sumChainLegs f n ks + v2 at h2
  omega

theorem sumChainLegs_eq_single_when_count_one {α : Type} [DecidableEq α]
    (f : α → Nat → Nat) (n : Nat) (ks : List α) (k0 : α) (idx : Nat)
    (hnd : ks.Nodup) (hmem : k0 ∈ ks) (hi : idx < n)
    (hOther : ∀ k, k ∈ ks → ∀ i, i < n → (k ≠ k0 ∨ i ≠ idx) → f k i = 0) :
    sumChainLegs f n ks = f k0 idx := by
  have h1 := sumChainLegs_update_one_nodup f n ks k0 idx 0 hnd hmem hi
  have h0 : sumChainLegs (fun k i => if k = k0 ∧ i = idx then 0 else f k i) n ks = 0 := by
    apply (sumChainLegs_eq_zero_iff _ n ks).mpr
    intro k hk i hi'
    by_cases hki : k = k0 ∧ i = idx
    · simp [hki]
    · simp only [hki, ite_false]
      by_cases hkk : k = k0
      · exact hOther k hk i hi' (Or.inr (fun hii => hki ⟨hkk, hii⟩))
      · exact hOther k hk i hi' (Or.inl hkk)
  omega

theorem countChainLegs_congr {α : Type} (p q : α → Nat → Bool) (n : Nat) (ks : List α)
    (h : ∀ k, k ∈ ks → ∀ i, i < n → p k i = q k i) :
    countChainLegs p n ks = countChainLegs q n ks :=
  sumListMap_congr _ _ ks (fun k hk => countN_congr _ _ n (fun i hi => h k hk i hi))

theorem countChainLegs_eq_zero_iff {α : Type} (p : α → Nat → Bool) (n : Nat) (ks : List α) :
    countChainLegs p n ks = 0 ↔ ∀ k, k ∈ ks → ∀ i, i < n → p k i = false := by
  unfold countChainLegs
  rw [sumListMap_eq_zero_iff]
  constructor
  · intro h k hk
    exact (countN_eq_zero_iff (p k) n).mp (h k hk)
  · intro h k hk
    exact (countN_eq_zero_iff (p k) n).mpr (h k hk)

theorem countChainLegs_pos_exists {α : Type} (p : α → Nat → Bool) (n : Nat) (ks : List α)
    (h : 0 < countChainLegs p n ks) :
    ∃ k, k ∈ ks ∧ ∃ i, i < n ∧ p k i = true := by
  obtain ⟨k, hk, hkn⟩ := sumListMap_pos_exists (fun k => countN (p k) n) ks h
  obtain ⟨i, hi, hpi⟩ := countN_pos_exists (p k) n hkn
  exact ⟨k, hk, i, hi, hpi⟩

theorem countChainLegs_add_fresh_key {α : Type} (p : α → Nat → Bool) (n : Nat)
    (ks : List α) (kNew : α) (hFalse : ∀ i, i < n → p kNew i = false) :
    countChainLegs p n (kNew :: ks) = countChainLegs p n ks := by
  simp only [countChainLegs, sumListMap]
  have hz : countN (p kNew) n = 0 := (countN_eq_zero_iff (p kNew) n).mpr hFalse
  omega

theorem countChainLegs_set_one_nodup {α : Type} [DecidableEq α]
    (p : α → Nat → Bool) (n : Nat) (ks : List α) (k0 : α) (idx : Nat)
    (hnd : ks.Nodup) (hmem : k0 ∈ ks) (hi : idx < n) (hf : p k0 idx = false) :
    countChainLegs (fun k i => if k = k0 ∧ i = idx then true else p k i) n ks =
      countChainLegs p n ks + 1 := by
  let v' := countN (fun i => if i = idx then true else p k0 i) n
  have h1 : countChainLegs (fun k i => if k = k0 ∧ i = idx then true else p k i) n ks =
      sumListMap (fun k => if k = k0 then v' else countN (p k) n) ks := by
    apply sumListMap_congr
    intro k _
    by_cases hk : k = k0
    · subst hk
      simp only [ite_true]
      exact countN_congr _ _ n (fun i _ => by simp)
    · simp only [hk, ite_false]
      exact countN_congr _ _ n (fun i _ => by simp)
  have h2 := sumListMap_update_nodup (fun k => countN (p k) n) ks k0 v' hnd hmem
  have h3 := countN_set_at (p k0) n idx hi hf
  change sumListMap (fun k => if k = k0 then v' else countN (p k) n) ks + countN (p k0) n =
    countChainLegs p n ks + v' at h2
  omega

theorem countChainLegs_clear_one_nodup {α : Type} [DecidableEq α]
    (p : α → Nat → Bool) (n : Nat) (ks : List α) (k0 : α) (idx : Nat)
    (hnd : ks.Nodup) (hmem : k0 ∈ ks) (hi : idx < n) (ht : p k0 idx = true) :
    countChainLegs (fun k i => if k = k0 ∧ i = idx then false else p k i) n ks + 1 =
      countChainLegs p n ks := by
  let v' := countN (fun i => if i = idx then false else p k0 i) n
  have h1 : countChainLegs (fun k i => if k = k0 ∧ i = idx then false else p k i) n ks =
      sumListMap (fun k => if k = k0 then v' else countN (p k) n) ks := by
    apply sumListMap_congr
    intro k _
    by_cases hk : k = k0
    · subst hk
      simp only [ite_true]
      exact countN_congr _ _ n (fun i _ => by simp)
    · simp only [hk, ite_false]
      exact countN_congr _ _ n (fun i _ => by simp)
  have h2 := sumListMap_update_nodup (fun k => countN (p k) n) ks k0 v' hnd hmem
  have h3 := countN_clear_at (p k0) n idx hi ht
  change sumListMap (fun k => if k = k0 then v' else countN (p k) n) ks + countN (p k0) n =
    countChainLegs p n ks + v' at h2
  omega

/-! ### 4. Multi-Domain & Two-Program Trace Composition -/

/-- Abstract domain-tagged transition step (for cross-market / multi-domain isolation). -/
structure DomainStep (Dom State : Type) where
  dom  : Dom
  step : State → State → Prop

/-- Multi-step trace over a list of domain-tagged steps. -/
inductive DomainTrace {Dom State : Type} : List (DomainStep Dom State) → State → State → Prop
  | nil (s : State) : DomainTrace [] s s
  | cons {ds : DomainStep Dom State} {rest : List (DomainStep Dom State)} {s1 s2 s3 : State} :
      ds.step s1 s2 → DomainTrace rest s2 s3 → DomainTrace (ds :: rest) s1 s3

theorem domainTrace_preserves_other_domain {Dom State Obs : Type}
    (obsG : State → Obs) (G : Dom) (steps : List (DomainStep Dom State)) (s1 s2 : State)
    (hTr : DomainTrace steps s1 s2)
    (hAllNotG : ∀ ds, ds ∈ steps → ds.dom ≠ G)
    (hIso : ∀ (ds : DomainStep Dom State) a b, ds.dom ≠ G → ds.step a b → obsG b = obsG a) :
    obsG s2 = obsG s1 := by
  induction hTr with
  | nil _ => rfl
  | @cons ds rest a b c hst _ ih =>
    have hNe : ds.dom ≠ G := hAllNotG ds List.mem_cons_self
    have h1 : obsG b = obsG a := hIso ds a b hNe hst
    have h2 : obsG c = obsG b := ih (fun d hd => hAllNotG d (List.mem_cons_of_mem ds hd))
    exact h2.trans h1

theorem domainTrace_monotone_when_other_preserves {Dom State : Type} [DecidableEq Dom]
    (fG : State → Nat) (G : Dom) (steps : List (DomainStep Dom State)) (s1 s2 : State)
    (hTr : DomainTrace steps s1 s2)
    (hOther : ∀ (ds : DomainStep Dom State) a b, ds.dom ≠ G → ds.step a b → fG b = fG a)
    (hOwn : ∀ (ds : DomainStep Dom State) a b, ds.dom = G → ds.step a b → fG a ≤ fG b) :
    fG s1 ≤ fG s2 := by
  induction hTr with
  | nil _ => exact Nat.le_refl _
  | @cons ds rest a b c hst _ ih =>
    by_cases hdom : ds.dom = G
    · exact Nat.le_trans (hOwn ds a b hdom hst) ih
    · rw [← hOther ds a b hdom hst]
      exact ih

/-- Abstract two-program step (caller + callee interleaving). -/
inductive TwoProgStep (State : Type) (Pcaller Pcallee : State → State → Prop) : State → State → Prop
  | caller {s1 s2 : State} : Pcaller s1 s2 → TwoProgStep State Pcaller Pcallee s1 s2
  | callee {s1 s2 : State} : Pcallee s1 s2 → TwoProgStep State Pcaller Pcallee s1 s2

/-- Multi-step interleaved trace of a caller program and a callee program. -/
inductive TwoProgTrace (State : Type) (Pcaller Pcallee : State → State → Prop) : State → State → Prop
  | refl (s : State) : TwoProgTrace State Pcaller Pcallee s s
  | step {s1 s2 s3 : State} :
      TwoProgStep State Pcaller Pcallee s1 s2 →
      TwoProgTrace State Pcaller Pcallee s2 s3 →
      TwoProgTrace State Pcaller Pcallee s1 s3

theorem twoProgTrace_preserves_inv {State : Type}
    (Pcaller Pcallee : State → State → Prop) (Inv : State → Prop)
    (hCaller : ∀ a b, Inv a → Pcaller a b → Inv b)
    (hCallee : ∀ a b, Inv a → Pcallee a b → Inv b)
    {s1 s2 : State} (hTr : TwoProgTrace State Pcaller Pcallee s1 s2) (h0 : Inv s1) :
    Inv s2 := by
  revert h0
  induction hTr with
  | refl _ => exact fun h => h
  | step hstep _ ih =>
    intro h
    cases hstep with
    | caller hp => exact ih (hCaller _ _ h hp)
    | callee hp => exact ih (hCallee _ _ h hp)

theorem twoProgTrace_callee_contract_eliminated {State : Type}
    (Contract : (State → State → Prop) → Prop)
    (Pcaller : (State → State → Prop) → State → State → Prop)
    (Pcallee : State → State → Prop) (Inv : State → Prop)
    (hCalleeSat : Contract Pcallee)
    (hCallerPres : ∀ C, Contract C → ∀ a b, Inv a → Pcaller C a b → Inv b)
    (hCalleePres : ∀ a b, Inv a → Pcallee a b → Inv b)
    {s1 s2 : State} (hTr : TwoProgTrace State (Pcaller Pcallee) Pcallee s1 s2) (h0 : Inv s1) :
    Inv s2 :=
  twoProgTrace_preserves_inv (Pcaller Pcallee) Pcallee Inv
    (hCallerPres Pcallee hCalleeSat) hCalleePres hTr h0

/-! ### 5. Compounded Oracle Price Bounds & Single-Leg Wind-Down -/

/-- Single-slot compounded price upper step with per-slot bps cap `m`: `p + ⌊p * m / 10000⌋`. -/
def stepMaxPrice (m p : Nat) : Nat :=
  p + p * m / 10000

/-- `n`-slot compounded price upper bound. -/
def iterMaxPrice (m : Nat) : Nat → Nat → Nat
  | 0, p => p
  | n + 1, p => iterMaxPrice m n (stepMaxPrice m p)

/-- Single-slot compounded price lower step: `p - ⌊p * m / 10000⌋`. -/
def stepMinPrice (m p : Nat) : Nat :=
  p - p * m / 10000

/-- `n`-slot compounded price lower bound. -/
def iterMinPrice (m : Nat) : Nat → Nat → Nat
  | 0, p => p
  | n + 1, p => iterMinPrice m n (stepMinPrice m p)

theorem stepMaxPrice_ge (m p : Nat) :
    p ≤ stepMaxPrice m p :=
  Nat.le_add_right p _

theorem stepMaxPrice_monotone (m p1 p2 : Nat) (h : p1 ≤ p2) :
    stepMaxPrice m p1 ≤ stepMaxPrice m p2 :=
  Nat.add_le_add h (Nat.div_le_div_right (Nat.mul_le_mul_right m h))

theorem iterMaxPrice_monotone_p (m n p1 p2 : Nat) (h : p1 ≤ p2) :
    iterMaxPrice m n p1 ≤ iterMaxPrice m n p2 := by
  induction n generalizing p1 p2 with
  | zero => exact h
  | succ n ih => exact ih _ _ (stepMaxPrice_monotone m p1 p2 h)

theorem iterMaxPrice_monotone_n (m n1 n2 p : Nat) (h : n1 ≤ n2) :
    iterMaxPrice m n1 p ≤ iterMaxPrice m n2 p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hstep : iterMaxPrice m (n1 + (k + 1)) p =
        iterMaxPrice m (n1 + k) (stepMaxPrice m p) := rfl
    rw [hstep]
    exact Nat.le_trans ih (iterMaxPrice_monotone_p m (n1 + k) p _ (stepMaxPrice_ge m p))

theorem iterMaxPrice_pow_bound (m n p : Nat) :
    iterMaxPrice m n p * (10000 ^ n) ≤ p * ((10000 + m) ^ n) := by
  induction n generalizing p with
  | zero => simp [iterMaxPrice]
  | succ n ih =>
    have key : ∀ q : Nat, (q + q * m / 10000) * 10000 ≤ q * (10000 + m) := fun q => by
      have h1 : (q * m / 10000) * 10000 ≤ q * m := Nat.div_mul_le_self _ _
      calc (q + q * m / 10000) * 10000
          = q * 10000 + (q * m / 10000) * 10000 := Nat.add_mul _ _ _
        _ ≤ q * 10000 + q * m := Nat.add_le_add_left h1 _
        _ = q * (10000 + m) := (Nat.mul_add _ _ _).symm
    calc iterMaxPrice m (n + 1) p * 10000 ^ (n + 1)
        = iterMaxPrice m n (p + p * m / 10000) * 10000 ^ n * 10000 := by
            simp only [iterMaxPrice, stepMaxPrice, Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (p + p * m / 10000) * (10000 + m) ^ n * 10000 :=
            Nat.mul_le_mul_right _ (ih (p + p * m / 10000))
      _ = (p + p * m / 10000) * 10000 * (10000 + m) ^ n := Nat.mul_right_comm _ _ _
      _ ≤ p * (10000 + m) * (10000 + m) ^ n := Nat.mul_le_mul_right _ (key p)
      _ = p * ((10000 + m) ^ n * (10000 + m)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (10000 + m) ((10000 + m) ^ n)]
      _ = p * (10000 + m) ^ (n + 1) := by rw [Nat.pow_succ]

theorem iterMinPrice_le (m n p : Nat) :
    iterMinPrice m n p ≤ p := by
  induction n generalizing p with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (ih (stepMinPrice m p)) (Nat.sub_le p _)

/-- Single-leg wind-down open-interest update: `oi - ⌊rawB * oi / rSide⌋`. -/
def windDownOi (oi rawB rSide : Nat) : Nat :=
  oi - rawB * oi / rSide

/-- Single-leg wind-down remaining side raw sum: `rSide - rawB`. -/
def windDownRaw (rawB rSide : Nat) : Nat :=
  rSide - rawB

theorem single_leg_winddown_ratio_zero_when_equal (rawB oi rSide : Nat)
    (hEq : rawB = rSide) (hPos : 0 < rSide) (_hLe : oi ≤ rSide) :
    oi - rawB * oi / rSide = 0 ∧ rSide - rawB = 0 := by
  subst hEq
  exact ⟨by rw [Nat.mul_comm, Nat.mul_div_cancel _ hPos, Nat.sub_self], Nat.sub_self rawB⟩

theorem windDown_preserves_oi_le_raw (oi rawB rSide : Nat)
    (hOi : oi ≤ rSide) (hRaw : rawB ≤ rSide) (hPos : 0 < rSide) :
    windDownOi oi rawB rSide ≤ windDownRaw rawB rSide := by
  unfold windDownOi windDownRaw
  by_cases h : rSide - rawB ≤ oi
  · have hle : oi - (rSide - rawB) ≤ rawB := by omega
    have h4 : (oi - (rSide - rawB)) + (rSide - rawB) = oi := Nat.sub_add_cancel h
    have h3 : rawB * oi = rawB * (oi - (rSide - rawB)) + rawB * (rSide - rawB) := by
      rw [← Nat.mul_add, h4]
    have h5 : (oi - (rSide - rawB)) * (rSide - rawB) ≤ rawB * (rSide - rawB) :=
      Nat.mul_le_mul_right (rSide - rawB) hle
    have h8 : rawB + (rSide - rawB) = rSide := by omega
    have h6 : (oi - (rSide - rawB)) * rSide
        = rawB * (oi - (rSide - rawB)) + (oi - (rSide - rawB)) * (rSide - rawB) := by
      rw [Nat.mul_comm (oi - (rSide - rawB)) (rSide - rawB), ← Nat.add_mul, h8, Nat.mul_comm]
    have hmul : (oi - (rSide - rawB)) * rSide ≤ rawB * oi := by
      rw [h6, h3]
      exact Nat.add_le_add_left h5 _
    have hdiv : oi - (rSide - rawB) ≤ rawB * oi / rSide :=
      (Nat.le_div_iff_mul_le hPos).mpr hmul
    omega
  · have hsub : oi - rawB * oi / rSide ≤ oi := Nat.sub_le oi _
    omega

theorem windDown_zeroes_on_last_leg (oi rawB rSide : Nat)
    (_hOi : oi ≤ rSide) (hEq : rawB = rSide) (hPos : 0 < rSide) :
    windDownOi oi rawB rSide = 0 ∧ windDownRaw rawB rSide = 0 := by
  unfold windDownOi windDownRaw
  subst hEq
  exact ⟨by rw [Nat.mul_div_cancel_left oi hPos, Nat.sub_self], Nat.sub_self rawB⟩

theorem windDown_strictly_decreases_raw (rawB rSide : Nat)
    (hPos : 0 < rawB) (hLe : rawB ≤ rSide) :
    windDownRaw rawB rSide < rSide := by
  unfold windDownRaw
  omega

theorem side_sum_after_full_and_partial_close (sideSum legRaw delta : Nat)
    (hLeg : legRaw ≤ sideSum) (hDelta : delta ≤ legRaw) :
    (sideSum - delta) - (legRaw - delta) = sideSum - legRaw := by
  omega

end LeanSVM.Verify.ChainLegSum

import LeanSVM.Verify.LoopFrame
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.Hygiene

/-!
# Generic bounded-`UInt64` loop engine

Tail-recursive loops `go (i n : UInt64) … : SolanaM α` that step `i ↦ i + 1` while `i < n`.
The measure `n.toNat - i.toNat` and the no-wrap fact `(i + 1).toNat = i.toNat + 1` are
handled once here.  Every principle takes the two unfolding equations of the loop:

* `hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a'`
* `hGe : ∀ i a, ¬ i < n → go i a = fin i a`

and offers an induction, a frame, a read-only fold/check, a mutating-stride and a forward
(constructive) principle.
-/

namespace LeanSVM.Verify.LoopAuto

open LeanSVM

/-! ### 1. `UInt64` index arithmetic -/

theorem idx_succ_toNat {i n : UInt64} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have := UInt64.lt_iff_toNat_lt.mp h
  have := n.toNat_lt
  rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]

theorem idx_succ_le {i n : UInt64} (h : i < n) : i + 1 ≤ n := by
  rw [UInt64.le_iff_toNat_le, idx_succ_toNat h]
  have := UInt64.lt_iff_toNat_lt.mp h
  omega

theorem idx_le_succ {i n : UInt64} (h : i < n) : i ≤ i + 1 := by
  rw [UInt64.le_iff_toNat_le, idx_succ_toNat h]; omega

theorem idx_eq_of_le_of_not_lt {i n : UInt64} (hi : i ≤ n) (h : ¬ i < n) : i = n :=
  UInt64.le_antisymm hi (Nat.le_of_not_lt fun x => h (UInt64.lt_iff_toNat_lt.mpr x) |>.elim)

/-- Pure fold of `next` over `[i, n)`, by the downward fuel `n.toNat - i.toNat`. -/
def u64FoldAux {α : Type} (next : UInt64 → α → α) : Nat → UInt64 → α → α
  | 0, _, a => a
  | k + 1, i, a => u64FoldAux next k (i + 1) (next i a)

def u64Fold {α : Type} (next : UInt64 → α → α) (i n : UInt64) (a : α) : α :=
  u64FoldAux next (n.toNat - i.toNat) i a

theorem u64Fold_ge {α : Type} (next : UInt64 → α → α) {i n : UInt64} (h : ¬ i < n) (a : α) :
    u64Fold next i n a = a := by
  have : ¬ i.toNat < n.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
  unfold u64Fold
  rw [show n.toNat - i.toNat = 0 by omega]
  rfl

theorem u64Fold_lt {α : Type} (next : UInt64 → α → α) {i n : UInt64} (h : i < n) (a : α) :
    u64Fold next i n a = u64Fold next (i + 1) n (next i a) := by
  have hlt := UInt64.lt_iff_toNat_lt.mp h
  have hs := idx_succ_toNat h
  unfold u64Fold
  rw [show n.toNat - i.toNat = (n.toNat - (i + 1).toNat) + 1 by omega]
  rfl

/-! ### 2. Core induction -/

/-- Downward-measure induction for any `go : UInt64 → α → SolanaM β` (supports early exit). -/
theorem u64_loop_ind {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {Inv : UInt64 → α → SvmState → Prop} {Post : β → SvmState → Prop}
    (hBase : ∀ i a s r s', n ≤ i → Inv i a s → go i a s = .ok r s' → Post r s')
    (hStep : ∀ i a s r s', i < n → Inv i a s → go i a s = .ok r s' →
      Post r s' ∨ ∃ a1 s1, Inv (i + 1) a1 s1 ∧ go (i + 1) a1 s1 = .ok r s')
    {i : UInt64} {a : α} {s : SvmState} {r : β} {s' : SvmState}
    (hI : Inv i a s) (h : go i a s = .ok r s') : Post r s' := by
  suffices ∀ k i a s, n.toNat - i.toNat = k → Inv i a s → go i a s = .ok r s' → Post r s' from
    this _ i a s rfl hI h
  intro k
  induction k with
  | zero =>
    intro i a s hk hI h
    exact hBase i a s r s' (UInt64.le_iff_toNat_le.mpr (by omega)) hI h
  | succ k ih =>
    intro i a s hk hI h
    have hlt : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    rcases hStep i a s r s' hlt hI h with hP | ⟨a1, s1, hI1, h1⟩
    · exact hP
    · exact ih (i + 1) a1 s1 (by rw [idx_succ_toNat hlt]; omega) hI1 h1

/-- Invariant principle for loops of shape `if i < n then body >>= go (i+1) else fin`. -/
theorem u64_loop_inv {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    {Inv : UInt64 → α → SvmState → Prop} {Post : β → SvmState → Prop}
    (hBody : ∀ i a s a' s', i < n → Inv i a s → body i a s = .ok a' s' → Inv (i + 1) a' s')
    (hFin : ∀ a s r s', Inv n a s → fin n a s = .ok r s' → Post r s')
    {i : UInt64} {a : α} {s : SvmState} {r : β} {s' : SvmState}
    (hi : i ≤ n) (hI : Inv i a s) (h : go i a s = .ok r s') : Post r s' := by
  refine u64_loop_ind (n := n) (Inv := fun i a s => Inv i a s ∧ i ≤ n) ?_ ?_ ⟨hI, hi⟩ h
  · intro i a s r s' hn ⟨hI, hi⟩ h
    have hin : i = n := UInt64.le_antisymm hi hn
    subst hin
    rw [hGe i a (fun x => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp x))] at h
    exact hFin a s r s' hI h
  · intro i a s r s' hlt ⟨hI, _⟩ h
    rw [hLt i a hlt, bind_ok_iff] at h
    obtain ⟨a1, s1, hb, hg⟩ := h
    exact Or.inr ⟨a1, s1, ⟨hBody i a s a1 s1 hlt hI hb, idx_succ_le hlt⟩, hg⟩

/-! ### 3. Frame principles -/

theorem u64_loop_frame {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β} {W : Ptr → Prop}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    (hBody : ∀ i a s a' s', i < n → body i a s = .ok a' s' → MemStackOr s s' W)
    (hFin : ∀ a s r s', fin n a s = .ok r s' → MemStackOr s s' W)
    {i : UInt64} {a : α} {s : SvmState} {r : β} {s' : SvmState}
    (hi : i ≤ n) (h : go i a s = .ok r s') : MemStackOr s s' W :=
  u64_loop_inv hLt hGe (Inv := fun _ _ st => MemStackOr s st W) (Post := fun _ st => MemStackOr s st W)
    (fun i a st a' st' hlt hM hb => hM.trans_same (hBody i a st a' st' hlt hb))
    (fun a st r st' hM hf => hM.trans_same (hFin a st r st' hf)) hi (MemStackOr.refl s W) h

theorem u64_loop_writesWithin {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β} {R : Ptr → Prop}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    (hBody : ∀ i a, i < n → WritesWithin R (body i a))
    (hFin : ∀ a, WritesWithin R (fin n a))
    {i : UInt64} (hi : i ≤ n) (a : α) : WritesWithin R (go i a) := by
  intro s r s' h
  have key := u64_loop_inv hLt hGe (Inv := fun _ _ st => memEqOutside st.mem s.mem R)
    (Post := fun _ st => memEqOutside st.mem s.mem R)
    (fun i a st a' st' hlt hM hb => memEqOutside_trans (hBody i a hlt st a' st' hb) hM)
    (fun a st r st' hM hf => memEqOutside_trans (hFin a st r st' hf) hM) hi
    (memEqOutside_refl _ _) h
  exact key

/-! ### 4. Read-only check / fold loops -/

/-- Read-only fold: state is preserved, accumulator follows `next`, and `Check j` holds on
    every index visited. -/
theorem u64_loop_fold {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    (s0 : SvmState) (next : UInt64 → α → α) (out : α → β) (Check : UInt64 → SvmState → Prop)
    (hBody : ∀ i a a' s', i < n → body i a s0 = .ok a' s' → s' = s0 ∧ a' = next i a ∧ Check i s0)
    (hFin : ∀ a r s', fin n a s0 = .ok r s' → s' = s0 ∧ r = out a)
    {i : UInt64} {a : α} {r : β} {s' : SvmState}
    (hi : i ≤ n) (h : go i a s0 = .ok r s') :
    s' = s0 ∧ r = out (u64Fold next i n a) ∧ ∀ j, i ≤ j → j < n → Check j s0 := by
  have hJ : ∀ {j k : UInt64}, j < k + 1 → k < n → j < k ∨ j = k := by
    intro j k hj hk
    have := idx_succ_toNat hk
    have := UInt64.lt_iff_toNat_lt.mp hj
    rcases Nat.lt_or_ge j.toNat k.toNat with h1 | h1
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h1)
    · exact Or.inr (UInt64.toNat_inj.mp (by omega))
  refine u64_loop_inv hLt hGe (i := i) (a := a) (s := s0) (r := r) (s' := s')
    (Inv := fun k b st => st = s0 ∧ u64Fold next k n b = u64Fold next i n a ∧
      ∀ j, i ≤ j → j < k → Check j s0)
    (Post := fun r' st => st = s0 ∧ r' = out (u64Fold next i n a) ∧ ∀ j, i ≤ j → j < n → Check j s0)
    ?_ ?_ hi ⟨rfl, rfl, fun j h1 h2 => absurd (Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp h1)
      (UInt64.lt_iff_toNat_lt.mp h2)) (Nat.lt_irrefl _)⟩ h
  · rintro k b st b' st' hk ⟨rfl, hF, hC⟩ hb
    obtain ⟨rfl, rfl, hc⟩ := hBody k b b' st' hk hb
    refine ⟨rfl, ?_, fun j hj1 hj2 => ?_⟩
    · rw [← u64Fold_lt next hk]; exact hF
    · rcases hJ hj2 hk with h | rfl
      · exact hC j hj1 h
      · exact hc
  · rintro b st r' st' ⟨rfl, hF, hC⟩ hf
    obtain ⟨rfl, rfl⟩ := hFin b r' st' hf
    exact ⟨rfl, by rw [← hF, u64Fold_ge next (fun x => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp x))], hC⟩

/-- Read-only validation loop (`Unit` accumulator): state preserved, `Check j` for every `j ∈ [i, n)`. -/
theorem u64_loop_check {n : UInt64} {go : UInt64 → Unit → SolanaM Unit}
    {body : UInt64 → Unit → SolanaM Unit} {fin : UInt64 → Unit → SolanaM Unit}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    (s0 : SvmState) (Check : UInt64 → SvmState → Prop)
    (hBody : ∀ i s', i < n → body i () s0 = .ok () s' → s' = s0 ∧ Check i s0)
    (hFin : ∀ s', fin n () s0 = .ok () s' → s' = s0)
    {i : UInt64} {s' : SvmState} (hi : i ≤ n) (h : go i () s0 = .ok () s') :
    s' = s0 ∧ ∀ j, i ≤ j → j < n → Check j s0 := by
  have := u64_loop_fold hLt hGe s0 (fun _ a => a) (fun a => a) Check
    (fun i a a' s' hlt hb => by
      obtain ⟨h1, h2⟩ := hBody i s' hlt (by simpa using hb)
      exact ⟨h1, rfl, h2⟩)
    (fun a r s' hf => ⟨hFin s' hf, rfl⟩) hi h
  exact ⟨this.1, this.2.2⟩

/-- Validation loop whose body may write memory inside `W`; `Check` must be `W`-stable. -/
theorem u64_loop_check_frame {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β} {W : Ptr → Prop}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    (Check : UInt64 → SvmState → Prop)
    (hStable : ∀ j s s', Check j s → MemStackOr s s' W → Check j s')
    (hBody : ∀ i a s a' s', i < n → body i a s = .ok a' s' → MemStackOr s s' W ∧ Check i s')
    (hFin : ∀ a s r s', fin n a s = .ok r s' → MemStackOr s s' W)
    {i : UInt64} {a : α} {s : SvmState} {r : β} {s' : SvmState}
    (hi : i ≤ n) (h : go i a s = .ok r s') :
    MemStackOr s s' W ∧ ∀ j, i ≤ j → j < n → Check j s' := by
  have hJ : ∀ {j k : UInt64}, j < k + 1 → k < n → j < k ∨ j = k := by
    intro j k hj hk
    have := idx_succ_toNat hk
    have := UInt64.lt_iff_toNat_lt.mp hj
    rcases Nat.lt_or_ge j.toNat k.toNat with h1 | h1
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h1)
    · exact Or.inr (UInt64.toNat_inj.mp (by omega))
  refine u64_loop_inv hLt hGe (i := i) (a := a) (s := s) (r := r) (s' := s')
    (Inv := fun k _ st => MemStackOr s st W ∧ ∀ j, i ≤ j → j < k → Check j st)
    (Post := fun _ st => MemStackOr s st W ∧ ∀ j, i ≤ j → j < n → Check j st)
    ?_ ?_ hi ⟨MemStackOr.refl s W, fun j h1 h2 => absurd (Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp h1)
      (UInt64.lt_iff_toNat_lt.mp h2)) (Nat.lt_irrefl _)⟩ h
  · rintro k b st b' st' hk ⟨hM, hC⟩ hb
    obtain ⟨hM', hc⟩ := hBody k b st b' st' hk hb
    refine ⟨hM.trans_same hM', fun j hj1 hj2 => ?_⟩
    rcases hJ hj2 hk with h | rfl
    · exact hStable j st st' (hC j hj1 h) hM'
    · exact hc
  · rintro b st r' st' ⟨hM, hC⟩ hf
    exact ⟨hM.trans_same (hFin b st r' st' hf), fun j h1 h2 => hStable j st st' (hC j h1 h2)
      (hFin b st r' st' hf)⟩

/-- `u64_loop_check` started from index `0`. -/
theorem u64_loop_check_zero {n : UInt64} {go : UInt64 → Unit → SolanaM Unit}
    {body : UInt64 → Unit → SolanaM Unit} {fin : UInt64 → Unit → SolanaM Unit}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    (s0 : SvmState) (Check : UInt64 → SvmState → Prop)
    (hBody : ∀ i s', i < n → body i () s0 = .ok () s' → s' = s0 ∧ Check i s0)
    (hFin : ∀ s', fin n () s0 = .ok () s' → s' = s0)
    {s' : SvmState} (h : go 0 () s0 = .ok () s') :
    s' = s0 ∧ ∀ j, j < n → Check j s0 :=
  let k := u64_loop_check hLt hGe s0 Check hBody hFin UInt64.zero_le h
  ⟨k.1, fun j hj => k.2 j UInt64.zero_le hj⟩

/-! ### 5. Mutating array-stride loops -/

/-- Indexed-region mutation: `body i` writes only in `R i` and establishes `Elem i`; later
    regions `R k` (`j < k`) preserve earlier `Elem j`. -/
theorem u64_loop_mut {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    (R : UInt64 → Ptr → Prop) (Elem : UInt64 → SvmState → Prop)
    (hStable : ∀ j k s s', j < k → k < n → Elem j s → memEqOutside s'.mem s.mem (R k) → Elem j s')
    (hBody : ∀ i a s a' s', i < n → body i a s = .ok a' s' →
      memEqOutside s'.mem s.mem (R i) ∧ Elem i s')
    (hFin : ∀ a s r s', fin n a s = .ok r s' → s' = s)
    {i : UInt64} {a : α} {s : SvmState} {r : β} {s' : SvmState}
    (hi : i ≤ n) (h : go i a s = .ok r s') :
    memEqOutside s'.mem s.mem (fun x => ∃ j, i ≤ j ∧ j < n ∧ R j x) ∧
      ∀ j, i ≤ j → j < n → Elem j s' := by
  have hJ : ∀ {j k : UInt64}, j < k + 1 → k < n → j < k ∨ j = k := by
    intro j k hj hk
    have := idx_succ_toNat hk
    have := UInt64.lt_iff_toNat_lt.mp hj
    rcases Nat.lt_or_ge j.toNat k.toNat with h1 | h1
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h1)
    · exact Or.inr (UInt64.toNat_inj.mp (by omega))
  refine u64_loop_inv hLt hGe (i := i) (a := a) (s := s) (r := r) (s' := s')
    (Inv := fun k _ st => i ≤ k ∧ memEqOutside st.mem s.mem (fun x => ∃ j, i ≤ j ∧ j < k ∧ R j x) ∧
      ∀ j, i ≤ j → j < k → Elem j st)
    (Post := fun _ st => memEqOutside st.mem s.mem (fun x => ∃ j, i ≤ j ∧ j < n ∧ R j x) ∧
      ∀ j, i ≤ j → j < n → Elem j st)
    ?_ ?_ hi ⟨UInt64.le_refl _, fun x _ => rfl, fun j h1 h2 =>
      absurd (Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp h1)
      (UInt64.lt_iff_toNat_lt.mp h2)) (Nat.lt_irrefl _)⟩ h
  · rintro k b st b' st' hk ⟨hik, hM, hC⟩ hb
    obtain ⟨hW, hE⟩ := hBody k b st b' st' hk hb
    refine ⟨UInt64.le_trans hik (idx_le_succ hk), fun x hx => ?_,
      fun j hj1 hj2 => ?_⟩
    · have h1 : ¬ R k x := fun hr => hx ⟨k, hik, UInt64.lt_iff_toNat_lt.mpr (by
        rw [idx_succ_toNat hk]; omega), hr⟩
      have h2 : ¬ ∃ j, i ≤ j ∧ j < k ∧ R j x := fun ⟨j, a1, a2, a3⟩ =>
        hx ⟨j, a1, UInt64.lt_iff_toNat_lt.mpr (by
          have := UInt64.lt_iff_toNat_lt.mp a2; rw [idx_succ_toNat hk]; omega), a3⟩
      exact (hW x h1).trans (hM x h2)
    · rcases hJ hj2 hk with h | rfl
      · exact hStable j k st st' h hk (hC j hj1 h) hW
      · exact hE
  · rintro b st r' st' ⟨hik, hM, hC⟩ hf
    obtain rfl := hFin b st r' st' hf
    exact ⟨hM, hC⟩

/-! #### Stride addressing -/

/-- No-wrap element address `(base + j * stride).toNat = base.toNat + j.toNat * stride.toNat`
    for every `j < n`, given the array fits in the address space. -/
theorem u64_stride_addr {base stride n j : UInt64} (hfit : base.toNat + n.toNat * stride.toNat ≤ 2 ^ 64)
    (hj : j < n) : (base + j * stride).toNat = base.toNat + j.toNat * stride.toNat := by
  have hj' := UInt64.lt_iff_toNat_lt.mp hj
  have h1 : (j.toNat + 1) * stride.toNat ≤ n.toNat * stride.toNat := Nat.mul_le_mul_right _ hj'
  rw [Nat.add_mul, Nat.one_mul] at h1
  have he : j.toNat * stride.toNat < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos stride.toNat with hz | hz
    · rw [hz, Nat.mul_zero]; omega
    · omega
  have hm : (j * stride).toNat = j.toNat * stride.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt he]
  have hb := base.toNat_lt
  have hlt : base.toNat + (j * stride).toNat < 2 ^ 64 := by
    rw [hm]
    rcases Nat.eq_zero_or_pos stride.toNat with hz | hz
    · rw [hz, Nat.mul_zero]; omega
    · omega
  rw [u64_add_toNat_noWrap hlt, hm]

/-- A `stride`-byte element region at index `j < n` lies inside the whole array span. -/
theorem u64_stride_span {base stride n j : UInt64} (hfit : base.toNat + n.toNat * stride.toNat ≤ 2 ^ 64)
    (hj : j < n) {x : Ptr} (hx : inSpanNat (base + j * stride) stride.toNat x) :
    inSpanNat base (n.toNat * stride.toNat) x := by
  have hj' := UInt64.lt_iff_toNat_lt.mp hj
  have h1 : (j.toNat + 1) * stride.toNat ≤ n.toNat * stride.toNat := Nat.mul_le_mul_right _ hj'
  rw [Nat.add_mul, Nat.one_mul] at h1
  have ha := u64_stride_addr hfit hj
  obtain ⟨hx1, hx2⟩ := hx
  rw [ha] at hx1 hx2
  exact ⟨by omega, by omega⟩

/-- Element regions of distinct indices `j < k` are disjoint. -/
theorem u64_stride_disjoint {base stride n j k : UInt64}
    (hfit : base.toNat + n.toNat * stride.toNat ≤ 2 ^ 64) (hk : k < n) (hjk : j < k) {x : Ptr}
    (hx : inSpanNat (base + k * stride) stride.toNat x) :
    ¬ inSpanNat (base + j * stride) stride.toNat x := by
  have hjk' := UInt64.lt_iff_toNat_lt.mp hjk
  have h1 : (j.toNat + 1) * stride.toNat ≤ k.toNat * stride.toNat := Nat.mul_le_mul_right _ hjk'
  rw [Nat.add_mul, Nat.one_mul] at h1
  have ha := u64_stride_addr hfit hk
  have hb := u64_stride_addr hfit (UInt64.lt_trans hjk hk)
  intro ⟨y1, y2⟩
  obtain ⟨x1, _⟩ := hx
  rw [ha] at x1
  rw [hb] at y2
  omega

/-- Array mutation: every element `j < n` is a `stride`-byte write region; conclusion is the
    whole-array footprint `[base, base + n * stride)` plus per-element postconditions. -/
theorem u64_loop_mut_stride {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    (base stride : UInt64) (hfit : base.toNat + n.toNat * stride.toNat ≤ 2 ^ 64)
    (Elem : UInt64 → SvmState → Prop)
    (hStable : ∀ j k s s', j < k → k < n → Elem j s →
      memEqOutside s'.mem s.mem (inSpanNat (base + k * stride) stride.toNat) → Elem j s')
    (hBody : ∀ i a s a' s', i < n → body i a s = .ok a' s' →
      memEqOutside s'.mem s.mem (inSpanNat (base + i * stride) stride.toNat) ∧ Elem i s')
    (hFin : ∀ a s r s', fin n a s = .ok r s' → s' = s)
    {i : UInt64} {a : α} {s : SvmState} {r : β} {s' : SvmState}
    (hi : i ≤ n) (h : go i a s = .ok r s') :
    memEqOutside s'.mem s.mem (inSpanNat base (n.toNat * stride.toNat)) ∧
      ∀ j, i ≤ j → j < n → Elem j s' := by
  obtain ⟨hw, he⟩ := u64_loop_mut hLt hGe (fun j => inSpanNat (base + j * stride) stride.toNat) Elem
    hStable hBody hFin hi h
  exact ⟨memEqOutside_weaken hw (fun x ⟨j, _, hj, hx⟩ => u64_stride_span hfit hj hx), he⟩

/-- A `readU64` whose 8-byte span avoids the write footprint `R` is unchanged. -/
theorem readU64_eq_of_outside {s1 s2 : SvmState} {R : Ptr → Prop} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : memEqOutside s2.mem s1.mem R)
    (hd : ∀ x, inSpanNat p 8 x → ¬ R x) : s2.readU64 p = s1.readU64 p :=
  readU64_eq_of_mem_agree hNW (fun x hx => h x (hd x hx))

/-! ### 6. Constructive forward execution -/

/-- Forward loop execution from a per-step existence lemma. -/
theorem u64_loop_fwd {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    {Inv : UInt64 → α → SvmState → Prop} {Post : β → SvmState → Prop}
    (hStep : ∀ i a s, i < n → Inv i a s → ∃ a' s', body i a s = .ok a' s' ∧ Inv (i + 1) a' s')
    (hFin : ∀ a s, Inv n a s → ∃ r s', fin n a s = .ok r s' ∧ Post r s')
    {i : UInt64} {a : α} {s : SvmState} (hi : i ≤ n) (hI : Inv i a s) :
    ∃ r s', go i a s = .ok r s' ∧ Post r s' := by
  suffices ∀ k i a s, n.toNat - i.toNat = k → i ≤ n → Inv i a s →
      ∃ r s', go i a s = .ok r s' ∧ Post r s' from this _ i a s rfl hi hI
  intro k
  induction k with
  | zero =>
    intro i a s hk hi hI
    have hin : i = n := UInt64.le_antisymm hi (UInt64.le_iff_toNat_le.mpr (by omega))
    subst hin
    obtain ⟨r, s', hf, hp⟩ := hFin a s hI
    refine ⟨r, s', ?_, hp⟩
    rw [hGe i a (fun x => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp x))]
    exact hf
  | succ k ih =>
    intro i a s hk hi hI
    have hlt : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨a', s1, hb, hI1⟩ := hStep i a s hlt hI
    obtain ⟨r, s', hg, hp⟩ := ih (i + 1) a' s1 (by rw [idx_succ_toNat hlt]; omega) (idx_succ_le hlt) hI1
    exact ⟨r, s', by rw [hLt i a hlt, bind_ok_iff]; exact ⟨a', s1, hb, hg⟩, hp⟩

/-- `u64_loop_fwd` with a known result value `r0` and a state-only postcondition. -/
theorem u64_loop_fwd_res {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} {fin : UInt64 → α → SolanaM β} {r0 : β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = fin i a)
    {Inv : UInt64 → α → SvmState → Prop} {Post : SvmState → Prop}
    (hStep : ∀ i a s, i < n → Inv i a s → ∃ a' s', body i a s = .ok a' s' ∧ Inv (i + 1) a' s')
    (hFin : ∀ a s, Inv n a s → ∃ s', fin n a s = .ok r0 s' ∧ Post s')
    {i : UInt64} {a : α} {s : SvmState} (hi : i ≤ n) (hI : Inv i a s) :
    ∃ s', go i a s = .ok r0 s' ∧ Post s' := by
  obtain ⟨r, s', hg, rfl, hp⟩ := u64_loop_fwd hLt hGe (Post := fun r st => r = r0 ∧ Post st) hStep
    (fun a s hI => by
      obtain ⟨s', hf, hp⟩ := hFin a s hI
      exact ⟨r0, s', hf, rfl, hp⟩) hi hI
  exact ⟨s', hg, hp⟩

/-- Forward execution of a fold loop with explicit accumulator function `next`:
    `∃ s', go i a s = .ok (out (u64Fold next i n a)) s' ∧ Inv n (u64Fold next i n a) s'`. -/
theorem u64_loop_fwd_fold {α β : Type} {n : UInt64} {go : UInt64 → α → SolanaM β}
    {body : UInt64 → α → SolanaM α} (out : α → β)
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = pure (out a))
    (next : UInt64 → α → α) {Inv : UInt64 → α → SvmState → Prop}
    (hStep : ∀ i a s, i < n → Inv i a s → ∃ s', body i a s = .ok (next i a) s' ∧ Inv (i + 1) (next i a) s')
    {i : UInt64} {a : α} {s : SvmState} (hi : i ≤ n) (hI : Inv i a s) :
    ∃ s', go i a s = .ok (out (u64Fold next i n a)) s' ∧ Inv n (u64Fold next i n a) s' := by
  have := u64_loop_fwd (go := go) (body := body) (fin := fun _ a => pure (out a)) hLt hGe
    (Inv := fun k b st => Inv k b st ∧ u64Fold next k n b = u64Fold next i n a)
    (Post := fun r st => r = out (u64Fold next i n a) ∧ Inv n (u64Fold next i n a) st)
    (fun k b st hk ⟨hI, hF⟩ => by
      obtain ⟨s1, hb, hI1⟩ := hStep k b st hk hI
      exact ⟨next k b, s1, hb, hI1, by rw [← u64Fold_lt next hk]; exact hF⟩)
    (fun b st ⟨hI, hF⟩ => by
      have hb : b = u64Fold next i n a := by
        rw [← hF, u64Fold_ge next (fun x => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp x))]
      subst hb
      exact ⟨_, st, (pure_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩, rfl, hI⟩)
    hi ⟨hI, rfl⟩
  obtain ⟨r, s', hg, rfl, hI'⟩ := this
  exact ⟨s', hg, hI'⟩

/-! ### 7. Tactic front-end -/

theorem map_ok_iff {α β : Type} (f : α → β) (m : SolanaM α) (b : β) (s s' : SvmState) :
    (f <$> m) s = .ok b s' ↔ ∃ a, m s = .ok a s' ∧ b = f a := by
  rw [← bind_pure_comp, bind_ok_iff]
  constructor
  · rintro ⟨a, s1, hm, hp⟩
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hp
    exact ⟨a, hm, rfl⟩
  · rintro ⟨a, hm, rfl⟩
    exact ⟨a, s', hm, (pure_ok_iff _ _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- Closes the two unfolding goals `hLt` / `hGe` of a tail-recursive loop `g` (by `rw` + `simp`). -/
macro "svm_loop_eqs " g:ident : tactic =>
  `(tactic| (intro _ _ h
             first
               | (rw [$g:ident]; simp [h]; done)
               | (rw [$g:ident]; simp [h, bind_assoc]; done)
               | (unfold $g:ident; simp [h, bind_assoc]; done)))

/-- Discharges index arithmetic side goals `i ≤ n`. -/
macro "svm_loop_idx" : tactic =>
  `(tactic| first | exact UInt64.zero_le | exact UInt64.le_refl _ | assumption | omega)

/-- Read-only/pure step discharger: unfolds binds and one-step `_ok_iff` lemmas. -/
macro "svm_loop_simp" : tactic =>
  `(tactic| (intros
             simp_all [bind_ok_iff, map_ok_iff, loadU64_ok_iff, storeU64_ok_iff, require_ok_iff,
               pure_ok_iff, loadU8_ok_iff, storeU8_ok_iff, loadU32_ok_iff, storeU32_ok_iff,
               MemStackOr.refl, exists_eq_left, exists_eq_left', exists_and_left,
               exists_and_right, and_assoc]))

/-- Frame step discharger: symbolically executes the newest `… = .ok …` hypothesis with
    `svm_symexec`, then closes the frame goal with `svm_frame_close`. -/
macro "svm_loop_exec" : tactic =>
  `(tactic| (intros
             have hexec__ := ‹_ = SvmStep.ok _ _›
             svm_symexec hexec__
             svm_frame_close))

/-- Default step/finish discharger for `hBody`/`hFin` goals: `simp` for read-only steps,
    `svm_symexec` + `svm_frame_close` for writing steps. -/
macro "svm_loop_step" : tactic =>
  `(tactic| first | (svm_loop_simp; done) | svm_loop_exec | (svm_loop_simp; omega))

/-- Forward step discharger: runs the step with `svm_fwd_run` (`ConstructiveAuto`). -/
macro "svm_loop_fwd_step" : tactic =>
  `(tactic| first
    | (intros; refine ⟨(), ?_⟩; svm_fwd_run; done)
    | (intros; refine ⟨_, ?_⟩; svm_fwd_run; done)
    | (intros; exact ⟨_, rfl, by first | assumption | trivial⟩))

/-- `svm_loop_frame hLt hGe`: goal `MemStackOr s s' W` with `h : go i a s = .ok r s'` in context. -/
macro "svm_loop_frame " lt:term:max ge:term:max : tactic =>
  `(tactic| (refine u64_loop_frame $lt $ge ?_ ?_ (a := ?acc) (by svm_loop_idx) (by assumption)
             all_goals try exact ()
             all_goals try svm_loop_step))

/-- `svm_loop_check hLt hGe Check`: goal `s' = s0 ∧ ∀ j, j < n → Check j s0` for `go 0 () s0`. -/
macro "svm_loop_check " lt:term:max ge:term:max chk:term:max : tactic =>
  `(tactic| (refine u64_loop_check_zero $lt $ge _ $chk ?_ ?_ (by assumption)
             all_goals try svm_loop_step))

/-- `svm_loop_inv hLt hGe Inv Post`: goal `Post r s'` with `h : go i a s = .ok r s'`; leaves `hI`. -/
macro "svm_loop_inv " lt:term:max ge:term:max inv:term:max post:term:max : tactic =>
  `(tactic| (refine u64_loop_inv $lt $ge (Inv := $inv) (Post := $post) ?_ ?_ (a := ?acc) (by svm_loop_idx) ?_
               (by assumption)
             all_goals try exact ()
             all_goals try svm_loop_step))

/-- `svm_loop_fwd hLt hGe Inv`: goal `∃ r s', go i a s = .ok r s' ∧ Post r s'`; leaves steps. -/
macro "svm_loop_fwd " lt:term:max ge:term:max inv:term:max : tactic =>
  `(tactic| first
    | (refine u64_loop_fwd_res $lt $ge (Inv := $inv) ?_ ?_ (a := ?acc) (by svm_loop_idx) ?_
       all_goals try exact ()
       all_goals try svm_loop_fwd_step
       all_goals try assumption)
    | (refine u64_loop_fwd $lt $ge (Inv := $inv) ?_ ?_ (a := ?acc) (by svm_loop_idx) ?_
       all_goals try exact ()
       all_goals try svm_loop_fwd_step
       all_goals try assumption))

/-! ### 8. Benchmarks (self-tests): validation, find/sum, stride copy, forward fill -/

namespace Bench

open LeanSVM.Verify

/-! #### Validation loop (`svm_loop_check`) -/

def checkNZ (p : Ptr) (n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    let v ← loadU64 p (i * 8)
    SolanaM.require (v != 0) 7
    checkNZ p n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem checkNZ_lt (p : Ptr) (n : UInt64) : ∀ i (_ : Unit), i < n →
    checkNZ p n i = (do let v ← loadU64 p (i * 8); SolanaM.require (v != 0) 7) >>=
      fun _ => checkNZ p n (i + 1) := by svm_loop_eqs checkNZ

theorem checkNZ_ge (p : Ptr) (n : UInt64) : ∀ i (_ : Unit), ¬ i < n → checkNZ p n i = pure () := by
  svm_loop_eqs checkNZ

theorem checkNZ_spec (p : Ptr) (n : UInt64) (s s' : SvmState) (h : checkNZ p n 0 s = .ok () s') :
    s' = s ∧ ∀ j, j < n → s.readU64 (p + j * 8) ≠ 0 := by
  svm_loop_check (checkNZ_lt p n) (checkNZ_ge p n) (fun j s => s.readU64 (p + j * 8) ≠ 0)

def sumSlots (p : Ptr) (n i acc : UInt64) : SolanaM UInt64 :=
  if _ : i < n then do
    let v ← loadU64 p (i * 8)
    sumSlots p n (i + 1) (acc + v)
  else pure acc
termination_by n.toNat - i.toNat
decreasing_by
  have h := ‹i < n›
  rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem sumSlots_lt (p : Ptr) (n : UInt64) : ∀ i (a : UInt64), i < n →
    sumSlots p n i a = (do let v ← loadU64 p (i * 8); pure (a + v)) >>=
      fun a' => sumSlots p n (i + 1) a' := by svm_loop_eqs sumSlots

theorem sumSlots_ge (p : Ptr) (n : UInt64) : ∀ i (a : UInt64), ¬ i < n →
    sumSlots p n i a = pure a := by svm_loop_eqs sumSlots

theorem sumSlots_spec (p : Ptr) (n : UInt64) (s s' : SvmState) (r : UInt64)
    (h : sumSlots p n 0 0 s = .ok r s') :
    s' = s ∧ r = u64Fold (fun j a => a + s.readU64 (p + j * 8)) 0 n 0 := by
  have := u64_loop_fold (sumSlots_lt p n) (sumSlots_ge p n) s (fun j a => a + s.readU64 (p + j * 8))
    (fun a => a) (fun _ _ => True)
    (by svm_loop_step) (by svm_loop_step) (UInt64.zero_le) h
  exact ⟨this.1, this.2.1⟩

/-! #### Early-exit find (`u64_loop_ind`) -/

def findSlot (p : Ptr) (key n i : UInt64) : SolanaM UInt64 :=
  if h : i < n then do
    let v ← loadU64 p (i * 8)
    if v == key then pure i else findSlot p key n (i + 1)
  else SolanaM.fail 9
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem findSlot_spec (p : Ptr) (key n : UInt64) (s s' : SvmState) (r : UInt64)
    (h : findSlot p key n 0 s = .ok r s') :
    s' = s ∧ r < n ∧ s.readU64 (p + r * 8) = key ∧ ∀ j, j < r → s.readU64 (p + j * 8) ≠ key := by
  refine u64_loop_ind (n := n) (go := fun i (_ : Unit) => findSlot p key n i)
    (Inv := fun i _ st => st = s ∧ ∀ j, j < i → s.readU64 (p + j * 8) ≠ key)
    (Post := fun r st => st = s ∧ r < n ∧ s.readU64 (p + r * 8) = key ∧
      ∀ j, j < r → s.readU64 (p + j * 8) ≠ key) ?_ ?_ (i := 0) (a := ()) ⟨rfl, fun j hj => ?_⟩ h
  · intro i a st r st' hn _ hg
    have hn' : ¬ i < n := fun x => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp x)
      (UInt64.le_iff_toNat_le.mp hn))
    rw [findSlot] at hg
    simp [hn'] at hg
  · intro i a st r st' hlt ⟨hst, hj⟩ hg
    subst hst
    rw [findSlot] at hg
    simp only [hlt, ↓reduceDIte] at hg
    simp only [bind_ok_iff, loadU64_ok_iff] at hg
    obtain ⟨v, s1, ⟨rfl, rfl⟩, hg⟩ := hg
    by_cases hv : (s1.readU64 (p + i * 8) == key) = true
    · simp only [hv, ↓reduceIte] at hg
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hg
      refine Or.inl ⟨rfl, hlt, by simpa using hv, hj⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hg
      refine Or.inr ⟨(), s1, ⟨rfl, fun j hj' => ?_⟩, hg⟩
      rcases Nat.lt_or_ge j.toNat i.toNat with h1 | h1
      · exact hj j (UInt64.lt_iff_toNat_lt.mpr h1)
      · have : j = i := UInt64.toNat_inj.mp (by
          have := idx_succ_toNat hlt; have := UInt64.lt_iff_toNat_lt.mp hj'; omega)
        subst this; simpa using hv
  · exact absurd hj (fun x => Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp x))

/-! #### Mutating stride copy (`u64_loop_mut_stride`) -/

def copyWords (src dst n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    let v ← loadU64 src (i * 8)
    storeU64 dst (i * 8) v
    copyWords src dst n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem copyWords_lt (src dst n : UInt64) : ∀ i (_ : Unit), i < n →
    copyWords src dst n i = (do let v ← loadU64 src (i * 8); storeU64 dst (i * 8) v) >>=
      fun _ => copyWords src dst n (i + 1) := by svm_loop_eqs copyWords

theorem copyWords_ge (src dst n : UInt64) : ∀ i (_ : Unit), ¬ i < n → copyWords src dst n i = pure () := by
  svm_loop_eqs copyWords

theorem copyWords_spec (src dst n : UInt64) (s s' : SvmState)
    (hd : dst.toNat + n.toNat * 8 ≤ 2 ^ 64) (hs : src.toNat + n.toNat * 8 ≤ 2 ^ 64)
    (hdisj : dst.toNat + n.toNat * 8 ≤ src.toNat ∨ src.toNat + n.toNat * 8 ≤ dst.toNat)
    (h : copyWords src dst n 0 s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpanNat dst (n.toNat * 8)) ∧
      ∀ j, j < n → s'.readU64 (dst + j * 8) = s.readU64 (src + j * 8) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hd' : dst.toNat + n.toNat * (8 : UInt64).toNat ≤ 2 ^ 64 := by rw [h8]; exact hd
  have hs' : src.toNat + n.toNat * (8 : UInt64).toNat ≤ 2 ^ 64 := by rw [h8]; exact hs
  -- source words are untouched by any dst-array footprint
  have srcSafe : ∀ {s1 s2 : SvmState} {j : UInt64}, j < n →
      memEqOutside s2.mem s1.mem (inSpanNat dst (n.toNat * 8)) →
      s2.readU64 (src + j * 8) = s1.readU64 (src + j * 8) := by
    intro s1 s2 j hj hm
    have ha := u64_stride_addr hs' hj
    rw [h8] at ha
    have hjn := UInt64.lt_iff_toNat_lt.mp hj
    have : j.toNat * 8 + 8 ≤ n.toNat * 8 := by omega
    refine readU64_eq_of_outside (by omega) hm (fun x hx ⟨x1, x2⟩ => ?_)
    obtain ⟨y1, y2⟩ := hx
    rw [ha] at y1 y2
    omega
  have hStable : ∀ j k (st st' : SvmState), j < k → k < n →
      st.readU64 (dst + j * 8) = st.readU64 (src + j * 8) →
      memEqOutside st'.mem st.mem (inSpanNat (dst + k * 8) (8 : UInt64).toNat) →
      st'.readU64 (dst + j * 8) = st'.readU64 (src + j * 8) := by
    intro j k st st' hjk hk hE hm
    have hj := UInt64.lt_trans hjk hk
    have haj := u64_stride_addr hd' hj
    rw [h8] at haj
    have hjn := UInt64.lt_iff_toNat_lt.mp hj
    have e1 : st'.readU64 (dst + j * 8) = st.readU64 (dst + j * 8) :=
      readU64_eq_of_outside (by omega) hm (fun x hx hxk => u64_stride_disjoint hd' hk hjk hxk hx)
    have e2 : st'.readU64 (src + j * 8) = st.readU64 (src + j * 8) := by
      have has := u64_stride_addr hs' hj
      rw [h8] at has
      refine readU64_eq_of_outside (by omega) hm (fun x hx hxk => ?_)
      have := u64_stride_span hd' hk hxk
      obtain ⟨y1, y2⟩ := hx
      obtain ⟨z1, z2⟩ := this
      simp only [h8] at z1 z2
      rw [has] at y1 y2
      have : j.toNat * 8 + 8 ≤ n.toNat * 8 := by omega
      omega
    rw [e1, e2]; exact hE
  have hBody : ∀ (i : UInt64) (a : Unit) (st : SvmState) (a' : Unit) (st' : SvmState), i < n →
      ((do let v ← loadU64 src (i * 8); storeU64 dst (i * 8) v : SolanaM Unit)) st = .ok a' st' →
      memEqOutside st'.mem st.mem (inSpanNat (dst + i * 8) (8 : UInt64).toNat) ∧
        st'.readU64 (dst + i * 8) = st'.readU64 (src + i * 8) := by
    intro i _ st _ st' hi hb
    simp only [bind_ok_iff, loadU64_ok_iff, storeU64_ok_iff] at hb
    obtain ⟨v, s1, ⟨hv, hs1⟩, hst'⟩ := hb
    subst hs1; subst hv; subst hst'
    have ha := u64_stride_addr hd' hi
    rw [h8] at ha
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hfit : (dst + i * 8).toNat + 8 ≤ 2 ^ 64 := by omega
    have hm : memEqOutside (s1.writeU64 (dst + i * 8) (s1.readU64 (src + i * 8))).mem s1.mem
        (inSpanNat (dst + i * 8) (8 : UInt64).toNat) :=
      fun x hx => mem_writeU64_outside_span s1 _ x _ hfit hx
    refine ⟨hm, ?_⟩
    rw [readU64_writeU64_same']
    have has := u64_stride_addr hs' hi
    rw [h8] at has
    refine (readU64_eq_of_outside (by omega) hm (fun x hx ⟨z1, z2⟩ => ?_)).symm
    obtain ⟨y1, y2⟩ := hx
    simp only [h8] at z1 z2
    rw [has] at y1 y2
    rw [ha] at z1 z2
    omega
  have key := u64_loop_mut_stride (copyWords_lt src dst n) (copyWords_ge src dst n) dst 8 hd'
    (fun j st => st.readU64 (dst + j * 8) = st.readU64 (src + j * 8)) hStable
    (fun i a s a' s' hi hb => hBody i a s a' s' hi hb)
    (fun a s r s' hf => ((pure_ok_iff _ _ _ _).mp hf).2) (a := ()) UInt64.zero_le h
  exact ⟨key.1, fun j hj => by
    have := key.2 j UInt64.zero_le hj
    rw [this]; exact srcSafe hj key.1⟩

/-! #### Constructive fill (`svm_loop_fwd`) -/

def fillWords (dst v n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    storeU64 dst (i * 8) v
    fillWords dst v n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem fillWords_lt (dst v n : UInt64) : ∀ i (_ : Unit), i < n →
    fillWords dst v n i = storeU64 dst (i * 8) v >>= fun _ => fillWords dst v n (i + 1) := by
  svm_loop_eqs fillWords

theorem fillWords_ge (dst v n : UInt64) : ∀ i (_ : Unit), ¬ i < n → fillWords dst v n i = pure () := by
  svm_loop_eqs fillWords

theorem fillWords_run (dst v n : UInt64) (s : SvmState) (hd : dst.toNat + n.toNat * 8 ≤ 2 ^ 64) :
    ∃ s', fillWords dst v n 0 s = .ok () s' ∧ ∀ j, j < n → s'.readU64 (dst + j * 8) = v := by
  svm_loop_fwd (fillWords_lt dst v n) (fillWords_ge dst v n)
    (fun i _ st => ∀ j, j < i → st.readU64 (dst + j * 8) = v)
  · intro i _ st hi hI
    refine ⟨(), st.writeU64 (dst + i * 8) v, (storeU64_ok_iff _ _ _ _ _ _).mpr rfl, fun j hj => ?_⟩
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hd' : dst.toNat + n.toNat * (8 : UInt64).toNat ≤ 2 ^ 64 := by rw [h8]; exact hd
    have ha := u64_stride_addr hd' hi
    rw [h8] at ha
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hjs := UInt64.lt_iff_toNat_lt.mp hj
    rw [idx_succ_toNat hi] at hjs
    rcases Nat.lt_or_ge j.toNat i.toNat with h1 | h1
    · have hj' : j < n := UInt64.lt_trans (UInt64.lt_iff_toNat_lt.mpr h1) hi
      have hb := u64_stride_addr hd' hj'
      rw [h8] at hb
      have : j.toNat * 8 + 8 ≤ i.toNat * 8 := by omega
      rw [readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega)
        (Or.inr (by simp only [h8]; omega))]
      exact hI j (UInt64.lt_iff_toNat_lt.mpr h1)
    · have : j = i := UInt64.toNat_inj.mp (by omega)
      subst this
      exact readU64_writeU64_same' _ _ _
  · exact fun j hj => absurd (UInt64.lt_iff_toNat_lt.mp hj) (Nat.not_lt_zero _)

/-! #### Writing loop: `svm_loop_frame` / `svm_loop_inv` / `svm_loop_fwd` with automatic steps -/

def tick (p n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    storeU64 p 8 i
    tick p n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem tick_lt (p n : UInt64) : ∀ i (_ : Unit), i < n →
    tick p n i = storeU64 p 8 i >>= fun _ => tick p n (i + 1) := by svm_loop_eqs tick
theorem tick_ge (p n : UInt64) : ∀ i (_ : Unit), ¬ i < n → tick p n i = pure () := by svm_loop_eqs tick

theorem tick_frame (p n : UInt64) (s s' : SvmState) (hfit : p.toNat + 16 ≤ 2 ^ 64)
    (h : tick p n 0 s = .ok () s') : MemStackOr s s' (inSpan p 16) := by
  svm_loop_frame (tick_lt p n) (tick_ge p n)

theorem tick_inv (p n : UInt64) (s s' : SvmState) (hfit : p.toNat + 16 ≤ 2 ^ 64)
    (h : tick p n 0 s = .ok () s') : MemStackOr s s' (inSpan p 16) := by
  svm_loop_inv (tick_lt p n) (tick_ge p n) (fun _ _ st => MemStackOr s st (inSpan p 16))
    (fun _ st => MemStackOr s st (inSpan p 16))

theorem tick_run (p n : UInt64) (s : SvmState) (hfit : (p + 8).toNat + 8 ≤ 2 ^ 64) :
    ∃ s', tick p n 0 s = .ok () s' ∧ True := by
  svm_loop_fwd (tick_lt p n) (tick_ge p n) (fun _ _ _ => (p + 8).toNat + 8 ≤ 2 ^ 64)


end Bench

end LeanSVM.Verify.LoopAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.LoopAuto."

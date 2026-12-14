/-
  LeanSVM.Verify.AccountFrameAuto
  Generic multi-account step frames and disjoint-region algebra (zero program-specific logic):
    1. `AccRegion` (`Ptr × UInt64`), `WallOf rs` (the bytes of a region list) and
       `DisjointSpans rs` (pairwise disjointness) with membership, sublist, permutation, append,
       `refine` (split an account into sub-regions) and `avoids`/`avoids_at` lemmas.
    2. `StepFrame W k s s'`: memory at or above `s.stackSp` outside `W` is unchanged, the stack
       descends by at most `k` bytes, and the slot is unchanged. `refl`/`trans`/`trans_same`/
       `mono`/`seq`, stack budgets (`room_after`), read preservation (`*_preserved`,
       `unchanged_at`), and bridges to `MemStackOr`, `commitTx` and `DataFrame`.
    3. `svm_symexec` integration: `StepFrame.of_symexec` packages `hframe`/`hstack`;
       `StepFrame.step_bind`/`step_run` turn `StepFrame` specifications into
       `@[svm_symexec_rule]`s.
    4. Tactics: `svm_step_compose` (chain steps into one `StepFrame`), `svm_wall_sub`
       (footprint inclusion, including `inDirtyDataSlots`), `svm_disjoint_spans`, `svm_within`.

  Strictly `[propext, Classical.choice, Quot.sound]`; no `sorry`, no heartbeat overrides.
-/
import LeanSVM.Verify.TxEnv
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.AccountFrameAuto

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame
open LeanSVM.Verify.SymExec (SymFrame WSpan)

/-! ### 1. Account regions -/

/-- The byte region `[base, base + size)` of an account or buffer. -/
abbrev AccRegion := Ptr × UInt64

namespace AccRegion

/-- The region lies above stack memory without 64-bit wrap. -/
abbrev Valid (r : AccRegion) : Prop := SpanValid r.1 r.2

/-- The two regions do not overlap. -/
abbrev Disjoint (r q : AccRegion) : Prop := spansDisjoint r.1 r.2 q.1 q.2

theorem Disjoint.symm {r q : AccRegion} (h : r.Disjoint q) : q.Disjoint r :=
  spansDisjoint_symm h

theorem Disjoint.not_mem {r q : AccRegion} {x : Ptr} (h : r.Disjoint q) (hx : inSpan q.1 q.2 x) :
    ¬ inSpan r.1 r.2 x :=
  not_inSpan_of_spansDisjoint h hx

/-- `a` lies within `r` (in exact `Nat` arithmetic). -/
abbrev Within (a r : AccRegion) : Prop :=
  r.1.toNat ≤ a.1.toNat ∧ a.1.toNat + a.2.toNat ≤ r.1.toNat + r.2.toNat

theorem Within.disjoint {a r q : AccRegion} (hw : a.Within r) (h : r.Disjoint q) : a.Disjoint q := by
  unfold Disjoint spansDisjoint at *
  omega

theorem Within.mem {a r : AccRegion} {x : Ptr} (hw : a.Within r) (hx : inSpan a.1 a.2 x) :
    inSpan r.1 r.2 x := by
  unfold inSpan at *
  omega

/-- Builders for `∀ a ∈ ws, a.Within r` (used by `svm_within`). -/
theorem within_nil (r : AccRegion) : ∀ a ∈ ([] : List AccRegion), a.Within r :=
  fun _ ha => absurd ha List.not_mem_nil

theorem within_cons (r a : AccRegion) (ws : List AccRegion) (h : a.Within r)
    (hs : ∀ b ∈ ws, b.Within r) : ∀ b ∈ a :: ws, b.Within r :=
  List.forall_mem_cons.mpr ⟨h, hs⟩

end AccRegion

/-! ### 2. Walls: the bytes of a list of regions -/

/-- `x` lies in one of the regions. -/
def WallOf : List AccRegion → Ptr → Prop
  | [], _ => False
  | r :: rs, x => inSpan r.1 r.2 x ∨ WallOf rs x

namespace WallOf

variable {r a b : AccRegion} {rs rs₁ rs₂ : List AccRegion} {x : Ptr}

@[simp] theorem nil_iff : WallOf [] x ↔ False := Iff.rfl

@[simp] theorem cons_iff : WallOf (r :: rs) x ↔ inSpan r.1 r.2 x ∨ WallOf rs x := Iff.rfl

theorem iff_exists : WallOf rs x ↔ ∃ r ∈ rs, inSpan r.1 r.2 x := by
  induction rs with
  | nil => simp
  | cons q qs ih => simp [ih]

theorem of_mem (hr : r ∈ rs) (hx : inSpan r.1 r.2 x) : WallOf rs x :=
  iff_exists.mpr ⟨r, hr, hx⟩

theorem head (hx : inSpan r.1 r.2 x) : WallOf (r :: rs) x := Or.inl hx

theorem tail (hx : WallOf rs x) : WallOf (r :: rs) x := Or.inr hx

theorem mono (hsub : ∀ q ∈ rs₁, q ∈ rs₂) (hx : WallOf rs₁ x) : WallOf rs₂ x :=
  let ⟨q, hq, hxq⟩ := iff_exists.mp hx
  of_mem (hsub q hq) hxq

theorem sublist (hs : rs₁.Sublist rs₂) (hx : WallOf rs₁ x) : WallOf rs₂ x :=
  mono (fun _ hq => hs.subset hq) hx

theorem perm (hp : rs₁.Perm rs₂) : WallOf rs₁ x ↔ WallOf rs₂ x :=
  ⟨mono fun _ hq => hp.mem_iff.mp hq, mono fun _ hq => hp.mem_iff.mpr hq⟩

theorem swap : WallOf (a :: b :: rs) x ↔ WallOf (b :: a :: rs) x :=
  perm (List.Perm.swap b a rs)

theorem append_iff : WallOf (rs₁ ++ rs₂) x ↔ WallOf rs₁ x ∨ WallOf rs₂ x := by
  induction rs₁ with
  | nil => simp
  | cons q qs ih => simp [ih, or_assoc]

theorem sub_cons {V : Ptr → Prop} (hr : ∀ y, inSpan r.1 r.2 y → V y)
    (hrs : ∀ y, WallOf rs y → V y) : ∀ y, WallOf (r :: rs) y → V y :=
  fun y h => h.elim (hr y) (hrs y)

theorem sub_cons_mem (hr : r ∈ rs₂) (hrs : ∀ y, WallOf rs y → WallOf rs₂ y) :
    ∀ y, WallOf (r :: rs) y → WallOf rs₂ y :=
  sub_cons (fun _ => of_mem hr) hrs

/-- Footprints joined by `∨` (as `svm_symexec` and `StepFrame.trans` produce them). -/
theorem sub_or {A B V : Ptr → Prop} (hA : ∀ y, A y → V y) (hB : ∀ y, B y → V y) :
    ∀ y, (A y ∨ B y) → V y :=
  fun y h => h.elim (hA y) (hB y)

/-- A span is a wrap-aware write footprint. -/
theorem wspan_of_inSpan {p n y : Ptr} (h : inSpan p n y) : WSpan p n.toNat y := by
  unfold WSpan; unfold inSpan at h
  have := p.toNat_lt; have := y.toNat_lt
  rw [show y.toNat + (2 ^ 64 - p.toNat) = (y.toNat - p.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A footprint of `n ≤ sz` bytes at the base of a valid region lies in the region. -/
theorem inSpan_of_wspan {p sz : Ptr} {n : Nat} (hv : SpanValid p sz) (hn : n ≤ sz.toNat) {y : Ptr}
    (h : WSpan p n y) : inSpan p sz y := by
  have h' := (WSpan.iff_inSpanNat (by have := hv.2; omega)).mp h
  unfold inSpanNat at h'
  exact ⟨h'.1, by omega⟩

end WallOf

/-! ### 3. Pairwise-disjoint region lists -/

/-- The regions are pairwise disjoint. -/
def DisjointSpans (rs : List AccRegion) : Prop :=
  rs.Pairwise fun a b => spansDisjoint a.1 a.2 b.1 b.2

namespace DisjointSpans

variable {r q a b : AccRegion} {rs rs₁ rs₂ : List AccRegion}

private theorem symm_rel {a b : AccRegion} (h : spansDisjoint a.1 a.2 b.1 b.2) :
    spansDisjoint b.1 b.2 a.1 a.2 :=
  spansDisjoint_symm h

theorem nil : DisjointSpans [] := List.Pairwise.nil

theorem cons_iff : DisjointSpans (r :: rs) ↔
    (∀ q ∈ rs, spansDisjoint r.1 r.2 q.1 q.2) ∧ DisjointSpans rs :=
  List.pairwise_cons

theorem cons (hd : ∀ q ∈ rs, spansDisjoint r.1 r.2 q.1 q.2) (ht : DisjointSpans rs) :
    DisjointSpans (r :: rs) :=
  cons_iff.mpr ⟨hd, ht⟩

theorem tail (h : DisjointSpans (r :: rs)) : DisjointSpans rs := (cons_iff.mp h).2

/-- Builders with explicit regions (used by `svm_disjoint_spans`). -/
theorem from_nil (r : AccRegion) : ∀ q ∈ ([] : List AccRegion), spansDisjoint r.1 r.2 q.1 q.2 :=
  fun _ hq => absurd hq List.not_mem_nil

theorem from_cons (r q : AccRegion) (qs : List AccRegion) (h₁ : spansDisjoint r.1 r.2 q.1 q.2)
    (h₂ : ∀ q' ∈ qs, spansDisjoint r.1 r.2 q'.1 q'.2) :
    ∀ q' ∈ q :: qs, spansDisjoint r.1 r.2 q'.1 q'.2 :=
  List.forall_mem_cons.mpr ⟨h₁, h₂⟩

theorem cons_of (r : AccRegion) (rs : List AccRegion) (hd : ∀ q ∈ rs, spansDisjoint r.1 r.2 q.1 q.2)
    (ht : DisjointSpans rs) : DisjointSpans (r :: rs) :=
  cons hd ht

theorem head (h : DisjointSpans (r :: rs)) (hq : q ∈ rs) : spansDisjoint r.1 r.2 q.1 q.2 :=
  (cons_iff.mp h).1 q hq

theorem sublist (h : DisjointSpans rs₂) (hs : rs₁.Sublist rs₂) : DisjointSpans rs₁ :=
  List.Pairwise.sublist hs h

theorem perm (h : DisjointSpans rs₁) (hp : rs₁.Perm rs₂) : DisjointSpans rs₂ :=
  List.Pairwise.perm h hp symm_rel

theorem swap (h : DisjointSpans (a :: b :: rs)) : DisjointSpans (b :: a :: rs) :=
  h.perm (List.Perm.swap b a rs)

theorem append_iff : DisjointSpans (rs₁ ++ rs₂) ↔ DisjointSpans rs₁ ∧ DisjointSpans rs₂ ∧
    ∀ a ∈ rs₁, ∀ b ∈ rs₂, spansDisjoint a.1 a.2 b.1 b.2 :=
  List.pairwise_append

/-- Refine the head region into pairwise-disjoint sub-regions `ws` lying within it
    (e.g. an account into its header and one array slot). -/
theorem refine {ws : List AccRegion} (h : DisjointSpans (r :: rs)) (hw : ∀ a ∈ ws, a.Within r)
    (hws : DisjointSpans ws) : DisjointSpans (ws ++ rs) :=
  append_iff.mpr ⟨hws, h.tail, fun a ha _ hb => (hw a ha).disjoint (h.head hb)⟩

/-- The disjointness of two distinct positions. -/
theorem get (h : DisjointSpans rs) {i j : Nat} (hi : i < rs.length) (hj : j < rs.length)
    (hne : i ≠ j) : spansDisjoint rs[i].1 rs[i].2 rs[j].1 rs[j].2 := by
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hp i j hi hj hlt
  · exact symm_rel (hp j i hj hi hgt)

/-- The head region avoids the wall of the others. -/
theorem avoids (h : DisjointSpans (r :: rs)) : ∀ x, inSpan r.1 r.2 x → ¬ WallOf rs x :=
  fun _ hx hw =>
    let ⟨_, hq, hxq⟩ := WallOf.iff_exists.mp hw
    not_inSpan_of_spansDisjoint (symm_rel (h.head hq)) hx hxq

/-- Region `i` avoids the wall of every other region. -/
theorem avoids_at (h : DisjointSpans rs) {i : Nat} (hi : i < rs.length) :
    ∀ x, inSpan rs[i].1 rs[i].2 x → ¬ WallOf (rs.eraseIdx i) x := by
  intro x hx hw
  obtain ⟨q, hq, hxq⟩ := WallOf.iff_exists.mp hw
  obtain ⟨j, hj, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hq
  exact not_inSpan_of_spansDisjoint (h.get hj hi hne) hx hxq

end DisjointSpans

/-! ### 4. `StepFrame`: one step (or a chain of steps) over several accounts -/

/-- Memory at or above the pre-state stack pointer and outside `W` is unchanged, the stack
    pointer descends by at most `k` bytes, and the slot is unchanged. -/
structure StepFrame (W : Ptr → Prop) (k : Nat) (s s' : SvmState) : Prop where
  mem : SymExec.MemBelowSpOr s s' W
  stack : StackStep s s' k
  slotEq : s'.slot = s.slot

namespace StepFrame

variable {W W₁ W₂ : Ptr → Prop} {k k₁ k₂ n need : Nat} {s s₁ s₂ s' : SvmState}

theorem spLe (h : StepFrame W k s s') : s'.stackSp.toNat ≤ s.stackSp.toNat := h.stack.2

theorem toSymFrame (h : StepFrame W k s s') : SymFrame W s s' := ⟨h.mem, h.spLe, h.slotEq⟩

/-- Package the two accumulators of `svm_symexec` (`hframe`, `hstack`). -/
theorem of_symexec (hframe : SymFrame W s s') (hstack : StackStep s s' k) : StepFrame W k s s' :=
  ⟨hframe.mem, hstack, hframe.slotEq⟩

theorem iff_symFrame : StepFrame W k s s' ↔ SymFrame W s s' ∧ StackStep s s' k :=
  ⟨fun h => ⟨h.toSymFrame, h.stack⟩, fun h => of_symexec h.1 h.2⟩

theorem refl (W : Ptr → Prop) (k : Nat) (s : SvmState) : StepFrame W k s s :=
  ⟨SymExec.MemBelowBoundOr.refl _ _ _, StackStep.refl s k, rfl⟩

theorem of_eq (h : s' = s) (W : Ptr → Prop) (k : Nat) : StepFrame W k s s' := h ▸ refl W k s

theorem trans (h₁ : StepFrame W₁ k₁ s s₁) (h₂ : StepFrame W₂ k₂ s₁ s₂) :
    StepFrame (fun x => W₁ x ∨ W₂ x) (k₁ + k₂) s s₂ :=
  of_symexec (h₁.toSymFrame.trans h₂.toSymFrame) (h₁.stack.trans h₂.stack)

theorem trans_same (h₁ : StepFrame W k₁ s s₁) (h₂ : StepFrame W k₂ s₁ s₂) :
    StepFrame W (k₁ + k₂) s s₂ :=
  of_symexec (h₁.toSymFrame.trans_same h₂.toSymFrame) (h₁.stack.trans h₂.stack)

theorem weaken (h : StepFrame W₁ k s s') (hW : ∀ x, W₁ x → W₂ x) : StepFrame W₂ k s s' :=
  ⟨(h.toSymFrame.weaken hW).mem, h.stack, h.slotEq⟩

theorem relax (h : StepFrame W k₁ s s') (hk : k₁ ≤ k₂) : StepFrame W k₂ s s' :=
  ⟨h.mem, ⟨Nat.le_trans (Nat.sub_le_sub_left hk _) h.stack.1, h.stack.2⟩, h.slotEq⟩

theorem mono (h : StepFrame W₁ k₁ s s') (hW : ∀ x, W₁ x → W₂ x) (hk : k₁ ≤ k₂) :
    StepFrame W₂ k₂ s s' :=
  (h.weaken hW).relax hk

/-- Footprint bytes below the pre-state stack pointer (scratch buffers) may be dropped. -/
theorem weaken_below (h : StepFrame W₁ k s s')
    (hW : ∀ x, W₁ x → x.toNat < s.stackSp.toNat ∨ W₂ x) : StepFrame W₂ k s s' :=
  of_symexec (h.toSymFrame.weaken_below hW) h.stack

/-- Composition of walls given as region lists. -/
theorem trans_wall {rs₁ rs₂ : List AccRegion} (h₁ : StepFrame (WallOf rs₁) k₁ s s₁)
    (h₂ : StepFrame (WallOf rs₂) k₂ s₁ s₂) : StepFrame (WallOf (rs₁ ++ rs₂)) (k₁ + k₂) s s₂ :=
  (h₁.trans h₂).weaken fun _ hx => WallOf.append_iff.mpr hx

/-! #### Stack budget -/

theorem room_after (hr : StackRoom s (k + need)) (h : StepFrame W k s s') : StackRoom s' need :=
  h.stack.room_after (by rw [Nat.add_comm]; exact hr)

theorem room_of_le (h : StepFrame W k s s') (hr : StackRoom s n) (hn : k + need ≤ n) :
    StackRoom s' need :=
  h.room_after (hr.mono hn)

theorem stackHi (h : StepFrame W k s s') (hr : StackRoom s n) :
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
  Nat.le_trans h.spLe hr.2

/-- Extend a run by a step whose stack room is discharged from the first state's room. -/
theorem seq (h₁ : StepFrame W k₁ s s₁) (hr : StackRoom s n) (hn : k₁ + need ≤ n)
    (f : StackRoom s₁ need → StepFrame W k₂ s₁ s₂) : StepFrame W (k₁ + k₂) s s₂ :=
  h₁.trans_same (f (h₁.room_of_le hr hn))

/-! #### Memory preservation -/

/-- Every byte of a span at or above the stack pointer and outside `W` is unchanged. -/
theorem preserves_span {p sz : UInt64} (h : StepFrame W k s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hDisj : ∀ a, inSpan p sz a → ¬ W a) : ∀ a, inSpan p sz a → s'.mem a = s.mem a :=
  fun a ha => h.mem a fun hor => hor.elim (fun hl => by unfold inSpan at ha; omega) (hDisj a ha)

theorem accMemUnchanged {p sz : UInt64} (h : StepFrame W k s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hDisj : ∀ a, inSpan p sz a → ¬ W a) : AccMemUnchanged s s' p sz :=
  fun a ha => (h.preserves_span hAbove hDisj a ha).symm

theorem readU8_preserved {p : Ptr} (h : StepFrame W k s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hDisj : ∀ a, inSpan p 1 a → ¬ W a) : s'.readU8 p = s.readU8 p :=
  (readU8_eq_of_memEqRange (h.accMemUnchanged hAbove hDisj)).symm

theorem readU16_preserved {p : Ptr} (h : StepFrame W k s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (hDisj : ∀ a, inSpan p 2 a → ¬ W a) :
    s'.readU16 p = s.readU16 p :=
  (readU16_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hDisj)).symm

theorem readU32_preserved {p : Ptr} (h : StepFrame W k s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hDisj : ∀ a, inSpan p 4 a → ¬ W a) :
    s'.readU32 p = s.readU32 p :=
  (readU32_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hDisj)).symm

theorem readU64_preserved {p : Ptr} (h : StepFrame W k s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hDisj : ∀ a, inSpan p 8 a → ¬ W a) :
    s'.readU64 p = s.readU64 p :=
  (readU64_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hDisj)).symm

theorem readI64_preserved {p : Ptr} (h : StepFrame W k s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hDisj : ∀ a, inSpan p 8 a → ¬ W a) :
    s'.readI64 p = s.readI64 p :=
  (readI64_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hDisj)).symm

theorem readPubkey_preserved {p : Ptr} (h : StepFrame W k s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hDisj : ∀ a, inSpan p 32 a → ¬ W a) :
    readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hDisj)).symm

theorem readStruct_preserved {α : Type} (codec : TypedStructCodec α) {p : Ptr}
    (h : StepFrame W k s s') (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hv : SpanValid p codec.size) (hDisj : ∀ a, inSpan p codec.size a → ¬ W a) :
    codec.read s' p = codec.read s p :=
  codec.read_local hv (h.accMemUnchanged (Nat.le_trans hHi hv.1) hDisj)

/-- A valid region outside a region-list wall that it is disjoint from is unchanged. -/
theorem region_unchanged {r : AccRegion} {ws : List AccRegion} (h : StepFrame (WallOf ws) k s s')
    (hd : DisjointSpans (r :: ws)) (hv : r.Valid) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    AccMemUnchanged s s' r.1 r.2 :=
  h.accMemUnchanged (Nat.le_trans hHi hv.1) hd.avoids

/-- Region `i` of a disjoint list is unchanged by a step confined to the other regions. -/
theorem region_unchanged_at {rs : List AccRegion} {i : Nat} (hi : i < rs.length)
    (h : StepFrame (WallOf (rs.eraseIdx i)) k s s') (hd : DisjointSpans rs) (hv : rs[i].Valid)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : AccMemUnchanged s s' rs[i].1 rs[i].2 :=
  h.accMemUnchanged (Nat.le_trans hHi hv.1) (hd.avoids_at hi)

/-- Region `i` of a disjoint list is unchanged by a step whose footprint lies in the other
    regions (`hW` is closed by `svm_wall_sub`). -/
theorem unchanged_at {rs : List AccRegion} {i : Nat} (h : StepFrame W k s s') (hd : DisjointSpans rs)
    (hi : i < rs.length) (hW : ∀ x, W x → WallOf (rs.eraseIdx i) x) (hv : rs[i].Valid)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : AccMemUnchanged s s' rs[i].1 rs[i].2 :=
  (h.weaken hW).region_unchanged_at hi hd hv hHi

theorem readStruct_of_disjoint {α : Type} (codec : TypedStructCodec α) {p : Ptr} {ws : List AccRegion}
    (h : StepFrame (WallOf ws) k s s') (hd : DisjointSpans ((p, codec.size) :: ws))
    (hv : SpanValid p codec.size) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    codec.read s' p = codec.read s p :=
  codec.read_local hv (h.region_unchanged hd hv hHi)

/-! #### Bridges to `MemStackOr` and to the account database -/

theorem to_memStackOr (h : StepFrame W k s s') (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MemStackOr s s' W :=
  h.toSymFrame.to_memStackOr hHi

theorem to_belowSp (h : StepFrame W k s s') : HandlerAuto.MemBelowSpOr s s' W :=
  fun x hx => h.mem x hx

theorem of_belowSp (hm : HandlerAuto.MemBelowSpOr s s' W) (hs : StackStep s s' k)
    (hsl : s'.slot = s.slot) : StepFrame W k s s' :=
  ⟨fun x hx => hm x hx, hs, hsl⟩

section Commit

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {m : Nat} {b : TxSlotBundle c metas signers ix progId m}

/-- A serialized pre-state starts at the top of the stack. -/
theorem sPre_stackHi : b.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _

/-- Clean accounts commit unchanged after a step that only writes dirty account data. -/
theorem to_commitTx_dirty {dirty : List Nat} {key : Pubkey}
    (h : StepFrame (b.inDirtyDataSlots dirty) k b.sPre s')
    (hNotDirty : ∀ i : Fin m, b.nonDup i = true → b.key i = key → i.val ∉ dirty)
    (hNotNew : c.accts key = none → metaIsWritable metas key = false) :
    (commitTx c metas signers s').accts key = c.accts key :=
  b.commitTx_untouched_of_memStackOr rfl
    ((h.to_memStackOr sPre_stackHi).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    hNotDirty hNotNew

/-- The full data-only commit frame (`DataFrame`) for a run from the serialized pre-state. -/
theorem to_dataFrame {dirty : List (Fin m)} (h : StepFrame (dirtyData b dirty) k b.sPre s')
    (hw : ∀ i ∈ dirty, WritableSlot b i) (hAbsent : CoversAbsentWritable b dirty) :
    DataFrame b dirty s' :=
  of_memStackOr rfl (h.to_memStackOr sPre_stackHi) hw hAbsent

end Commit

/-- The `AgaveTxEnv` form: the environment's stack budget supplies the stack bound. -/
theorem to_agave_commit {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPre : SvmState} {kEnv : Nat} {cpi : VerifyCpiHandler}
    (env : AgaveTxEnv c metas signers ix progId sPre kEnv cpi) {dirty : List (Fin metas.length)}
    (h : StepFrame (dirtyData env.slots dirty) k sPre s')
    (hw : ∀ i ∈ dirty, WritableSlot env.slots i) (hAbsent : CoversAbsentWritable env.slots dirty) :
    DataFrame env.slots dirty s' :=
  env.commit_frame (h.to_memStackOr env.hStack.2) hw hAbsent

end StepFrame

/-! ### 5. Regions inside dirty account data -/

section Dirty

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {m : Nat} (b : TxSlotBundle c metas signers ix progId m)

/-- The region of `size` bytes at offset `off` of account `i`'s data. -/
abbrev dataRegion (i : Fin m) (off size : UInt64) : AccRegion := (b.dataPtr i.val + off, size)

/-- A field of a dirty account's original data lies in the dirty data slots. -/
theorem inDirtyDataSlots_of_field {dirty : List Nat} {i : Fin m} (hi : i.val ∈ dirty)
    (hnd : b.nonDup i = true) {off size : UInt64}
    (hFit : off.toNat + size.toNat ≤ (b.acct i).data.size) :
    ∀ x, inSpan (b.dataPtr i.val + off) size x → b.inDirtyDataSlots dirty x := by
  intro x hx
  have h := TxCommitFrame.in_dirtyData (b := b) (dirty := [i]) List.mem_cons_self hnd hFit hx
  obtain ⟨j, hj, hjnd, hjx⟩ := h
  have hji : j = i := Fin.ext (List.mem_singleton.mp hj)
  subst hji
  exact ⟨j, hi, hjnd, hjx⟩

/-- A wrap-aware write of `n` bytes at the start of a dirty account's original data lies in the
    dirty data slots (`svm_wall_sub` peels `b.dataPtr i + off` to this form). -/
theorem inDirtyDataSlots_of_wspan {dirty : List Nat} {i : Fin m} (hi : i.val ∈ dirty)
    (hnd : b.nonDup i = true) {n : Nat} (hn : n ≤ (b.acct i).data.size) :
    ∀ x, WSpan (b.dataPtr i.val) n x → b.inDirtyDataSlots dirty x := by
  intro x hx
  obtain ⟨_, hnw, _⟩ := b.slot_info hnd
  have hEnd := (b.slot_spanValid hnd).1.2
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hEnd
  have hx' := (WSpan.iff_inSpanNat (by omega)).mp hx
  exact ⟨i, hi, hnd, by unfold inSpanNat at hx' ⊢; omega⟩

end Dirty


/-! ### 6. `svm_symexec` integration

`svm_symexec` accumulates `hframe : SymFrame W s sₙ` and `hstack : StackStep s sₙ k`;
`StepFrame.of_symexec hframe hstack` packages them. Conversely, a helper with a `StepFrame`
specification becomes an `@[svm_symexec_rule]` in one line with `StepFrame.step_bind`
(bind form) or `StepFrame.step_run` (direct form): the rule exposes separate `SymFrame`
and `StackStep` conjuncts, which the engine folds into its accumulators. -/

namespace StepFrame

variable {W : Ptr → Prop} {k : Nat}

/-- Bind-form eliminator for a helper `m` with a `StepFrame` specification. -/
theorem step_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (spec : ∀ {a : α} {t : SvmState}, m s = .ok a t → StepFrame W k s t)
    (h : (m >>= f) s = .ok r s') :
    ∃ a s₁, m s = .ok a s₁ ∧ SymFrame W s s₁ ∧ StackStep s s₁ k ∧ f a s₁ = .ok r s' := by
  obtain ⟨a, s₁, hm, hf⟩ := (bind_ok_iff m f r s s').mp h
  exact ⟨a, s₁, hm, (spec hm).toSymFrame, (spec hm).stack, hf⟩

/-- Direct-form eliminator (`svm_symexec` runs it through its generic `step_bind`). -/
theorem step_run {α : Type} {m : SolanaM α} {r : α} {s s' : SvmState}
    (spec : ∀ {a : α} {t : SvmState}, m s = .ok a t → StepFrame W k s t)
    (h : m s = .ok r s') : SymFrame W s s' ∧ StackStep s s' k :=
  ⟨(spec h).toSymFrame, (spec h).stack⟩

/-! #### Primitive steps -/

private theorem of_sp_eq {s s' : SvmState} (hf : SymFrame W s s') (hsp : s'.stackSp = s.stackSp) :
    StepFrame W 0 s s' :=
  of_symexec hf ⟨by rw [hsp]; exact Nat.sub_le _ _, hf.spLe⟩

theorem of_storeU8 {s s' : SvmState} {p o : UInt64} {v : UInt8} (h : storeU8 p o v s = .ok () s') :
    StepFrame (WSpan (p + o) 1) 0 s s' :=
  of_sp_eq (SymFrame.of_storeU8 h) (by rw [(storeU8_ok_iff p o v () s s').mp h]; rfl)

theorem of_storeU16 {s s' : SvmState} {p o : UInt64} {v : UInt16} (h : storeU16 p o v s = .ok () s') :
    StepFrame (WSpan (p + o) 2) 0 s s' :=
  of_sp_eq (SymFrame.of_storeU16 h) (by rw [(storeU16_ok_iff p o v () s s').mp h]; rfl)

theorem of_storeU32 {s s' : SvmState} {p o : UInt64} {v : UInt32} (h : storeU32 p o v s = .ok () s') :
    StepFrame (WSpan (p + o) 4) 0 s s' :=
  of_sp_eq (SymFrame.of_storeU32 h) (by rw [(storeU32_ok_iff p o v () s s').mp h]; rfl)

theorem of_storeU64 {s s' : SvmState} {p o v : UInt64} (h : storeU64 p o v s = .ok () s') :
    StepFrame (WSpan (p + o) 8) 0 s s' :=
  of_sp_eq (SymFrame.of_storeU64 h) (by rw [(storeU64_ok_iff p o v () s s').mp h]; rfl)

theorem of_storePubkeyAt {s s' : SvmState} {p o : UInt64} {key : Pubkey}
    (h : storePubkeyAt p o key s = .ok () s') : StepFrame (WSpan (p + o) 32) 0 s s' :=
  of_sp_eq (SymFrame.of_storePubkeyAt h) (by rw [(storePubkeyAt_ok_iff p o key s s').mp h]; rfl)

theorem of_addU64AtErr {s s' : SvmState} {p o d err r : UInt64}
    (h : addU64AtErr p o d err s = .ok r s') : StepFrame (WSpan (p + o) 8) 0 s s' :=
  of_sp_eq (SymFrame.of_addU64AtErr h)
    (by rw [((addU64AtErr_ok_iff p o d err r s s').mp h).2.2.2]; rfl)

theorem of_subU64At {s s' : SvmState} {p o d err r : UInt64}
    (h : subU64At p o d err s = .ok r s') : StepFrame (WSpan (p + o) 8) 0 s s' :=
  of_sp_eq (SymFrame.of_subU64AtErr h)
    (by rw [((subU64At_ok_iff p o d err r s s').mp h).2.2.2]; rfl)

/-- `stackAlloc` spends exactly its aligned size and writes nothing. -/
theorem of_stackAlloc {s s' : SvmState} {size p : UInt64}
    (hRoom : ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤ s.stackSp.toNat)
    (h : stackAlloc size s = .ok p s') :
    StepFrame W ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat s s' := by
  have hf := (SymFrame.of_stackAlloc hRoom h).weaken (V := W) fun _ hx => hx.elim
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff size p s s').mp h
  exact of_symexec hf ⟨by dsimp only; rw [u64_sub_toNat_noWrap hRoom]; exact Nat.le_refl _, hf.spLe⟩

/-- `Math.mulDiv64` uses at most 8 bytes of scratch stack and writes nothing above it. -/
theorem of_mulDiv64 {s s' : SvmState} {a b d q : UInt64} (hRoom : 8 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64 a b d s = .ok q s') : StepFrame W 8 s s' := by
  have hf := (SymFrame.of_mulDiv64 hRoom h).weaken (V := W) fun _ hx => hx.elim
  obtain ⟨_, _, hsp, _⟩ := Math.mulDiv64_ok_spec a b d q s s' hRoom h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine of_symexec hf ?_
  rcases hsp with hsp | hsp <;> refine ⟨?_, ?_⟩ <;> rw [hsp] <;>
    (try rw [u64_sub_toNat_noWrap (by rw [h8]; exact hRoom), h8]) <;> omega

theorem of_pureM {α : Type} {m : SolanaM α} {a : α} {s s' : SvmState} (hp : PureM m)
    (h : m s = .ok a s') (W : Ptr → Prop) (k : Nat) : StepFrame W k s s' :=
  of_eq (hp s a s' h) W k

/-- A write of `w` bytes at `p + off` inside a valid region lies in the region's wall. -/
theorem to_region {s s' : SvmState} {p off sz : UInt64} {w : Nat}
    (h : StepFrame (WSpan (p + off) w) k s s') (hv : SpanValid p sz)
    (hfit : off.toNat + w ≤ sz.toNat) : StepFrame (WallOf [(p, sz)]) k s s' :=
  h.weaken fun x hx => by
    have ⟨hadd, hnw, _⟩ := hv.field_noWrap hfit
    have hx' := (WSpan.iff_inSpanNat hnw).mp hx
    unfold inSpanNat at hx'
    exact Or.inl (show inSpan p sz x from ⟨by omega, by omega⟩)

end StepFrame

/-! ### 7. Tactics -/

open Lean Elab Tactic in
/-- Close an arithmetic span goal (`inSpan`, `WSpan`, `spansDisjoint`, `SpanValid`, …) with the
    `svm_symexec` arithmetic closer. -/
elab "svm_frame_arith" : tactic => do
  let g ← getMainGoal
  unless ← SymExec.Engine.arithClose g do throwError "svm_frame_arith: cannot close the goal"

namespace Compose

open Lean Meta Elab Tactic

/-- A local proof of `StepFrame W k src dst`. -/
structure Link where
  pf : Expr
  W : Expr
  k : Expr
  src : Expr
  dst : Expr
  deriving Inhabited

private def linkOf? (pf ty : Expr) : Option Link :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``StepFrame 4 then
    some ⟨pf, ty.getArg! 0, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3⟩
  else none

/-- Local `StepFrame` hypotheses, and `SymFrame`/`StackStep` pairs with the same endpoints
    (the accumulators of `svm_symexec`). -/
def localLinks : MetaM (Array Link) := do
  let mut links := #[]
  let mut frames : Array (Expr × Expr) := #[]
  let mut stacks : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if let some l := linkOf? d.toExpr ty then links := links.push l
    else if ty.isAppOfArity ``SymFrame 3 then frames := frames.push (d.toExpr, ty)
    else if ty.isAppOfArity ``StackStep 3 then stacks := stacks.push (d.toExpr, ty)
  for (f, ft) in frames do
    for (st, stt) in stacks do
      let (W, a, b, k) := (ft.getArg! 0, ft.getArg! 1, ft.getArg! 2, stt.getArg! 2)
      if a == stt.getArg! 0 && b == stt.getArg! 1 then
        links := links.push ⟨mkAppN (mkConst ``StepFrame.of_symexec) #[W, k, a, b, f, st], W, k, a, b⟩
  return links

def linkOfTerm (e : Expr) : MetaM Link := do
  let some l := linkOf? e (← instantiateMVars (← inferType e))
    | throwError "svm_step_compose: expected a `StepFrame` proof, got{indentExpr (← inferType e)}"
  return l

/-- An explicit chain must be contiguous (and start at `src?`, end at `dst?` when given). -/
def checkChain (chain : Array Link) (src? dst? : Option Expr := none) : MetaM Unit := do
  let some first := chain[0]? | throwError "svm_step_compose: empty chain"
  if let some src := src? then
    unless first.src == src do
      throwError "svm_step_compose: the chain starts at{indentExpr first.src}\nnot at{indentExpr src}"
  for i in [1:chain.size] do
    unless chain[i - 1]!.dst == chain[i]!.src do
      throwError "svm_step_compose: step {i + 1} starts at{indentExpr chain[i]!.src}\n\
        but step {i} ends at{indentExpr chain[i - 1]!.dst}"
  if let some dst := dst? then
    unless chain.back!.dst == dst do
      throwError "svm_step_compose: the chain ends at{indentExpr chain.back!.dst}\nnot at{indentExpr dst}"

/-- A chain of unused links from `cur` to `tgt`, by depth-first search. -/
partial def path (links : Array Link) (cur tgt : Expr) (used : Array Nat) : Option (Array Nat) :=
  Id.run do
    if cur == tgt then return some used
    for i in [:links.size] do
      if used.contains i then continue
      if links[i]!.src == cur then
        if let some p := path links links[i]!.dst tgt (used.push i) then return some p
    return none

/-- The chain obtained by greedily following unused links from `cur`. -/
partial def chainFrom (links : Array Link) (cur : Expr) (used : Array Nat) : Array Nat :=
  match (List.range links.size).find? (fun i => !used.contains i && links[i]!.src == cur) with
  | some i => chainFrom links links[i]!.dst (used.push i)
  | none => used

/-- The elements of a list literal (up to `whnf`, so `rs.eraseIdx 2` is a literal). -/
partial def listLit? (e : Expr) : MetaM (Option (Array Expr)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some #[]
  if e.isAppOfArity ``List.cons 3 then
    let some rest ← listLit? (e.getArg! 2) | return none
    return some (#[e.getArg! 1] ++ rest)
  return none

/-- The two components of a region, reducing `(p, n).1` to `p`. -/
def parts (r : Expr) : MetaM (Expr × Expr) := do
  let r ← whnfR r
  if r.isAppOfArity ``Prod.mk 4 then return (r.getArg! 2, r.getArg! 3)
  return (← mkAppM ``Prod.fst #[r], ← mkAppM ``Prod.snd #[r])

/-- A proof of `r ∈ l` for a list `l` that contains `r` syntactically. -/
partial def memProof? (r l : Expr) : MetaM (Option Expr) := do
  let l ← whnf l
  unless l.isAppOfArity ``List.cons 3 do return none
  let (hd, tl) := (l.getArg! 1, l.getArg! 2)
  if hd == r then return some (← mkAppOptM ``List.mem_cons_self #[none, r, tl])
  let some pf ← memProof? r tl | return none
  return some (← mkAppM ``List.mem_cons_of_mem #[hd, pf])

private def lam1 (body : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``UInt64) fun x => do mkLambdaFVars #[x] (← body x)

/-- A syntactic proof of `∀ x, W x → V x`: equal footprints, `False`, `∨` of sub-footprints,
    or `WallOf` lists whose members all occur in `V`'s list. -/
partial def subProof? (W V : Expr) : MetaM (Option Expr) := do
  let W := (← instantiateMVars W).eta
  let V := (← instantiateMVars V).eta
  if W == V then
    return some (← withLocalDeclD `x (mkConst ``UInt64) fun x => do
      withLocalDeclD `hx (W.beta #[x]).headBeta fun hx => mkLambdaFVars #[x, hx] hx)
  if let .lam n ty b bi := W.consumeMData then
    let b := b.consumeMData
    if b.isConstOf ``False then
      return some (← withLocalDeclD `x (mkConst ``UInt64) fun x => do
        withLocalDeclD `hx (mkConst ``False) fun hx => do
          mkLambdaFVars #[x, hx] (← mkFalseElim (V.beta #[x]).headBeta hx))
    if b.isAppOfArity ``Or 2 then
      let A := Expr.lam n ty (b.getArg! 0) bi
      let B := Expr.lam n ty (b.getArg! 1) bi
      let some hA ← subProof? A V | return none
      let some hB ← subProof? B V | return none
      return some (mkAppN (mkConst ``WallOf.sub_or) #[A, B, V, hA, hB])
  unless W.isAppOfArity ``WallOf 1 && V.isAppOfArity ``WallOf 1 do return none
  let rs ← whnf (W.getArg! 0)
  if rs.isAppOfArity ``List.nil 1 then
    return some (← withLocalDeclD `x (mkConst ``Ptr) fun x =>
      withLocalDeclD `hx (mkApp W x) fun hx => do
        mkLambdaFVars #[x, hx] (← mkFalseElim (V.beta #[x]).headBeta hx))
  unless rs.isAppOfArity ``List.cons 3 do return none
  let (r, rest) := (rs.getArg! 1, rs.getArg! 2)
  let some hr ← memProof? r (V.getArg! 0) | return none
  let some hrest ← subProof? (mkApp (mkConst ``WallOf) rest) V | return none
  return some (mkAppN (mkConst ``WallOf.sub_cons_mem) #[r, rest, V.getArg! 0, hr, hrest])

/-- Run `tac` on a fresh goal of type `ty`; return the proof, or defer the goal. -/
def solveOrDefer (ty : Expr) (tac : TSyntax `tactic) : TacticM (Expr × List MVarId) := do
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let saved ← saveState
  try
    let gs ← Tactic.run m.mvarId! (evalTactic tac)
    if gs.isEmpty then return (← instantiateMVars m, [])
    saved.restore
  catch _ => saved.restore
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  return (m, [m.mvarId!])

/-- Close `ty` with `tac`, or fail without side effects. -/
def solve? (ty : Expr) (tac : TSyntax `tactic) : TacticM (Option Expr) := do
  let (pf, gs) ← solveOrDefer ty tac
  if gs.isEmpty then return some pf
  return none

/-- A local proof of `ty` (syntactic match). -/
def findLocal? (ty : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).consumeMData == ty then return some d.toExpr
  return none

/-- An atomic footprint `x ↦ WSpan e w x` or `x ↦ inSpan e n x`, as `(e, width, toWSpan)` where
    `toWSpan x hx : WSpan e width x`. -/
def atomWSpan? (A : Expr) : MetaM (Option (Expr × Expr × (Expr → Expr → Expr))) := do
  let A := A.eta
  let body ← match A.consumeMData with
    | .lam _ _ b _ => pure b.consumeMData
    | e => pure (mkApp e (.bvar 0))
  if body.isAppOfArity ``WSpan 3 && body.appArg! == .bvar 0 then
    let (e, w) := (body.getArg! 0, body.getArg! 1)
    if e.hasLooseBVars || w.hasLooseBVars then return none
    return some (e, w, fun _ hx => hx)
  if body.isAppOfArity ``inSpan 3 && body.appArg! == .bvar 0 then
    let (e, n) := (body.getArg! 0, body.getArg! 1)
    if e.hasLooseBVars || n.hasLooseBVars then return none
    return some (e, mkApp (mkConst ``UInt64.toNat) n,
      fun x hx => mkAppN (mkConst ``WallOf.wspan_of_inSpan) #[e, n, x, hx])
  return none

/-- Peel `e = ((p + c₁) + …) + cₙ` down to `p` with `WSpan.of_shift`; returns the width, the
    proof transformer and the number of peeled offsets. -/
partial def peel (e p w : Expr) (pf : Expr → Expr → Expr) (depth : Nat := 0) :
    Option (Expr × (Expr → Expr → Expr) × Nat) :=
  if e == p then some (w, pf, depth) else
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let (a, c) := (e.getArg! 4, e.getArg! 5)
    let w' := mkNatAdd (mkApp (mkConst ``UInt64.toNat) c) w
    peel a p w' (fun x hx => mkAppN (mkConst ``SymExec.WSpan.of_shift) #[a, c, x, w, pf x hx])
      (depth + 1)
  else none

/-- `c.toNat = n` for every closed `UInt64.toNat c` in `e` (named offsets and sizes). -/
partial def constFacts (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e := e.consumeMData
  let acc ← match e with
    | .app f a => do constFacts a (← constFacts f acc)
    | .lam _ d b _ | .forallE _ d b _ => do constFacts b (← constFacts d acc)
    | _ => pure acc
  unless e.isAppOfArity ``UInt64.toNat 1 && !e.hasFVar && !e.hasMVar && !e.hasLooseBVars do
    return acc
  let a := e.appArg!
  if a.isAppOf ``OfNat.ofNat then return acc
  let v ← try whnfD e catch _ => pure e
  let some n := v.rawNatLit? <|> v.nat? | return acc
  let pf ← mkEqRefl (mkNatLit n)
  let ty ← mkEq e (mkNatLit n)
  if ← acc.anyM (fun h => do return (← inferType h) == ty) then return acc
  return acc.push (← mkExpectedTypeHint pf ty)

/-- `decide`, else `omega` with the values of the closed offsets in `ty` and in the local
    arithmetic facts. -/
def cheapNat? (ty : Expr) : TacticM (Option Expr) := do
  if !ty.hasFVar then
    if let some pf ← solve? ty (← `(tactic| decide)) then return some pf
  let mut facts ← constFacts ty
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 ||
        (t.isAppOfArity ``Eq 3 && (t.getArg! 0).isConstOf ``Nat) then
      facts ← constFacts t facts
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let hs ← facts.mapM fun f => do
    return ({ userName := `hval, type := ← inferType f, value := f } : Hypothesis)
  let (_, g) ← m.mvarId!.assertHypotheses hs
  let saved ← saveState
  try
    let gs ← Tactic.run g (evalTactic (← `(tactic| omega)))
    if gs.isEmpty then return some (← instantiateMVars m)
  catch _ => pure ()
  saved.restore
  return none

/-- Close a numeric side condition cheaply, else with the `svm_symexec` arithmetic. -/
def closeNat? (ty : Expr) : TacticM (Option Expr) := do
  if let some pf ← cheapNat? ty then return some pf
  solve? ty (← `(tactic| svm_frame_arith))

/-- `∀ x, A x → WallOf rs x` for an atom `A` whose address peels to the base of a region
    `(p, sz) ∈ rs` with a local `SpanValid p sz`. Shallowest peels are tried first. -/
def atomInWall? (A rs : Expr) : TacticM (Option Expr) := do
  let some (e, w, toW) ← atomWSpan? A | return none
  let some regions ← listLit? rs | return none
  let e ← zetaReduce e
  let mut cands := #[]
  for q in regions do
    let (p, sz) ← parts q
    let some (n, peeled, depth) := peel e (← zetaReduce p) w toW | continue
    let some hv ← findLocal? (mkAppN (mkConst ``SpanValid) #[p, sz]) | continue
    cands := cands.push (q, p, sz, n, peeled, depth, hv)
  cands := cands.qsort fun a b => a.2.2.2.2.2.1 < b.2.2.2.2.2.1
  let build (q p sz n hv hn : Expr) (peeled : Expr → Expr → Expr) : TacticM (Option Expr) := do
    let some hq ← memProof? q rs | return none
    return some (← withLocalDeclD `x (mkConst ``UInt64) fun x => do
      withLocalDeclD `hx (A.beta #[x]).headBeta fun hx => do
        let hin := mkAppN (mkConst ``WallOf.inSpan_of_wspan) #[p, sz, n, hv, hn, x, peeled x hx]
        mkLambdaFVars #[x, hx] (mkAppN (mkConst ``WallOf.of_mem) #[q, rs, x, hq, hin]))
  for (q, p, sz, n, peeled, _, hv) in cands do
    let ty ← mkAppM ``LE.le #[n, mkApp (mkConst ``UInt64.toNat) sz]
    if let some hn ← cheapNat? ty then return ← build q p sz n hv hn peeled
  if let some (q, p, sz, n, peeled, _, hv) := cands[0]? then
    let ty ← mkAppM ``LE.le #[n, mkApp (mkConst ``UInt64.toNat) sz]
    if let some hn ← solve? ty (← `(tactic| svm_frame_arith)) then return ← build q p sz n hv hn peeled
  return none

/-- The innermost `TxSlotBundle.dataPtr b j` of `((b.dataPtr j + c₁) + …) + cₙ`. -/
partial def dataBase? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``TxSlotBundle.dataPtr 8 then some e
  else if e.isAppOfArity ``HAdd.hAdd 6 then dataBase? (e.getArg! 4) else none

/-- `∀ x, A x → b.inDirtyDataSlots dirty x` (or `dirtyData b dirty`) for an atom whose address
    peels to `b.dataPtr i.val`; the membership, `nonDup` and size side conditions are closed by
    `decide`/`simp`, a local hypothesis, or the arithmetic closers. -/
def atomInDirty? (A V : Expr) : TacticM (Option Expr) := do
  let some (e, w, toW) ← atomWSpan? A | return none
  let target ← withLocalDeclD `x (mkConst ``UInt64) fun x => do
    let body ← whnfR (V.beta #[x]).headBeta
    if body.isAppOfArity ``TxSlotBundle.inDirtyDataSlots 9 && body.appArg! == x then
      return some (body.getArg! 6, body.getArg! 7)
    return none
  let some (b, dirty) := target | return none
  let e ← zetaReduce e
  let some dp := dataBase? e | return none
  unless dp.getArg! 6 == b do return none
  let j := dp.getArg! 7
  let i ← if j.isAppOfArity ``Fin.val 2 then pure (j.getArg! 1) else do
    -- a literal slot index (`svm_symexec` normalizes `(⟨1, _⟩ : Fin n).val` to `1`)
    let k := dp.getArg! 5
    let some hj ← solve? (← mkAppM ``LT.lt #[j, k]) (← `(tactic| decide)) | return none
    mkAppOptM ``Fin.mk #[k, j, hj]
  let some (n, peeled, _) := peel e dp w toW | return none
  let hiTy ← mkAppM ``Membership.mem #[dirty, ← mkAppM ``Fin.val #[i]]
  let some hi ← solve? hiTy (← `(tactic| first | decide | simp | assumption)) | return none
  let hndTy ← mkEq (← mkAppM ``TxSlotBundle.nonDup #[b, i]) (mkConst ``Bool.true)
  let some hnd ← solve? hndTy (← `(tactic| first | assumption | rfl | simp [*])) | return none
  let acct ← mkAppM ``TxSlotBundle.acct #[b, i]
  let size ← mkAppM ``ByteArray.size #[← mkAppM ``ChainAcct.data #[acct]]
  let some hn ← closeNat? (← mkAppM ``LE.le #[n, size]) | return none
  let lem ← mkAppM ``inDirtyDataSlots_of_wspan #[b, hi, hnd, hn]
  return some (← withLocalDeclD `x (mkConst ``UInt64) fun x => do
    withLocalDeclD `hx (A.beta #[x]).headBeta fun hx => do
      mkLambdaFVars #[x, hx] (← mkAppM' lem #[x, peeled x hx]))

/-- `∀ x, W x → V x`: syntactically, by splitting `∨`/`WallOf` into atoms placed in `V`'s
    regions, else by unfolding the spans and `svm_frame_arith` (or deferred to the user). -/
partial def wallSub (W V : Expr) : TacticM (Expr × List MVarId) := do
  let W := (← instantiateMVars W).eta
  let V := (← instantiateMVars V).eta
  if let some pf ← subProof? W V then return (pf, [])
  if let .lam n ty b bi := W.consumeMData then
    if b.consumeMData.isAppOfArity ``Or 2 then
      let b := b.consumeMData
      let A := Expr.lam n ty (b.getArg! 0) bi
      let B := Expr.lam n ty (b.getArg! 1) bi
      let (hA, gA) ← wallSub A V
      let (hB, gB) ← wallSub B V
      return (mkAppN (mkConst ``WallOf.sub_or) #[A, B, V, hA, hB], gA ++ gB)
  if W.isAppOfArity ``WallOf 1 && V.isAppOfArity ``WallOf 1 then
    let rs ← whnf (W.getArg! 0)
    if rs.isAppOfArity ``List.cons 3 then
      let (r, rest) := (rs.getArg! 1, rs.getArg! 2)
      let (p, n) ← parts r
      let A ← lam1 fun x => pure (mkAppN (mkConst ``inSpan) #[p, n, x])
      let (hA, gA) ← wallSub A V
      let (hB, gB) ← wallSub (mkApp (mkConst ``WallOf) rest) V
      return (mkAppN (mkConst ``WallOf.sub_cons) #[r, rest, V, hA, hB], gA ++ gB)
  if V.isAppOfArity ``WallOf 1 then
    if let some pf ← atomInWall? W (V.getArg! 0) then return (pf, [])
  if let some pf ← atomInDirty? W V then return (pf, [])
  let ty ← withLocalDeclD `x (mkConst ``UInt64) fun x => do
    mkForallFVars #[x] (← mkArrow (W.beta #[x]).headBeta (V.beta #[x]).headBeta)
  solveOrDefer ty (← `(tactic| (
    intro x hx
    try simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx ⊢
    svm_frame_arith)))

/-- `k ≤ kg`: definitionally, else by `omega`. -/
def budget (k kg : Expr) : TacticM (Option (Expr × List MVarId)) := do
  if ← isDefEq k kg then return none
  let (pf, gs) ← solveOrDefer (← mkAppM ``LE.le #[k, kg]) (← `(tactic| omega))
  return some (pf, gs)

/-- Compose a chain of links into a proof of `StepFrame Wg kg src _`. -/
def composeInto (chain : Array Link) (Wg kg src : Expr) : TacticM (Expr × List MVarId) := do
  let mut goals : List MVarId := []
  let mut acc? : Option (Expr × Expr) := none
  for l in chain do
    let pf ← if l.W == Wg then pure l.pf else do
      let (sub, gs) ← wallSub l.W Wg
      goals := goals ++ gs
      pure (mkAppN (mkConst ``StepFrame.weaken) #[l.W, Wg, l.k, l.src, l.dst, l.pf, sub])
    acc? := some <| match acc? with
      | none => (pf, l.k)
      | some (a, ka) =>
        (mkAppN (mkConst ``StepFrame.trans_same) #[Wg, ka, l.k, src, l.src, l.dst, a, pf],
          mkNatAdd ka l.k)
  let dst := (chain.back?.map (·.dst)).getD src
  let (pf, k) := acc?.getD (mkAppN (mkConst ``StepFrame.refl) #[Wg, kg, src], kg)
  let some (hk, gs) ← budget k kg | return (pf, goals)
  return (mkAppN (mkConst ``StepFrame.relax) #[Wg, k, kg, src, dst, pf, hk], goals ++ gs)

/-- Compose a chain into its union footprint and total stack budget. -/
def composeUnion (chain : Array Link) : MetaM Expr := do
  let some first := chain[0]? | throwError "svm_step_compose: no `StepFrame` chain in context"
  let allSame := chain.all (·.W == first.W)
  let allWall := chain.all (·.W.isAppOfArity ``WallOf 1)
  let mut acc := first.pf
  let mut k := first.k
  let mut W := first.W
  for l in chain[1:] do
    if allSame then
      acc := mkAppN (mkConst ``StepFrame.trans_same) #[W, k, l.k, first.src, l.src, l.dst, acc, l.pf]
    else if allWall then
      let rs := W.getArg! 0
      acc := mkAppN (mkConst ``StepFrame.trans_wall)
        #[k, l.k, first.src, l.src, l.dst, rs, l.W.getArg! 0, acc, l.pf]
      W := mkApp (mkConst ``WallOf) (← mkAppM ``HAppend.hAppend #[rs, l.W.getArg! 0])
    else
      acc := mkAppN (mkConst ``StepFrame.trans) #[W, l.W, k, l.k, first.src, l.src, l.dst, acc, l.pf]
      let W' := W
      W ← lam1 fun x => pure (mkOr (W'.beta #[x]).headBeta (l.W.beta #[x]).headBeta)
    k := mkNatAdd k l.k
  let last := (chain.back?.map (·.dst)).getD first.src
  -- flatten list literals (`[a] ++ [b]` ↦ `[a, b]`)
  if allWall && !allSame then
    if let some elems ← listLit? (W.getArg! 0) then
      W := mkApp (mkConst ``WallOf) (← mkListLit (mkConst ``AccRegion) elems.toList)
  mkExpectedTypeHint acc (mkAppN (mkConst ``StepFrame) #[W, k, first.src, last])

/-- A local hypothesis `spansDisjoint a la b lb` (in either order), else arithmetic. -/
def pairProof (a la b lb : Expr) : TacticM (Expr × List MVarId) := do
  let want := mkAppN (mkConst ``spansDisjoint) #[a, la, b, lb]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOfArity ``spansDisjoint 4 do continue
    if t == want then return (d.toExpr, [])
    if t == mkAppN (mkConst ``spansDisjoint) #[b, lb, a, la] then
      return (mkAppN (mkConst ``spansDisjoint_symm) #[b, lb, a, la, d.toExpr], [])
  let nat (e : Expr) := mkApp (mkConst ``UInt64.toNat) e
  let unfolded := mkOr (← mkAppM ``LE.le #[mkNatAdd (nat a) (nat la), nat b])
    (← mkAppM ``LE.le #[mkNatAdd (nat b) (nat lb), nat a])
  if let some pf ← cheapNat? unfolded then return (← mkExpectedTypeHint pf want, [])
  solveOrDefer want (← `(tactic| svm_frame_arith))

/-- A proof of `DisjointSpans rs` for a list literal `rs`. -/
partial def disjointProof (rs : Expr) : TacticM (Expr × List MVarId) := do
  let rs ← whnf rs
  if rs.isAppOfArity ``List.nil 1 then return (mkConst ``DisjointSpans.nil, [])
  unless rs.isAppOfArity ``List.cons 3 do
    throwError "svm_disjoint_spans: expected a list literal, got{indentExpr rs}"
  let (r, rest) := (rs.getArg! 1, rs.getArg! 2)
  let (a, la) ← parts r
  let some qs ← listLit? rest | throwError "svm_disjoint_spans: expected a list literal"
  let mut goals := []
  let mut hd := mkApp (mkConst ``DisjointSpans.from_nil) r
  let mut tl := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``AccRegion)
  for q in qs.reverse do
    let (b, lb) ← parts q
    let (h, gs) ← pairProof a la b lb
    goals := goals ++ gs
    hd := mkAppN (mkConst ``DisjointSpans.from_cons) #[r, q, tl, h, hd]
    tl := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``AccRegion) q tl
  let (ht, gs) ← disjointProof rest
  return (mkAppN (mkConst ``DisjointSpans.cons_of) #[r, tl, hd, ht], goals ++ gs)

/-- A proof of `∀ a ∈ ws, a.Within r` for a list literal `ws`. -/
def withinProof (ws r : Expr) : TacticM (Expr × List MVarId) := do
  let some elems ← listLit? ws | throwError "svm_within: expected a list literal"
  let (p, n) ← parts r
  let nat (e : Expr) := mkApp (mkConst ``UInt64.toNat) e
  let mut pf := mkApp (mkConst ``AccRegion.within_nil) r
  let mut tl := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``AccRegion)
  let mut goals := []
  for a in elems.reverse do
    let (q, m) ← parts a
    let ty := mkAnd (← mkAppM ``LE.le #[nat p, nat q])
      (← mkAppM ``LE.le #[mkNatAdd (nat q) (nat m), mkNatAdd (nat p) (nat n)])
    let (h, gs) ← match ← closeNat? ty with
      | some h => pure (h, [])
      | none => solveOrDefer ty (← `(tactic| skip))
    goals := goals ++ gs
    pf := mkAppN (mkConst ``AccRegion.within_cons) #[r, a, tl, h, pf]
    tl := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``AccRegion) a tl
  return (pf, goals)

end Compose

open Lean Elab Tactic Compose in
/-- Chain sequential `StepFrame` steps (and `svm_symexec`'s `hframe`/`hstack` pairs).

* `svm_step_compose`: close `StepFrame W k s t` from local steps `s → … → t`, lifting each step's
  footprint into `W` (syntactically for `WallOf` lists, else by `svm_frame_arith`) and bounding
  the stack budget by `omega`;
* `svm_step_compose [h₁, …, hₙ]`: the same with an explicit chain;
* `svm_step_compose [h₁, …, hₙ] => h` / `svm_step_compose => h`: add the composite step `h` with
  the union footprint (concatenated `WallOf` lists) and the summed budget. -/
syntax (name := svmStepCompose) "svm_step_compose" (" [" term,* "]")? (" => " ident)? : tactic

open Lean Meta Elab Tactic Compose in
elab_rules : tactic
  | `(tactic| svm_step_compose $[[$hs,*]]? $[=> $n]?) => withMainContext do
    let explicit ← match hs with
      | some hs => some <$> hs.getElems.mapM fun h => do linkOfTerm (← elabTerm h none)
      | none => pure none
    match n with
    | some n =>
      let chain ← match explicit with
        | some c => do checkChain c; pure c
        | none =>
          let links ← localLinks
          let starts := links.filter fun l => !links.any (·.dst == l.src)
          let some st := starts[0]? <|> links[0]? |
            throwError "svm_step_compose: no `StepFrame` in context"
          pure ((chainFrom links st.src #[]).map (links[·]!))
      let pf ← composeUnion chain
      let g ← (← getMainGoal).assert n.getId (← inferType pf) pf
      let (_, g) ← g.intro1P
      replaceMainGoal [g]
    | none =>
      let g ← getMainGoal
      let tgt := (← instantiateMVars (← g.getType)).consumeMData
      unless tgt.isAppOfArity ``StepFrame 4 do
        throwError "svm_step_compose: the goal is not a `StepFrame`; use `=> h`"
      let (Wg, kg, src, dst) := (tgt.getArg! 0, tgt.getArg! 1, tgt.getArg! 2, tgt.getArg! 3)
      let chain ← match explicit with
        | some c => do checkChain c src dst; pure c
        | none =>
          let links ← localLinks
          let some p := path links src dst #[] |
            throwError "svm_step_compose: no chain of local steps from{indentExpr src}\nto{indentExpr dst}"
          pure (p.map (links[·]!))
      let (pf, gs) ← composeInto chain Wg kg src
      g.assign pf
      replaceMainGoal gs

open Lean Meta Elab Tactic Compose in
/-- Close `∀ x, W x → V x` between footprints: `WallOf` sublists, `∨`-joins and `False`
    syntactically, anything else by unfolding the spans and `svm_frame_arith`. -/
elab "svm_wall_sub" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let .forallE _ _ (.forallE _ dom body _) _ := ty.consumeMData |
    throwError "svm_wall_sub: expected `∀ x, W x → V x`"
  let W := mkLambda `x .default (mkConst ``UInt64) dom
  let V := mkLambda `x .default (mkConst ``UInt64) (body.lowerLooseBVars 1 1)
  let (pf, gs) ← wallSub W V
  g.assign pf
  replaceMainGoal gs

open Lean Meta Elab Tactic Compose in
/-- Close `∀ a ∈ [a₁, …, aₙ], a.Within r` (the containment premise of `DisjointSpans.refine`). -/
elab "svm_within" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let .forallE _ _ (.forallE _ mem body _) _ := ty.consumeMData |
    throwError "svm_within: expected `∀ a ∈ ws, a.Within r`"
  unless mem.isAppOfArity ``Membership.mem 5 && body.isAppOfArity ``AccRegion.Within 2 do
    throwError "svm_within: expected `∀ a ∈ ws, a.Within r`"
  let (pf, gs) ← withinProof (mem.getArg! 3) (body.getArg! 1)
  g.assign pf
  replaceMainGoal gs

open Lean Meta Elab Tactic Compose in
/-- Close `DisjointSpans [r₁, …, rₙ]` from local pairwise `spansDisjoint` facts (in either
    order), proving the others by `svm_frame_arith` (or leaving them as goals). -/
elab "svm_disjoint_spans" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless ty.consumeMData.isAppOfArity ``DisjointSpans 1 do
    throwError "svm_disjoint_spans: expected `DisjointSpans rs`"
  let (pf, gs) ← disjointProof (ty.consumeMData.getArg! 0)
  g.assign pf
  replaceMainGoal gs

/-! ### 8. Self-tests and benchmarks -/

namespace SelfTest

open Lean Elab Tactic in
local elab "check_frame_budget " label:str limit:num proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ limit.getNat * 1000 then
    throwError "{label.getString} used {used / 1000} heartbeats (limit {limit.getNat})"
  logInfo m!"{label.getString}: {used / 1000} heartbeats"

/-! #### Helpers with `StepFrame` specifications, registered as `svm_symexec` rules -/

private def creditDex (d : Ptr) (v : UInt64) : SolanaM Unit := storeU64 d 8 v

private def markMarket (m : Ptr) (v : UInt64) : SolanaM Unit := do
  storeU64 m 0 v
  storeU64 m 16 v

private def settleLong (pL : Ptr) (v : UInt64) : SolanaM UInt64 := do
  let q ← Math.mulDiv64 v 3 4
  storeU64 pL 24 q
  pure q

private theorem creditDex_frame {d : Ptr} {v : UInt64} {s t : SvmState} (hv : SpanValid d 64)
    (h : creditDex d v s = .ok () t) : StepFrame (WallOf [(d, 64)]) 0 s t :=
  (StepFrame.of_storeU64 h).to_region hv (by decide)

private theorem markMarket_frame {m : Ptr} {v : UInt64} {s t : SvmState} (hv : SpanValid m 64)
    (h : markMarket m v s = .ok () t) : StepFrame (WallOf [(m, 64)]) 0 s t := by
  unfold markMarket at h
  svm_symexec h
  svm_step_compose

private theorem settleLong_frame {pL : Ptr} {v q : UInt64} {s t : SvmState} (hv : SpanValid pL 64)
    (hRoom : 8 ≤ s.stackSp.toNat) (h : settleLong pL v s = .ok q t) :
    StepFrame (WallOf [(pL, 64)]) 8 s t := by
  unfold settleLong at h
  svm_symexec h
  svm_step_compose

/-- Bind form (`StepFrame.step_bind`). -/
private theorem creditDex_rule {β : Type} {d : Ptr} {v : UInt64} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (hv : SpanValid d 64) (h : (creditDex d v >>= f) s = .ok r s') :
    ∃ a s₁, creditDex d v s = .ok a s₁ ∧ SymFrame (WallOf [(d, 64)]) s s₁ ∧ StackStep s s₁ 0 ∧
      f a s₁ = .ok r s' :=
  StepFrame.step_bind (fun hm => creditDex_frame hv hm) h

/-- Direct form (`StepFrame.step_run`). -/
private theorem markMarket_rule {m : Ptr} {v : UInt64} {s s' : SvmState} (hv : SpanValid m 64)
    (h : markMarket m v s = .ok () s') : SymFrame (WallOf [(m, 64)]) s s' ∧ StackStep s s' 0 :=
  StepFrame.step_run (fun hm => markMarket_frame hv hm) h

private theorem settleLong_rule {pL : Ptr} {v q : UInt64} {s s' : SvmState} (hv : SpanValid pL 64)
    (hRoom : 8 ≤ s.stackSp.toNat) (h : settleLong pL v s = .ok q s') :
    SymFrame (WallOf [(pL, 64)]) s s' ∧ StackStep s s' 8 :=
  StepFrame.step_run (fun hm => settleLong_frame hv hRoom hm) h

attribute [local svm_symexec_rule] creditDex_rule markMarket_rule settleLong_rule

/-! #### Benchmark: a four-account, six-step handler -/

/-- Six helper calls writing `dex`, `market` and the long portfolio. -/
private def tradeSix (d m pL : Ptr) (v : UInt64) : SolanaM Unit := do
  creditDex d v
  markMarket m v
  let q ← settleLong pL v
  creditDex d q
  markMarket m q
  let _ ← settleLong pL q

/-- `svm_symexec` (with the registered rules) + `svm_step_compose` + `DisjointSpans`: the
    handler is a `StepFrame` over three accounts and the fourth account is untouched. -/
private theorem tradeSix_frame {d m pL pS : Ptr} {v : UInt64} {s s' : SvmState}
    (hd : DisjointSpans [(d, 64), (m, 64), (pL, 64), (pS, 64)])
    (hvD : SpanValid d 64) (hvM : SpanValid m 64) (hvL : SpanValid pL 64) (hvS : SpanValid pS 64)
    (hRoom : StackRoom s 16) (h : tradeSix d m pL v s = .ok () s') :
    StepFrame (WallOf [(d, 64), (m, 64), (pL, 64)]) 16 s s' ∧ AccMemUnchanged s s' pS 64 ∧
      StackRoom s' 0 := by
  check_frame_budget "four-account six-step handler (symexec + compose + disjointness)" 5000
    unfold tradeSix at h
    svm_symexec h
    have frame : StepFrame (WallOf [(d, 64), (m, 64), (pL, 64)]) 16 s s' := by svm_step_compose
    exact ⟨frame, frame.unchanged_at hd (i := 3) (by simp) (by svm_wall_sub) hvS hRoom.2,
      frame.room_after hRoom⟩

/-- Composition alone: six sequential steps over four accounts, joined into one `StepFrame`. -/
private theorem six_steps {d m pL pS : AccRegion} {s s₁ s₂ s₃ s₄ s₅ s₆ : SvmState}
    (hd : DisjointSpans [d, m, pL, pS]) (hv : pS.Valid) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h₁ : StepFrame (WallOf [d]) 0 s s₁) (h₂ : StepFrame (WallOf [m]) 0 s₁ s₂)
    (h₃ : StepFrame (WallOf [pL]) 8 s₂ s₃) (h₄ : StepFrame (WallOf [d, m]) 0 s₃ s₄)
    (h₅ : StepFrame (WallOf [m]) 0 s₄ s₅) (h₆ : StepFrame (WallOf [pL]) 8 s₅ s₆) :
    StepFrame (WallOf [d, m, pL]) 16 s s₆ ∧ AccMemUnchanged s s₆ pS.1 pS.2 := by
  check_frame_budget "six-step StepFrame composition" 3000
    have frame : StepFrame (WallOf [d, m, pL]) 16 s s₆ := by svm_step_compose
    exact ⟨frame, frame.unchanged_at hd (i := 3) (by simp) (by svm_wall_sub) hv hHi⟩

/-- `=> h` form: the union footprint and the summed budget. -/
private theorem compose_as {a b : AccRegion} {s s₁ s₂ : SvmState}
    (h₁ : StepFrame (WallOf [a]) 8 s s₁) (h₂ : StepFrame (WallOf [b]) 0 s₁ s₂) :
    StepFrame (WallOf [a, b]) 8 s s₂ := by
  svm_step_compose [h₁, h₂] => h
  exact h.relax (Nat.le_refl _)

/-- An explicit chain must be contiguous. -/
private theorem compose_explicit {a : AccRegion} {s s₁ s₂ : SvmState}
    (h₁ : StepFrame (WallOf [a]) 8 s s₁) (h₂ : StepFrame (WallOf [a]) 0 s₁ s₂) :
    StepFrame (WallOf [a]) 8 s s₂ := by
  fail_if_success svm_step_compose [h₂, h₁]
  svm_step_compose [h₁, h₂]

/-- `=> h` without a list: the maximal local chain, with concatenated walls. -/
private theorem compose_as_auto {a b : AccRegion} {s s₁ s₂ : SvmState}
    (h₁ : StepFrame (WallOf [a]) 8 s s₁) (h₂ : StepFrame (WallOf [b]) 0 s₁ s₂) :
    StepFrame (WallOf [a, b]) (8 + 0) s s₂ := by
  svm_step_compose => h
  exact h

/-- The composite form adds no global keyword: `as` stays an ordinary identifier. -/
private example : (let as := 1; as + 1) = 2 := rfl

/-- Pairs without a local fact are proved arithmetically. -/
private theorem disjoint_arith {p q r : Ptr} (hpq : spansDisjoint p 64 q 64)
    (hr : r.toNat = p.toNat + 64) (hq : q.toNat + 64 ≤ p.toNat) :
    DisjointSpans [(p, 64), (q, 64), (r, 32)] := by
  svm_disjoint_spans

/-- Region lists are built from pairwise facts in either order. -/
private theorem disjoint_four {a b c d : AccRegion} (hab : spansDisjoint a.1 a.2 b.1 b.2)
    (hca : spansDisjoint c.1 c.2 a.1 a.2) (had : spansDisjoint a.1 a.2 d.1 d.2)
    (hbc : spansDisjoint b.1 b.2 c.1 c.2) (hdb : spansDisjoint d.1 d.2 b.1 b.2)
    (hcd : spansDisjoint c.1 c.2 d.1 d.2) : DisjointSpans [a, b, c, d] := by
  svm_disjoint_spans

/-- Clean accounts commit unchanged after a dirty-data `StepFrame` from the serialized pre-state. -/
private theorem commit_clean {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId 2) {t : SvmState}
    (h : StepFrame (b.inDirtyDataSlots [0]) 64 b.sPre t)
    (hClean : b.key ⟨0, by decide⟩ ≠ b.key ⟨1, by decide⟩)
    (hNew : c.accts (b.key ⟨1, by decide⟩) = none → metaIsWritable metas (b.key ⟨1, by decide⟩) = false) :
    (commitTx c metas signers t).accts (b.key ⟨1, by decide⟩) = c.accts (b.key ⟨1, by decide⟩) :=
  h.to_commitTx_dirty (fun i _ hk hi => by
    have hi0 : i = ⟨0, by decide⟩ := Fin.ext (List.mem_singleton.mp hi)
    subst hi0; exact hClean hk) hNew

/-- `dirtyData` targets with a `Fin` slot index. -/
private theorem dirtyData_store {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId 2) {t : SvmState}
    {v : UInt64} (i : Fin 2) (hnd : b.nonDup i = true) (hsz : 16 ≤ (b.acct i).data.size)
    (h : storeU64 (b.dataPtr i.val) 8 v b.sPre = .ok () t) : StepFrame (dirtyData b [i]) 0 b.sPre t := by
  svm_symexec h
  svm_step_compose

/-- A store into a dirty account, lifted to the commit footprint and then to the database. -/
private theorem commit_after_store {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId 2) {t : SvmState}
    {v : UInt64} (hnd : b.nonDup ⟨1, by decide⟩ = true) (hsz : 24 ≤ (b.acct ⟨1, by decide⟩).data.size)
    (hClean : b.key ⟨1, by decide⟩ ≠ b.key ⟨0, by decide⟩)
    (hNew : c.accts (b.key ⟨0, by decide⟩) = none → metaIsWritable metas (b.key ⟨0, by decide⟩) = false)
    (h : storeU64 (b.dataPtr 1) 16 v b.sPre = .ok () t) :
    (commitTx c metas signers t).accts (b.key ⟨0, by decide⟩) = c.accts (b.key ⟨0, by decide⟩) := by
  svm_symexec h
  have frame : StepFrame (b.inDirtyDataSlots [1]) 0 b.sPre t := by svm_step_compose
  exact frame.to_commitTx_dirty (fun i _ hk hi => hClean (by
    have hi1 : i = ⟨1, by decide⟩ := Fin.ext (List.mem_singleton.mp hi)
    subst hi1; exact hk)) hNew

end SelfTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.AccountFrameAuto.")

end LeanSVM.Verify.AccountFrameAuto

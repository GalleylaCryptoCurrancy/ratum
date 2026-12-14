/-
  LeanSVM.Verify.HandlerAuto
  Generic whole-handler proof kit (zero program-specific logic):
    1. Stack-boundary-aware memory framing (`MemBelowBoundOr` / `MemBelowSpOr`) with a complete
       algebra, read-back lemmas, and primitive step lemmas (stores, checked in-place arithmetic,
       `pubkeyCopy`, `zeroWords`, `stackAlloc`, `mulDiv64`, CPI).
    2. Composable step bundling (`StepFrame` / `StackOnlyStep`).
    3. `svm_peel_fast` / `svm_peel_fast_step`: head-constant dispatched peel tactics (one table,
       no typeclass-search fallback, never drops a guard payload).
    4. Generic multi-opcode dispatch helpers (`if_op_dispatch`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  0 `sorry`, 0 warnings, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat overrides.
-/
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.MonadPres
import LeanSVM.Verify.Cpi
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.HandlerAuto

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SvmPeel
  LeanSVM.Verify.PeelFrameAuto

/-! ### 1. `MemBelowBoundOr` / `MemBelowSpOr`: stack-boundary-aware memory framing -/

/-- Every byte at or above `bound` that is outside the write footprint `W` is unchanged. With
`bound = s.stackSp`, everything above the live stack pointer (caller frames, all account memory)
is framed, which is strictly stronger than `MemStackOr` (bound `STACK_MEM_HI`). -/
def MemBelowBoundOr (bound : Nat) (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x : UInt64, ¬ (x.toNat < bound ∨ W x) → s'.mem x = s.mem x

/-- `MemBelowBoundOr` anchored at the pre-state's stack pointer. -/
abbrev MemBelowSpOr (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowBoundOr s.stackSp.toNat s s' W

namespace MemBelowBoundOr

variable {b b1 b2 : Nat} {s s' s'' : SvmState} {W W1 W2 : Ptr → Prop}

theorem refl (b : Nat) (s : SvmState) (W : Ptr → Prop) : MemBelowBoundOr b s s W :=
  fun _ _ => rfl

theorem weaken (hSub : ∀ x, W1 x → W2 x) (h : MemBelowBoundOr b s s' W1) :
    MemBelowBoundOr b s s' W2 :=
  fun x hx => h x fun h1 => hx (h1.elim Or.inl fun hw => Or.inr (hSub x hw))

/-- A larger bound is a weaker claim. -/
theorem mono_bound (hb : b1 ≤ b2) (h : MemBelowBoundOr b1 s s' W) : MemBelowBoundOr b2 s s' W :=
  fun x hx => h x fun h1 => hx (h1.elim (fun hl => Or.inl (by omega)) Or.inr)

theorem trans_same (h12 : MemBelowBoundOr b s s' W) (h23 : MemBelowBoundOr b s' s'' W) :
    MemBelowBoundOr b s s'' W :=
  fun x hx => (h23 x hx).trans (h12 x hx)

theorem trans (h12 : MemBelowBoundOr b1 s s' W1) (h23 : MemBelowBoundOr b2 s' s'' W2) :
    MemBelowBoundOr (max b1 b2) s s'' (fun x => W1 x ∨ W2 x) := fun x hx => by
  have h1 : ¬ (x.toNat < b1 ∨ W1 x) := fun h =>
    hx (h.elim (fun hl => Or.inl (by omega)) fun hw => Or.inr (Or.inl hw))
  have h2 : ¬ (x.toNat < b2 ∨ W2 x) := fun h =>
    hx (h.elim (fun hl => Or.inl (by omega)) fun hw => Or.inr (Or.inr hw))
  exact (h23 x h2).trans (h12 x h1)

/-- Plain account/heap footprint framing implies framing under any bound. -/
theorem of_acc (h : memEqOutside s'.mem s.mem W) : MemBelowBoundOr b s s' W :=
  fun x hx => h x fun hw => hx (Or.inr hw)

/-- A write confined to addresses below `b` frames everything at or above `b`. -/
theorem of_stackOnly (h : memEqOutside s'.mem s.mem (fun x => x.toNat < b)) :
    MemBelowBoundOr b s s' W :=
  fun x hx => h x fun hl => hx (Or.inl hl)

theorem of_writesWithin {α : Type} {R : Ptr → Prop} {m : SolanaM α} {a : α}
    (hw : WritesWithin R m) (hSub : ∀ x, R x → x.toNat < b ∨ W x) (hok : m s = .ok a s') :
    MemBelowBoundOr b s s' W :=
  fun x hx => hw s a s' hok x fun hr => hx (hSub x hr)

/-- Spans lying entirely below `b` are inside the allowed region. -/
theorem span_below {p n : UInt64} (hb : p.toNat + n.toNat ≤ b) :
    ∀ x, inSpan p n x → x.toNat < b ∨ W x :=
  fun _ hx => Or.inl (by unfold inSpan at hx; omega)

/-- Spans contained in the footprint `W` are inside the allowed region. -/
theorem span_sub {p n : UInt64} (hW : ∀ x, inSpan p n x → W x) :
    ∀ x, inSpan p n x → x.toNat < b ∨ W x :=
  fun x hx => Or.inr (hW x hx)

/-- Untouched span `[p, p + n)` at or above the bound and disjoint from `W`. -/
theorem read_eq_of_disj {p n : UInt64} (h : MemBelowBoundOr b s s' W) (hb : b ≤ p.toNat)
    (hDisj : ∀ x, inSpan p n x → ¬ W x) : memEqRange s.mem s'.mem p n :=
  fun x hx => (h x fun h1 => h1.elim (fun hl => by unfold inSpan at hx; omega) (hDisj x hx)).symm

theorem readU8_eq_of_disj {p : UInt64} (h : MemBelowBoundOr b s s' W) (hb : b ≤ p.toNat)
    (hDisj : ∀ x, inSpan p 1 x → ¬ W x) : s'.readU8 p = s.readU8 p :=
  (readU8_eq_of_memEqRange (h.read_eq_of_disj hb hDisj)).symm

theorem readU16_eq_of_disj {p : UInt64} (h : MemBelowBoundOr b s s' W) (hb : b ≤ p.toNat)
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan p 2 x → ¬ W x) :
    s'.readU16 p = s.readU16 p :=
  (readU16_eq_of_memEqRange hNW (h.read_eq_of_disj hb hDisj)).symm

theorem readU32_eq_of_disj {p : UInt64} (h : MemBelowBoundOr b s s' W) (hb : b ≤ p.toNat)
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan p 4 x → ¬ W x) :
    s'.readU32 p = s.readU32 p :=
  (readU32_eq_of_memEqRange hNW (h.read_eq_of_disj hb hDisj)).symm

theorem readU64_eq_of_disj {p : UInt64} (h : MemBelowBoundOr b s s' W) (hb : b ≤ p.toNat)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan p 8 x → ¬ W x) :
    s'.readU64 p = s.readU64 p :=
  (readU64_eq_of_memEqRange hNW (h.read_eq_of_disj hb hDisj)).symm

theorem readPubkey_eq_of_disj {p : UInt64} (h : MemBelowBoundOr b s s' W) (hb : b ≤ p.toNat)
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan p 32 x → ¬ W x) :
    readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange hNW (h.read_eq_of_disj hb hDisj)).symm

/-- Typed-struct read framing: a `SpanValid` struct at or above the bound, disjoint from `W`. -/
theorem readStruct_eq_of_disj {α : Type} (c : TypedStructCodec α) {p : Ptr}
    (h : MemBelowBoundOr b s s' W) (hv : SpanValid p c.size) (hb : b ≤ p.toNat)
    (hDisj : ∀ x, inSpan p c.size x → ¬ W x) : c.read s' p = c.read s p :=
  c.read_local hv (h.read_eq_of_disj hb hDisj)

end MemBelowBoundOr

namespace MemBelowSpOr

variable {s s' s'' : SvmState} {W W1 W2 : Ptr → Prop}

theorem refl (s : SvmState) (W : Ptr → Prop) : MemBelowSpOr s s W :=
  MemBelowBoundOr.refl _ s W

theorem weaken (hSub : ∀ x, W1 x → W2 x) (h : MemBelowSpOr s s' W1) : MemBelowSpOr s s' W2 :=
  MemBelowBoundOr.weaken hSub h

theorem trans_same (h12 : MemBelowSpOr s s' W) (h23 : MemBelowSpOr s' s'' W)
    (hsp : s'.stackSp.toNat ≤ s.stackSp.toNat) : MemBelowSpOr s s'' W :=
  MemBelowBoundOr.trans_same h12 (MemBelowBoundOr.mono_bound hsp h23)

theorem of_acc (h : memEqOutside s'.mem s.mem W) : MemBelowSpOr s s' W :=
  MemBelowBoundOr.of_acc h

theorem of_stackOnly (h : memEqOutside s'.mem s.mem (fun x => x.toNat < s.stackSp.toNat)) :
    MemBelowSpOr s s' W :=
  MemBelowBoundOr.of_stackOnly h

theorem read_eq_of_disj {p n : UInt64} (h : MemBelowSpOr s s' W) (hb : s.stackSp.toNat ≤ p.toNat)
    (hDisj : ∀ x, inSpan p n x → ¬ W x) : memEqRange s.mem s'.mem p n :=
  MemBelowBoundOr.read_eq_of_disj h hb hDisj

theorem readU8_eq_of_disj {p : UInt64} (h : MemBelowSpOr s s' W) (hb : s.stackSp.toNat ≤ p.toNat)
    (hDisj : ∀ x, inSpan p 1 x → ¬ W x) : s'.readU8 p = s.readU8 p :=
  MemBelowBoundOr.readU8_eq_of_disj h hb hDisj

theorem readU16_eq_of_disj {p : UInt64} (h : MemBelowSpOr s s' W) (hb : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan p 2 x → ¬ W x) :
    s'.readU16 p = s.readU16 p :=
  MemBelowBoundOr.readU16_eq_of_disj h hb hNW hDisj

theorem readU32_eq_of_disj {p : UInt64} (h : MemBelowSpOr s s' W) (hb : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan p 4 x → ¬ W x) :
    s'.readU32 p = s.readU32 p :=
  MemBelowBoundOr.readU32_eq_of_disj h hb hNW hDisj

theorem readU64_eq_of_disj {p : UInt64} (h : MemBelowSpOr s s' W) (hb : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan p 8 x → ¬ W x) :
    s'.readU64 p = s.readU64 p :=
  MemBelowBoundOr.readU64_eq_of_disj h hb hNW hDisj

theorem readPubkey_eq_of_disj {p : UInt64} (h : MemBelowSpOr s s' W)
    (hb : s.stackSp.toNat ≤ p.toNat) (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan p 32 x → ¬ W x) : readPubkey s' p = readPubkey s p :=
  MemBelowBoundOr.readPubkey_eq_of_disj h hb hNW hDisj

theorem readStruct_eq_of_disj {α : Type} (c : TypedStructCodec α) {p : Ptr}
    (h : MemBelowSpOr s s' W) (hv : SpanValid p c.size) (hb : s.stackSp.toNat ≤ p.toNat)
    (hDisj : ∀ x, inSpan p c.size x → ¬ W x) : c.read s' p = c.read s p :=
  MemBelowBoundOr.readStruct_eq_of_disj c h hv hb hDisj

/-- Chaining two sp-anchored steps; the second anchor `s2.stackSp` must not exceed `s1.stackSp`. -/
theorem trans (h12 : MemBelowSpOr s s' W1) (h23 : MemBelowSpOr s' s'' W2)
    (hsp : s'.stackSp.toNat ≤ s.stackSp.toNat) :
    MemBelowSpOr s s'' (fun x => W1 x ∨ W2 x) := fun x hx => by
  have h1 : ¬ (x.toNat < s.stackSp.toNat ∨ W1 x) := fun h =>
    hx (h.elim Or.inl fun hw => Or.inr (Or.inl hw))
  have h2 : ¬ (x.toNat < s'.stackSp.toNat ∨ W2 x) := fun h =>
    hx (h.elim (fun hl => Or.inl (by omega)) fun hw => Or.inr (Or.inr hw))
  exact (h23 x h2).trans (h12 x h1)

/-- Same-footprint chaining under the `s.stackSp` anchor. -/
theorem trans_anchor (h12 : MemBelowSpOr s s' W) (h23 : MemBelowBoundOr s.stackSp.toNat s' s'' W) :
    MemBelowSpOr s s'' W :=
  MemBelowBoundOr.trans_same h12 h23

/-- A sp-anchored frame is a `MemStackOr` frame whenever `stackSp ≤ STACK_MEM_HI`. -/
theorem to_memStackOr (h : MemBelowSpOr s s' W) (hsp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MemStackOr s s' W := fun x hx =>
  h x fun h1 => hx (h1.elim (fun hl => Or.inl (by omega)) Or.inr)

end MemBelowSpOr

/-! ### 2. Primitive step lemmas (general bound, then the `s.stackSp` corollaries) -/

section Primitives

variable {bound : Nat} {W : Ptr → Prop} {s s' : SvmState}

theorem rawStoreU8_belowBound {ptr : Ptr} {v : UInt8}
    (hSub : ∀ x, inSpan ptr 1 x → x.toNat < bound ∨ W x) (h : rawStoreU8 ptr v s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hs := (rawStoreU8_ok_iff ptr v () s s').mp h
  exact ⟨MemBelowBoundOr.of_writesWithin (WritesWithin.rawStoreU8 ptr v) hSub h,
    by rw [hs]; rfl, by rw [hs]; rfl⟩

theorem rawStoreU16_belowBound {ptr : Ptr} {v : UInt16} (hNW : ptr.toNat + 2 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan ptr 2 x → x.toNat < bound ∨ W x) (h : rawStoreU16 ptr v s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hs := (rawStoreU16_ok_iff ptr v () s s').mp h
  exact ⟨MemBelowBoundOr.of_writesWithin (WritesWithin.rawStoreU16 ptr v hNW) hSub h,
    by rw [hs]; rfl, by rw [hs]; rfl⟩

theorem rawStoreU32_belowBound {ptr : Ptr} {v : UInt32} (hNW : ptr.toNat + 4 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan ptr 4 x → x.toNat < bound ∨ W x) (h : rawStoreU32 ptr v s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hs := (rawStoreU32_ok_iff ptr v () s s').mp h
  exact ⟨MemBelowBoundOr.of_writesWithin (WritesWithin.rawStoreU32 ptr v hNW) hSub h,
    by rw [hs]; rfl, by rw [hs]; rfl⟩

theorem rawStoreU64_belowBound {ptr v : UInt64} (hNW : ptr.toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan ptr 8 x → x.toNat < bound ∨ W x) (h : rawStoreU64 ptr v s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have hs := (rawStoreU64_ok_iff ptr v () s s').mp h
  exact ⟨MemBelowBoundOr.of_writesWithin (WritesWithin.rawStoreU64 ptr v hNW) hSub h,
    by rw [hs]; rfl, by rw [hs]; rfl⟩

theorem storeU8_belowBound {ptr off : UInt64} {v : UInt8}
    (hSub : ∀ x, inSpan (ptr + off) 1 x → x.toNat < bound ∨ W x)
    (h : storeU8 ptr off v s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  rawStoreU8_belowBound hSub h

theorem storeU16_belowBound {ptr off : UInt64} {v : UInt16} (hNW : (ptr + off).toNat + 2 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 2 x → x.toNat < bound ∨ W x)
    (h : storeU16 ptr off v s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  rawStoreU16_belowBound hNW hSub h

theorem storeU32_belowBound {ptr off : UInt64} {v : UInt32} (hNW : (ptr + off).toNat + 4 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 4 x → x.toNat < bound ∨ W x)
    (h : storeU32 ptr off v s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  rawStoreU32_belowBound hNW hSub h

theorem storeU64_belowBound {ptr off v : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < bound ∨ W x)
    (h : storeU64 ptr off v s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  rawStoreU64_belowBound hNW hSub h

theorem addU64AtErr_belowBound {ptr off delta err r : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < bound ∨ W x)
    (h : addU64AtErr ptr off delta err s = .ok r s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain ⟨_, _, _, hs'⟩ := (addU64AtErr_ok_iff ptr off delta err r s s').mp h
  exact rawStoreU64_belowBound hNW hSub ((rawStoreU64_ok_iff (ptr + off) r () s s').mpr hs')

/-- `subU64At` already carries its error code, so this is the `subU64AtErr` step lemma. -/
theorem subU64AtErr_belowBound {ptr off delta err r : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < bound ∨ W x)
    (h : subU64At ptr off delta err s = .ok r s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain ⟨_, _, _, hs'⟩ := (subU64At_ok_iff ptr off delta err r s s').mp h
  exact rawStoreU64_belowBound hNW hSub ((rawStoreU64_ok_iff (ptr + off) r () s s').mpr hs')

theorem pubkeyCopy_slot {dst src : Ptr} (h : LeanSVM.pubkeyCopy dst src s = .ok () s') :
    s'.slot = s.slot := by
  unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  rfl

theorem pubkeyCopy_belowBound {dst src : Ptr} (hNW : dst.toNat + 32 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan dst 32 x → x.toNat < bound ∨ W x)
    (h : LeanSVM.pubkeyCopy dst src s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  ⟨MemBelowBoundOr.of_writesWithin (WritesWithin.pubkeyCopy dst src hNW) hSub h,
    pubkeyCopy_stackSp h, pubkeyCopy_slot h⟩

theorem zeroWords_slot {base off nWords : UInt64}
    (h : CPI.zeroWords base off nWords s = .ok () s') : s'.slot = s.slot := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64) (st st' : SvmState), nw.toNat = n →
      CPI.zeroWords base o nw st = .ok () st' → st'.slot = st.slot from
    this nWords.toNat off nWords s s' rfl h
  intro n
  induction n with
  | zero =>
    intro o nw st st' hnw hok
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw
    subst h0; rw [CPI.zeroWords.eq_def] at hok
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok; rfl
  | succ k ih =>
    intro o nw st st' hnw hok
    have hne : (nw == 0) = false := beq_false_of_ne (fun h0 => by subst h0; simp at hnw)
    rw [CPI.zeroWords.eq_def] at hok
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hok
    rcases (bind_ok_iff _ _ () st st').mp hok with ⟨u, s1, hst, hrec⟩
    cases u
    have hs1 : s1 = st.writeU64 (base + o) 0 := (storeU64_ok_iff base o 0 () st s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsub : (nw - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (by rw [h1, hnw]; omega), h1, hnw]; omega
    exact (ih (o + 8) (nw - 1) s1 st' hsub hrec).trans (by rw [hs1]; rfl)

theorem zeroWords_belowBound {base off nWords : UInt64}
    (hNoWrap : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNoWrap : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (hSub : ∀ x, inSpanNat (base + off) (nWords.toNat * 8) x → x.toNat < bound ∨ W x)
    (h : CPI.zeroWords base off nWords s = .ok () s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  ⟨MemBelowBoundOr.of_writesWithin (WritesWithin.zeroWords base off nWords hNoWrap hOffNoWrap)
      hSub h, zeroWords_stackSp h, zeroWords_slot h⟩

end Primitives

/-! #### `MemBelowSpOr` corollaries (bound = `s.stackSp`) -/

section BelowSp

variable {W : Ptr → Prop} {s s' : SvmState}

theorem rawStoreU8_belowSp {ptr : Ptr} {v : UInt8}
    (hSub : ∀ x, inSpan ptr 1 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : rawStoreU8 ptr v s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  rawStoreU8_belowBound hSub h

theorem rawStoreU16_belowSp {ptr : Ptr} {v : UInt16} (hNW : ptr.toNat + 2 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan ptr 2 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : rawStoreU16 ptr v s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  rawStoreU16_belowBound hNW hSub h

theorem rawStoreU32_belowSp {ptr : Ptr} {v : UInt32} (hNW : ptr.toNat + 4 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan ptr 4 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : rawStoreU32 ptr v s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  rawStoreU32_belowBound hNW hSub h

theorem rawStoreU64_belowSp {ptr v : UInt64} (hNW : ptr.toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan ptr 8 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : rawStoreU64 ptr v s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  rawStoreU64_belowBound hNW hSub h

theorem storeU8_belowSp {ptr off : UInt64} {v : UInt8}
    (hSub : ∀ x, inSpan (ptr + off) 1 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : storeU8 ptr off v s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  storeU8_belowBound hSub h

theorem storeU16_belowSp {ptr off : UInt64} {v : UInt16} (hNW : (ptr + off).toNat + 2 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 2 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : storeU16 ptr off v s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  storeU16_belowBound hNW hSub h

theorem storeU32_belowSp {ptr off : UInt64} {v : UInt32} (hNW : (ptr + off).toNat + 4 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 4 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : storeU32 ptr off v s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  storeU32_belowBound hNW hSub h

theorem storeU64_belowSp {ptr off v : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : storeU64 ptr off v s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  storeU64_belowBound hNW hSub h

theorem addU64AtErr_belowSp {ptr off delta err r : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : addU64AtErr ptr off delta err s = .ok r s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  addU64AtErr_belowBound hNW hSub h

theorem subU64AtErr_belowSp {ptr off delta err r : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : subU64At ptr off delta err s = .ok r s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  subU64AtErr_belowBound hNW hSub h

theorem pubkeyCopy_belowSp {dst src : Ptr} (hNW : dst.toNat + 32 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan dst 32 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : LeanSVM.pubkeyCopy dst src s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  pubkeyCopy_belowBound hNW hSub h

theorem zeroWords_belowSp {base off nWords : UInt64}
    (hNoWrap : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNoWrap : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (hSub : ∀ x, inSpanNat (base + off) (nWords.toNat * 8) x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : CPI.zeroWords base off nWords s = .ok () s') :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  zeroWords_belowBound hNoWrap hOffNoWrap hSub h

end BelowSp

/-! #### `stackAlloc` and `mulDiv64` (the stack-pointer-moving helpers) -/

section StackMoving

variable {s s' : SvmState}

private theorem aligned_le {size : UInt64} (hRoom : size.toNat + 7 ≤ s.stackSp.toNat) :
    ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤ size.toNat + 7 := by
  have hlt := s.stackSp.toNat_lt
  have h7 : (7 : UInt64).toNat = 7 := rfl
  have hadd : (size + 7).toNat = size.toNat + 7 := by
    rw [u64_add_toNat_noWrap (by omega), h7]
  rw [UInt64.toNat_and, hadd]
  exact Nat.and_le_left

/-- `stackAlloc` only moves `stackSp` down (given room for the 8-byte-aligned request), never
touches memory, and preserves the slot. -/
theorem stackAlloc_belowSp {size p : UInt64} (hRoom : size.toNat + 7 ≤ s.stackSp.toNat)
    (h : stackAlloc size s = .ok p s') :
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MemBelowSpOr s s' (fun _ => False) ∧
      s'.slot = s.slot := by
  obtain ⟨hp, hs'⟩ := (stackAlloc_ok_iff size p s s').mp h
  have hle := aligned_le hRoom
  have hsub : p.toNat = s.stackSp.toNat - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat := by
    rw [hp]; exact u64_sub_toNat_noWrap (by omega)
  subst hs'
  exact ⟨by simp only; omega, fun x _ => rfl, rfl⟩

/-- Budget form: a `stackAlloc size` spends at most `size + 7` bytes of stack. -/
theorem stackAlloc_stackStep {size p : UInt64} (hRoom : size.toNat + 7 ≤ s.stackSp.toNat)
    (h : stackAlloc size s = .ok p s') : MathSpecs.StackStep s s' (size.toNat + 7) := by
  obtain ⟨hp, hs'⟩ := (stackAlloc_ok_iff size p s s').mp h
  have hle := aligned_le hRoom
  have hsub : p.toNat = s.stackSp.toNat - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat := by
    rw [hp]; exact u64_sub_toNat_noWrap (by omega)
  subst hs'
  exact ⟨by simp only; omega, by simp only; omega⟩

/-- For an already 8-aligned request the buffer is exactly `[s'.stackSp, s.stackSp)`, so every
write into it is strictly below the pre-state's `stackSp` (the anchor for later steps). -/
theorem stackAlloc_buf {size p : UInt64} (hAlign : ((size + 7) &&& 0xFFFFFFFFFFFFFFF8) = size)
    (hGe : size.toNat ≤ s.stackSp.toNat) (h : stackAlloc size s = .ok p s') :
    p = s'.stackSp ∧ p.toNat + size.toNat = s.stackSp.toNat ∧ MemBelowSpOr s s' (fun _ => False) ∧
      s'.slot = s.slot := by
  obtain ⟨hp, hs'⟩ := (stackAlloc_ok_iff size p s s').mp h
  rw [hAlign] at hp
  subst hs'
  exact ⟨rfl, by rw [hp, u64_sub_toNat_noWrap hGe]; omega, fun x _ => rfl, rfl⟩

/-- `mulDiv64` either is pure or spills 8 bytes strictly below the old `stackSp`. -/
theorem mulDiv64_belowSp {a b d q : UInt64} (hRoom : 8 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64 a b d s = .ok q s') :
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MemBelowSpOr s s' (fun _ => False) ∧
      s'.slot = s.slot := by
  have hlt := s.stackSp.toNat_lt
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 :=
    u64_sub_toNat_noWrap (by rw [h8]; exact hRoom)
  rcases mulDiv64_state_eq a b d q s s' h with rfl | rfl
  · exact ⟨Nat.le_refl _, MemBelowSpOr.refl _ _, rfl⟩
  · refine ⟨by show (s.stackSp - 8).toNat ≤ _; omega, fun x hx => ?_, rfl⟩
    have hx' : ¬ inSpan (s.stackSp - 8) 8 x := fun hin => by
      unfold inSpan at hin; rw [hsub, h8] at hin
      exact hx (Or.inl (by omega))
    exact mem_writeU64_outside_span { s with stackSp := s.stackSp - 8 } (s.stackSp - 8) x q
      (by omega) hx'

end StackMoving

/-! #### CPI: arbitrary stack-only setup and the invoke itself -/

section Cpi

variable {bound : Nat} {W : Ptr → Prop} {s s' : SvmState}

/-- Any setup program whose writes stay inside a span below `bound` and that preserves
`stackSp`/metadata frames everything at or above `bound`. -/
theorem cpi_belowBound {α : Type} {m : SolanaM α} {p w : UInt64} {a : α}
    (hW : WritesWithin (inSpan p w) m) (hBuf : p.toNat + w.toNat ≤ bound)
    (hSp : PreservesStackSp m) (hMeta : PreservesMeta m) (hok : m s = .ok a s') :
    MemBelowBoundOr bound s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  ⟨MemBelowBoundOr.of_writesWithin hW (MemBelowBoundOr.span_below hBuf) hok,
    hSp s a s' hok, (hMeta s a s' hok).1⟩

/-- Stack-only CPI setup: a buffer `[p, p + w)` lying below the live `stackSp` (for example a
buffer carved out by an earlier `stackAlloc`, anchored at that earlier state's `stackSp`). -/
theorem cpi_belowSp {α : Type} {m : SolanaM α} {p w : UInt64} {a : α}
    (hW : WritesWithin (inSpan p w) m) (hBuf : p.toNat + w.toNat ≤ s.stackSp.toNat)
    (hSp : PreservesStackSp m) (hMeta : PreservesMeta m) (hok : m s = .ok a s') :
    MemBelowSpOr s s' (fun _ => False) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot :=
  cpi_belowBound hW hBuf hSp hMeta hok

/-- `sol_invoke_signed_c` with an arbitrary adversarial callee: every caller-stack byte is
unchanged, so only addresses `≥ STACK_MEM_HI` (abstracted as `W`) can differ. -/
theorem sysInvokeSignedC_belowSp (ixPtr infosPtr infosLen seedsPtr seedsLen rc : UInt64)
    (hW : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → W x)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hAccsAboveStack :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated
      ∀ info ∈ inv.infos,
        cpiMetaAllowsWrite s.mem inv info = true →
        STACK_MEM_HI.toNat ≤ info.lamportsPtr.toNat ∧ info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ info.ownerPtr.toNat ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ (info.infoPtr + 16).toNat ∧ (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ (info.lamportsPtr + 8).toNat ∧
        (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ info.dataPtr.toNat ∧
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
        info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64) :
    MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  obtain ⟨hsp, hsl, _, hmem⟩ := sysInvokeSignedC_preserves_caller_frame ixPtr infosPtr infosLen
    seedsPtr seedsLen s s' rc hstep hAccsAboveStack
  refine ⟨fun x hx => hmem x ?_, hsp, hsl⟩
  exact Nat.lt_of_not_le fun hge => hx (Or.inr (hW x hge))

end Cpi

/-! ### 3. Composable step bundling: `StepFrame` and `StackOnlyStep` -/

/-- One handler step (or a chain of them) as a single sp-anchored contract: memory outside the
footprint `W` and at or above the pre-state's `stackSp` is unchanged, the stack only grows
downward, and the slot is untouched. -/
structure StepFrame (W : Ptr → Prop) (s s' : SvmState) : Prop where
  mem : MemBelowSpOr s s' W
  spLe : s'.stackSp.toNat ≤ s.stackSp.toNat
  slotEq : s'.slot = s.slot

namespace StepFrame

variable {W W' : Ptr → Prop} {s s1 s2 s' : SvmState}

theorem refl (s : SvmState) (W : Ptr → Prop) : StepFrame W s s :=
  ⟨MemBelowSpOr.refl s W, Nat.le_refl _, rfl⟩

theorem trans (h12 : StepFrame W s s1) (h23 : StepFrame W s1 s2) : StepFrame W s s2 :=
  ⟨MemBelowBoundOr.trans_same h12.mem (h23.mem.mono_bound h12.spLe),
    Nat.le_trans h23.spLe h12.spLe, h23.slotEq.trans h12.slotEq⟩

theorem weaken (hSub : ∀ x, W x → W' x) (h : StepFrame W s s') : StepFrame W' s s' :=
  ⟨MemBelowBoundOr.weaken hSub h.mem, h.spLe, h.slotEq⟩

/-- Anchor-relative composition: the second step is framed against the FIRST state's `stackSp`
(this is what a buffer write after `stackAlloc` needs, since the buffer lies below `s1.stackSp`
but above `s2.stackSp` is irrelevant: it lies below `s.stackSp`). -/
theorem trans_anchor (h1 : StepFrame W s s1) (h2 : MemBelowBoundOr s.stackSp.toNat s1 s2 W)
    (hsp : s2.stackSp.toNat ≤ s1.stackSp.toNat) (hsl : s2.slot = s1.slot) : StepFrame W s s2 :=
  ⟨MemBelowBoundOr.trans_same h1.mem h2, Nat.le_trans hsp h1.spLe, hsl.trans h1.slotEq⟩

theorem to_memStackOr (h : StepFrame W s s') (hsp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MemStackOr s s' W :=
  h.mem.to_memStackOr hsp

/-- `stackSp ≤ STACK_MEM_HI` survives any step (`spGe` is the caller's `need ≤ stackSp'`). -/
theorem room_mono (h : StepFrame W s s') {need : Nat} (hr : MathSpecs.StackRoom s need)
    (hGe : need ≤ s'.stackSp.toNat) : MathSpecs.StackRoom s' need :=
  ⟨hGe, Nat.le_trans h.spLe hr.2⟩

/-- Room after a step whose stack spend is bounded by `k` (`StackStep`). -/
theorem room_of_spent {k : Nat} (hs : MathSpecs.StackStep s s' k) {need : Nat}
    (hr : MathSpecs.StackRoom s (need + k)) : MathSpecs.StackRoom s' need :=
  MathSpecs.StackStep.room_after hr hs

theorem of_step (h : MemBelowSpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot) :
    StepFrame W s s' :=
  ⟨h.1, h.2.1 ▸ Nat.le_refl _, h.2.2⟩

theorem of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) {a : α} (h : m s = .ok a s') :
    StepFrame W s s' := by
  rw [hp s a s' h]; exact refl _ _

theorem of_rawStoreU8 {ptr : Ptr} {v : UInt8}
    (hSub : ∀ x, inSpan ptr 1 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : rawStoreU8 ptr v s = .ok () s') : StepFrame W s s' :=
  of_step (rawStoreU8_belowSp hSub h)

theorem of_rawStoreU64 {ptr v : UInt64} (hNW : ptr.toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan ptr 8 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : rawStoreU64 ptr v s = .ok () s') : StepFrame W s s' :=
  of_step (rawStoreU64_belowSp hNW hSub h)

theorem of_storeU8 {ptr off : UInt64} {v : UInt8}
    (hSub : ∀ x, inSpan (ptr + off) 1 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : storeU8 ptr off v s = .ok () s') : StepFrame W s s' :=
  of_step (storeU8_belowSp hSub h)

theorem of_storeU16 {ptr off : UInt64} {v : UInt16} (hNW : (ptr + off).toNat + 2 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 2 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : storeU16 ptr off v s = .ok () s') : StepFrame W s s' :=
  of_step (storeU16_belowSp hNW hSub h)

theorem of_storeU32 {ptr off : UInt64} {v : UInt32} (hNW : (ptr + off).toNat + 4 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 4 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : storeU32 ptr off v s = .ok () s') : StepFrame W s s' :=
  of_step (storeU32_belowSp hNW hSub h)

theorem of_storeU64 {ptr off v : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : storeU64 ptr off v s = .ok () s') : StepFrame W s s' :=
  of_step (storeU64_belowSp hNW hSub h)

theorem of_addU64AtErr {ptr off delta err r : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : addU64AtErr ptr off delta err s = .ok r s') : StepFrame W s s' :=
  of_step (addU64AtErr_belowSp hNW hSub h)

theorem of_subU64AtErr {ptr off delta err r : UInt64} (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan (ptr + off) 8 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : subU64At ptr off delta err s = .ok r s') : StepFrame W s s' :=
  of_step (subU64AtErr_belowSp hNW hSub h)

theorem of_pubkeyCopy {dst src : Ptr} (hNW : dst.toNat + 32 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpan dst 32 x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : LeanSVM.pubkeyCopy dst src s = .ok () s') : StepFrame W s s' :=
  of_step (pubkeyCopy_belowSp hNW hSub h)

theorem of_zeroWords {base off nWords : UInt64}
    (hNoWrap : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNoWrap : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (hSub : ∀ x, inSpanNat (base + off) (nWords.toNat * 8) x → x.toNat < s.stackSp.toNat ∨ W x)
    (h : CPI.zeroWords base off nWords s = .ok () s') : StepFrame W s s' :=
  of_step (zeroWords_belowSp hNoWrap hOffNoWrap hSub h)

theorem of_stackAlloc {size p : UInt64} (hRoom : size.toNat + 7 ≤ s.stackSp.toNat)
    (h : stackAlloc size s = .ok p s') : StepFrame W s s' :=
  let ⟨hle, hm, hsl⟩ := stackAlloc_belowSp hRoom h
  ⟨MemBelowBoundOr.weaken (fun _ hf => hf.elim) hm, hle, hsl⟩

theorem of_mulDiv64 {a b d q : UInt64} (hRoom : 8 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64 a b d s = .ok q s') : StepFrame W s s' :=
  let ⟨hle, hm, hsl⟩ := mulDiv64_belowSp hRoom h
  ⟨MemBelowBoundOr.weaken (fun _ hf => hf.elim) hm, hle, hsl⟩

theorem of_sysInvokeSignedC {ixPtr infosPtr infosLen seedsPtr seedsLen rc : UInt64}
    (hW : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → W x)
    (hstep : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hAcc :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated
      ∀ info ∈ inv.infos,
        cpiMetaAllowsWrite s.mem inv info = true →
        STACK_MEM_HI.toNat ≤ info.lamportsPtr.toNat ∧ info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ info.ownerPtr.toNat ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ (info.infoPtr + 16).toNat ∧ (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ (info.lamportsPtr + 8).toNat ∧
        (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
        STACK_MEM_HI.toNat ≤ info.dataPtr.toNat ∧
        info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
        info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64) :
    StepFrame W s s' :=
  of_step (sysInvokeSignedC_belowSp ixPtr infosPtr infosLen seedsPtr seedsLen rc hW hstep hAcc)

/-- Both branches of an `if` produce a `StepFrame W`. -/
theorem of_if {α : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {a : α}
    (ht : c → m1 s = .ok a s' → StepFrame W s s') (hf : ¬ c → m2 s = .ok a s' → StepFrame W s s')
    (h : (if c then m1 else m2) s = .ok a s') : StepFrame W s s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc h
  · simp only [hc, ↓reduceIte] at h; exact hf hc h

/-- Both arms of a `Bool` conditional produce a `StepFrame W`. -/
theorem of_cond {α : Type} {c : Bool} {m1 m2 : SolanaM α} {a : α}
    (ht : c = true → m1 s = .ok a s' → StepFrame W s s')
    (hf : c = false → m2 s = .ok a s' → StepFrame W s s')
    (h : (if c then m1 else m2) s = .ok a s') : StepFrame W s s' := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h; exact ht hc h
  · have hf' : c = false := by simpa using hc
    simp only [hf', Bool.false_eq_true, ↓reduceIte] at h; exact hf hf' h

/-- Reading a span at or above `s.stackSp` and disjoint from `W` is unaffected by the step. -/
theorem read_disjoint {p n : UInt64} (h : StepFrame W s s') (hb : s.stackSp.toNat ≤ p.toNat)
    (hDisj : ∀ x, inSpan p n x → ¬ W x) : AccMemUnchanged s s' p n :=
  h.mem.read_eq_of_disj hb hDisj

theorem readU64_disjoint {p : UInt64} (h : StepFrame W s s') (hb : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hDisj : ∀ x, inSpan p 8 x → ¬ W x) :
    s'.readU64 p = s.readU64 p :=
  h.mem.readU64_eq_of_disj hb hNW hDisj

end StepFrame

/-- A step that writes nothing outside the stack frame it owns (`W = ∅`): in particular every
account byte is preserved. -/
structure StackOnlyStep (s s' : SvmState) : Prop where
  frame : StepFrame (fun _ => False) s s'

namespace StackOnlyStep

variable {s s1 s' : SvmState}

theorem to_stepFrame (h : StackOnlyStep s s') : StepFrame (fun _ => False) s s' := h.frame

theorem of_stepFrame (h : StepFrame (fun _ => False) s s') : StackOnlyStep s s' := ⟨h⟩

theorem refl (s : SvmState) : StackOnlyStep s s := ⟨StepFrame.refl s _⟩

theorem trans (h1 : StackOnlyStep s s1) (h2 : StackOnlyStep s1 s') : StackOnlyStep s s' :=
  ⟨h1.frame.trans h2.frame⟩

theorem to_stepFrameW {W : Ptr → Prop} (h : StackOnlyStep s s') : StepFrame W s s' :=
  h.frame.weaken (fun _ hf => hf.elim)

/-- Everything at or above the old `stackSp` (so all account memory) is untouched. -/
theorem preserves_above (h : StackOnlyStep s s') (x : UInt64) (hx : s.stackSp.toNat ≤ x.toNat) :
    s'.mem x = s.mem x :=
  h.frame.mem x fun h1 => h1.elim (fun hl => by omega) id

/-- Account spans (`≥ STACK_MEM_HI`) are preserved whenever the frame started inside the stack. -/
theorem preserves_acc (h : StackOnlyStep s s') {p n : UInt64}
    (hsp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hv : SpanValid p n) :
    AccMemUnchanged s s' p n :=
  h.frame.read_disjoint (Nat.le_trans hsp hv.1) fun _ _ hf => hf

theorem to_memStackOr (h : StackOnlyStep s s') (hsp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MemStackOr s s' (fun _ => False) :=
  h.frame.to_memStackOr hsp

end StackOnlyStep

/-! ### 4. `svm_peel_fast`: head-dispatched peel (one table, no typeclass-search fallback) -/

section PeelLemmas

variable {β : Type} {r : β} {s s' : SvmState}

theorem bind_solanaPure_ok {α : Type} {a : α} {f : α → SolanaM β}
    (h : (SolanaM.pure a >>= f) s = .ok r s') : f a s = .ok r s' := by
  obtain ⟨b, s1, h1, h2⟩ := (bind_ok_iff _ _ r s s').mp h
  have h1' : SvmStep.ok a s = .ok b s1 := h1
  cases h1'
  exact h2

theorem bind_purePure_ok {α : Type} {a : α} {f : α → SolanaM β}
    (h : (Pure.pure a >>= f) s = .ok r s') : f a s = .ok r s' := by
  obtain ⟨b, s1, h1, h2⟩ := (bind_ok_iff _ _ r s s').mp h
  obtain ⟨hb, hs⟩ := (pure_ok_iff a b s s1).mp h1
  subst hb hs
  exact h2

theorem bind_isExecutable_ok {a : AccountView} {f : Bool → SolanaM β}
    (h : (AccountView.isExecutable a >>= f) s = .ok r s') :
    f (s.readU8 (a + ABI.accIsExecutableOffset) != 0) s = .ok r s' := by
  obtain ⟨b, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨v, s1, h3, h4⟩ := (bind_ok_iff _ _ b s s).mp h1
  obtain ⟨hv, hs⟩ := (rawLoadU8_ok_iff _ v s s1).mp h3
  subst hs
  obtain ⟨hb, _⟩ := (pure_ok_iff _ b s1 s1).mp h4
  rw [hb, hv] at h2; exact h2

theorem bind_lamports_ok {a : AccountView} {f : UInt64 → SolanaM β}
    (h : (AccountView.lamports a >>= f) s = .ok r s') :
    f (s.readU64 (a + ABI.accLamportsOffset)) s = .ok r s' :=
  bind_rawLoadU64_ok h

theorem bind_checkedMul64_ok {a b : UInt64} {f : UInt64 → SolanaM β}
    (h : (checkedMul64 a b >>= f) s = .ok r s') :
    a.toNat * b.toNat < 2 ^ 64 ∧ f (a * b) s = .ok r s' := by
  obtain ⟨v, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hno, hv, _, _⟩ := (checkedMul64_ok_iff a b v s s).mp h1
  rw [hv] at h2; exact ⟨hno, h2⟩

theorem bind_sysLogComputeUnits_ok {f : Unit → SolanaM β}
    (h : (sysLogComputeUnits >>= f) s = .ok r s') : f () s = .ok r s' := by
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ _ r s s').mp h
  have h1' : SvmStep.ok () s = .ok u s1 := h1
  cases h1'
  exact h2

theorem bind_log64_ok {a b c d e : UInt64} {f : Unit → SolanaM β}
    (h : (log64 a b c d e >>= f) s = .ok r s') :
    f () { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] } = .ok r s' := by
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ _ r s s').mp h
  have h1' : SvmStep.ok () { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] } = .ok u s1 := h1
  cases h1'
  exact h2

end PeelLemmas

/-- How a head constant is peeled. -/
inductive PeelKind where
  /-- value substituted, no guard: `h ← L h`. -/
  | val
  /-- guard payload kept: `h ← L h; ⟨hg, h⟩`. -/
  | guard
  /-- like `guard`, with the `Bool` guard normalised (`require`). -/
  | guardNorm
  /-- pure action; the result equation is kept as `hp : act s = .ok a s`. -/
  | pureNamed
  /-- state-changing action: `h ← ⟨a, s1, hm, h⟩` via `bind_ok_iff`. -/
  | split
  deriving Inhabited

/-- The single head-constant → (peel lemma, kind) table behind `svm_peel_fast`. -/
def peelFastTable : Std.HashMap Lean.Name (Lean.Name × PeelKind) :=
  let sp := fun (n : String) => (`LeanSVM.Verify.SvmPeel).str n
  let pf := fun (n : String) => (`LeanSVM.Verify.PeelFrameAuto).str n
  let ha := fun (n : String) => (`LeanSVM.Verify.HandlerAuto).str n
  let ix := fun (n : String) => (`LeanSVM.Input).str n
  let unp := fun (n : String) => (`LeanSVM.Verify).str n
  let nums := fun (lo hi : Nat) => (List.range (hi + 1)).filter (lo ≤ ·)
  Std.HashMap.ofList <|
    [ (``LeanSVM.SolanaM.require, (sp "bind_require_ok", .guardNorm)),
      (``LeanSVM.SolanaM.pure, (ha "bind_solanaPure_ok", .val)),
      (``Pure.pure, (ha "bind_purePure_ok", .val)),
      (``LeanSVM.loadU8, (sp "bind_loadU8_ok", .val)),
      (``LeanSVM.loadU16, (sp "bind_loadU16_ok", .val)),
      (``LeanSVM.loadU32, (sp "bind_loadU32_ok", .val)),
      (``LeanSVM.loadU64, (sp "bind_loadU64_ok", .val)),
      (``LeanSVM.rawLoadU8, (sp "bind_rawLoadU8_ok", .val)),
      (``LeanSVM.rawLoadU16, (sp "bind_rawLoadU16_ok", .val)),
      (``LeanSVM.rawLoadU32, (sp "bind_rawLoadU32_ok", .val)),
      (``LeanSVM.rawLoadU64, (sp "bind_rawLoadU64_ok", .val)),
      (``LeanSVM.AccountView.dataLen, (sp "bind_dataLen_ok", .val)),
      (``LeanSVM.AccountView.isSigner, (sp "bind_isSigner_ok", .val)),
      (``LeanSVM.AccountView.isWritable, (sp "bind_isWritable_ok", .val)),
      (``LeanSVM.AccountView.isExecutable, (ha "bind_isExecutable_ok", .val)),
      (``LeanSVM.AccountView.lamports, (ha "bind_lamports_ok", .val)),
      (``LeanSVM.AccountView.nextCursor, (sp "bind_pureM_ok", .pureNamed)),
      (``LeanSVM.pubkeyEq, (sp "bind_pubkeyEq_ok", .val)),
      (``LeanSVM.Verify.PeelFrameAuto.pubkeyIsZero, (pf "bind_pubkeyIsZero_ok", .val)),
      (``LeanSVM.requireKeyEq, (pf "bind_requireKeyEq_ok", .guard)),
      (``LeanSVM.requireKeyNe, (pf "bind_requireKeyNe_ok", .guard)),
      (``LeanSVM.Verify.checkSigner, (pf "bind_checkSigner_ok", .guard)),
      (``LeanSVM.Verify.checkWritable, (pf "bind_checkWritable_ok", .guard)),
      (``LeanSVM.Verify.checkOwned, (pf "bind_checkOwned_ok", .guard)),
      (``LeanSVM.Verify.checkExecutable, (pf "bind_checkExecutable_ok", .guard)),
      (``LeanSVM.CPI.checkSystemProg, (pf "bind_checkSystemProg_ok", .guard)),
      (``LeanSVM.CPI.checkTokenProg, (pf "bind_checkTokenProg_ok", .guard)),
      (``LeanSVM.checkedAdd64, (sp "bind_checkedAdd64_ok", .guard)),
      (``LeanSVM.checkedSub64, (sp "bind_checkedSub64_ok", .guard)),
      (``LeanSVM.checkedMul64, (ha "bind_checkedMul64_ok", .guard)),
      (``LeanSVM.Math.mulDiv64, (`LeanSVM.Verify.bind_ok_iff, .split)),
      (``LeanSVM.Input.parseIxOnly, (sp "bind_pureM_ok", .pureNamed)),
      (``LeanSVM.log64, (ha "bind_log64_ok", .val)),
      (``LeanSVM.sysLogComputeUnits, (ha "bind_sysLogComputeUnits_ok", .val)) ] ++
    (nums 0 9).map (fun i => (ix s!"parse{i}", (sp "bind_pureM_ok", PeelKind.pureNamed))) ++
    (nums 1 8).map (fun i => (ix s!"parseStrict{i}", (sp "bind_pureM_ok", PeelKind.pureNamed))) ++
    (nums 1 8).map (fun i => (unp s!"unpack{i}", (sp "bind_pureM_ok", PeelKind.pureNamed)))

open Lean Elab Tactic Meta in
/-- One head-dispatched peel step on `h : (act >>= f) s = .ok r s'`. The head constant of `act`
is looked up in `peelFastTable` (a hash lookup — no `first | ...` backtracking and no typeclass
search over lemma candidates); an unknown head fails loudly. Every guard payload is kept as `hg`,
and every pure parser keeps its result equation as `hp`. -/
elab "svm_peel_fast_step " h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← inferType (mkFVar (← getFVarId h)))
  let some (_, lhs, _) := ty.eq? | throwError "svm_peel_fast: {h} is not an equation"
  unless lhs.isApp do throwError "svm_peel_fast: {h} has no leading `>>=` step"
  let fn := lhs.appFn!
  let args := fn.getAppArgs
  unless fn.getAppFn.isConstOf ``Bind.bind && args.size ≥ 5 do
    throwError "svm_peel_fast: {h} has no leading `>>=` step"
  let hd := args[4]!.getAppFn
  let some (lem, kind) := hd.constName?.bind peelFastTable.get? |
    throwError "svm_peel_fast: no peel rule for head `{hd}` (stop here or peel it by hand)"
  let L := mkIdent lem
  let hg := mkIdentFrom h `hg
  let hp := mkIdentFrom h `hp
  match kind with
  | .val => evalTactic (← `(tactic| (replace $h:ident := $L $h; svm_clean $h)))
  | .guard => evalTactic (← `(tactic|
      (replace $h:ident := $L $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_clean $h)))
  | .guardNorm => evalTactic (← `(tactic|
      (replace $h:ident := $L $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_norm_guard $hg;
       svm_clean $h)))
  | .pureNamed => evalTactic (← `(tactic|
      (replace $h:ident := $L $h; obtain ⟨_, $hp:ident, $h:ident⟩ := $h; svm_clean $h)))
  | .split => evalTactic (← `(tactic|
      (replace $h:ident := ($L _ _ _ _ _).mp $h; obtain ⟨_, _, $hp:ident, $h:ident⟩ := $h;
       svm_clean $h)))

/-- Peel every leading step of `h` whose head is in the `svm_peel_fast` table; stops (without
error) at the first unsupported head, a branch, or the final action. -/
macro "svm_peel_fast " h:ident : tactic => `(tactic| repeat svm_peel_fast_step $h)

/-! ### 5. Generic multi-opcode dispatch (`if op == k then h_k else ...`) -/

section Dispatch

variable {ι α : Type} [BEq ι] [LawfulBEq ι] {r : α} {s s' : SvmState}

/-- One dispatch arm: `if op == k then a else b` splits into the taken/not-taken branch facts. -/
theorem if_op_dispatch {op k : ι} {a b : SolanaM α}
    (h : (if op == k then a else b) s = .ok r s') :
    (op = k ∧ a s = .ok r s') ∨ (op ≠ k ∧ b s = .ok r s') := by
  by_cases hk : (op == k) = true
  · simp only [hk, ↓reduceIte] at h
    exact Or.inl ⟨beq_iff_eq.mp hk, h⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    exact Or.inr ⟨fun he => hk (beq_iff_eq.mpr he), h⟩

theorem if_op_dispatch_pos {op k : ι} {a b : SolanaM α} (he : op = k)
    (h : (if op == k then a else b) s = .ok r s') : a s = .ok r s' := by
  rcases if_op_dispatch h with ⟨_, h1⟩ | ⟨hne, _⟩
  · exact h1
  · exact absurd he hne

theorem if_op_dispatch_neg {op k : ι} {a b : SolanaM α} (hne : op ≠ k)
    (h : (if op == k then a else b) s = .ok r s') : b s = .ok r s' := by
  rcases if_op_dispatch h with ⟨he, _⟩ | ⟨_, h2⟩
  · exact absurd he hne
  · exact h2

/-- Data form of a multi-opcode dispatcher: the first arm whose key equals `op` runs. -/
def opDispatch (op : ι) : List (ι × SolanaM α) → SolanaM α → SolanaM α
  | [], dflt => dflt
  | (k, m) :: rest, dflt => if op == k then m else opDispatch op rest dflt

omit [LawfulBEq ι] in
theorem opDispatch_nil (op : ι) (dflt : SolanaM α) : opDispatch op [] dflt = dflt := rfl

omit [LawfulBEq ι] in
theorem opDispatch_cons (op k : ι) (m : SolanaM α) (rest : List (ι × SolanaM α))
    (dflt : SolanaM α) :
    opDispatch op ((k, m) :: rest) dflt = if op == k then m else opDispatch op rest dflt := rfl

/-- A successful run of an `n`-way dispatcher took a matching arm, or no key matched and the
default ran. -/
theorem opDispatch_ok {op : ι} {arms : List (ι × SolanaM α)} {dflt : SolanaM α}
    (h : opDispatch op arms dflt s = .ok r s') :
    (∃ m, (op, m) ∈ arms ∧ m s = .ok r s') ∨
      ((∀ k m, (k, m) ∈ arms → op ≠ k) ∧ dflt s = .ok r s') := by
  induction arms with
  | nil => exact Or.inr ⟨fun _ _ hm => absurd hm List.not_mem_nil, h⟩
  | cons arm rest ih =>
    obtain ⟨k, m⟩ := arm
    rcases if_op_dispatch (by simpa [opDispatch] using h) with ⟨he, hm⟩ | ⟨hne, hr⟩
    · subst he; exact Or.inl ⟨m, List.mem_cons_self, hm⟩
    · rcases ih hr with ⟨m', hm', hok⟩ | ⟨hall, hd⟩
      · exact Or.inl ⟨m', List.mem_cons_of_mem _ hm', hok⟩
      · refine Or.inr ⟨fun k' m'' hk => ?_, hd⟩
        rcases List.mem_cons.mp hk with he | hk'
        · have hk2 : k' = k := congrArg Prod.fst he
          rw [hk2]; exact hne
        · exact hall k' m'' hk'

end Dispatch

/-! ### 6. Self-tests (default heartbeats, no overrides) -/

namespace SelfTests

/-- A 40-step handler: guard chain, parsing, checked arithmetic, loads, a log, one store. -/
private def bigHandler (acc other : AccountView) (input ix : Ptr) (x y : UInt64) :
    SolanaM Unit := do
  let _ ← Input.parse1 input
  let _ ← unpack2 input
  let _ ← Input.parseIxOnly input
  checkSigner acc 1
  checkWritable acc 2
  checkExecutable other 3
  checkOwned acc ix 8
  CPI.checkSystemProg other
  CPI.checkTokenProg other
  requireKeyEq (AccountView.keyPtr acc) (AccountView.keyPtr other) 4
  requireKeyNe (AccountView.keyPtr acc) ix 5
  let _ ← pubkeyIsZero ix
  let _ ← pubkeyEq ix ix
  let _ ← AccountView.isSigner acc
  let _ ← AccountView.isWritable acc
  let _ ← AccountView.isExecutable acc
  let l ← AccountView.lamports acc
  let _ ← AccountView.dataLen acc
  let _ ← AccountView.nextCursor acc
  let a ← checkedAdd64 x y
  let b ← checkedSub64 a y
  let c ← checkedMul64 b y
  let _ ← rawLoadU8 ix
  let _ ← rawLoadU16 ix
  let _ ← rawLoadU32 ix
  let _ ← rawLoadU64 ix
  let _ ← loadU8 ix 0
  let _ ← loadU16 ix 0
  let _ ← loadU32 ix 0
  let _ ← loadU64 ix 0
  SolanaM.require (a >= b) 6
  let _ ← SolanaM.pure l
  let _ ← Pure.pure c
  let q ← Math.mulDiv64 a b c
  log64 q a b c x
  sysLogComputeUnits
  let _ ← unpack1 input
  let _ ← Input.parse0 input
  let _ ← Input.parseStrict3 input 1
  SolanaM.require (q >= 0) 7
  storeU64 ix 0 q

/-- Every head peels, down to the final `storeU64`, at default heartbeats. -/
private example (acc other : AccountView) (input ix : Ptr) (x y : UInt64) (s s' : SvmState)
    (h : bigHandler acc other input ix x y s = .ok () s') :
    ∃ (q : UInt64) (s2 : SvmState), storeU64 ix 0 q s2 = .ok () s' := by
  unfold bigHandler at h
  svm_peel_fast h
  exact ⟨_, _, h⟩

/-- `checkExecutable` keeps its guard (Grok Round 7 L1) under `svm_peel_fast`. -/
private example (acc : AccountView) (s s' : SvmState)
    (h : (do checkExecutable acc 7; storeU8 acc 0 1 : SolanaM Unit) s = .ok () s') :
    s.readU8 (acc + ABI.accIsExecutableOffset) ≠ 0 := by
  svm_peel_fast h
  exact hg

/-- `require` keeps its proved condition. -/
private example (a : UInt64) (acc : AccountView) (s s' : SvmState)
    (h : (do SolanaM.require (a > 5) 7; storeU8 acc 0 1 : SolanaM Unit) s = .ok () s') :
    5 < a := by
  svm_peel_fast h
  simpa using hg

/-- Parse results keep their equation. -/
private example (input : Ptr) (s s' : SvmState)
    (h : (do let _a ← Input.parse1 input; storeU8 input 0 1 : SolanaM Unit) s = .ok () s') :
    ∃ a, Input.parse1 input s = .ok a s := by
  svm_peel_fast h
  exact ⟨_, hp⟩

/-- A single step through `svm_peel_fast_step` fails loudly on an unknown head. -/
private example (acc : AccountView) (s s' : SvmState)
    (h : (do let _ ← stackAlloc 8; storeU8 acc 0 1 : SolanaM Unit) s = .ok () s') : True := by
  have _hh := h
  fail_if_success svm_peel_fast_step h
  trivial

/-- Stack alloc, then buffer stores below the ORIGINAL `stackSp` compose into a `StackOnlyStep`. -/
private theorem alloc_store_stackOnly {s s' : SvmState} {v w : UInt64}
    (hRoom : 16 + 7 ≤ s.stackSp.toNat)
    (h : (do let p ← stackAlloc 16; storeU64 p 0 v; storeU64 p 8 w : SolanaM Unit) s = .ok () s') :
    StackOnlyStep s s' := by
  obtain ⟨p, s1, h1, h2⟩ := (bind_ok_iff _ _ () s s').mp h
  obtain ⟨u2, s2, h3, h4⟩ := (bind_ok_iff _ _ () s1 s').mp h2
  cases u2
  have hlt := s.stackSp.toNat_lt
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have hAl : ((16 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 16 := by decide
  obtain ⟨hp, hbuf, hmem1, hsl1⟩ := stackAlloc_buf (size := 16) hAl (by rw [h16]; omega) h1
  have hsp1 : s1.stackSp.toNat ≤ s.stackSp.toNat := by
    have := stackAlloc_stackStep (size := 16) (by rw [h16]; omega) h1
    exact this.2
  have hp0 : (p + 0).toNat = p.toNat := by rw [u64_add_0]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hp8 : (p + 8).toNat = p.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), h8]
  obtain ⟨hm3, hsp3, hsl3⟩ := storeU64_belowBound (bound := s.stackSp.toNat) (W := fun _ => False)
    (ptr := p) (off := 0) (by omega)
    (MemBelowBoundOr.span_below (by rw [hp0]; omega)) h3
  obtain ⟨hm4, hsp4, hsl4⟩ := storeU64_belowBound (bound := s.stackSp.toNat) (W := fun _ => False)
    (ptr := p) (off := 8) (by omega)
    (MemBelowBoundOr.span_below (by rw [hp8]; omega)) h4
  have hf1 : StepFrame (fun _ => False) s s1 := ⟨hmem1, hsp1, hsl1⟩
  have hf2 := hf1.trans_anchor hm3 (Nat.le_of_eq (congrArg UInt64.toNat hsp3)) hsl3
  exact ⟨hf2.trans_anchor hm4 (Nat.le_of_eq (congrArg UInt64.toNat hsp4)) hsl4⟩

/-- `if_op_dispatch` splits a two-opcode dispatcher. -/
private example (op : UInt8) (a b c : SolanaM Unit) (s s' : SvmState)
    (h : (if op == 0 then a else if op == 1 then b else c) s = .ok () s') :
    (op = 0 ∧ a s = .ok () s') ∨ (op = 1 ∧ b s = .ok () s') ∨
      (op ≠ 0 ∧ op ≠ 1 ∧ c s = .ok () s') := by
  rcases if_op_dispatch h with ⟨he, hm⟩ | ⟨hne, hr⟩
  · exact Or.inl ⟨he, hm⟩
  · rcases if_op_dispatch hr with ⟨he, hm⟩ | ⟨hne1, hc⟩
    · exact Or.inr (Or.inl ⟨he, hm⟩)
    · exact Or.inr (Or.inr ⟨hne, hne1, hc⟩)

/-- The data form: `opDispatch` of a 3-arm table. -/
private example (op : UInt8) (a b c d : SolanaM Unit) (s s' : SvmState)
    (h : opDispatch op [(0, a), (1, b), (2, c)] d s = .ok () s') :
    (op = 0 ∧ a s = .ok () s') ∨ (op = 1 ∧ b s = .ok () s') ∨ (op = 2 ∧ c s = .ok () s') ∨
      (op ≠ 0 ∧ op ≠ 1 ∧ op ≠ 2 ∧ d s = .ok () s') := by
  rcases opDispatch_ok h with ⟨m, hm, hok⟩ | ⟨hall, hd⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩
    · exact Or.inl ⟨he, hok⟩
    · exact Or.inr (Or.inl ⟨he, hok⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨he, hok⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hall 0 a (by simp), hall 1 b (by simp), hall 2 c (by simp), hd⟩))

/-- `MemBelowSpOr` read-back through a framed store. -/
private example {s s' : SvmState} {p q v : UInt64} (hq : s.stackSp.toNat ≤ q.toNat)
    (hqNW : q.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint q 8 p 8)
    (hpNW : (p + 0).toNat + 8 ≤ 2 ^ 64)
    (h : storeU64 p 0 v s = .ok () s') : s'.readU64 q = s.readU64 q :=
  (storeU64_belowSp (W := inSpan (p + 0) 8) hpNW (MemBelowBoundOr.span_sub fun _ hx => hx) h).1.readU64_eq_of_disj
    hq hqNW (by
      intro x hx hw
      have : inSpan p 8 x := by rw [u64_add_0] at hw; exact hw
      exact not_inSpan_of_spansDisjoint hd this hx)

/-- Memory-frame algebra smoke test. -/
private example {s s1 s2 : SvmState} {W : Ptr → Prop} (h1 : StepFrame W s s1)
    (h2 : StepFrame W s1 s2) : StepFrame W s s2 := h1.trans h2

end SelfTests

#eval Hygiene.auditNamespace "LeanSVM.Verify.HandlerAuto."

end LeanSVM.Verify.HandlerAuto

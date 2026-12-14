/-
  LeanSVM.Verify.LoopFrame
  Generic Bounded-Index `SolanaM` Loop Invariant & Frame Combinators + `svm_peel` Tactic:
    1. Fuel `N - i` bounded loop combinators (`boundedLoop_preserves_inv`,
       `boundedLoop_preserves_memStackOr`, `boundedLoop_preserves_cpiPres`,
       `boundedLoop_preserves_metaPres`).
    2. `forRange` / `forU64` preservation combinators (`forRange_preserves_inv`,
       `forRange_preserves_memStackOr`, `forRange_preserves_cpiPres`,
       `forRange_preserves_metaPres`, `forU64_preserves_*`).
    3. Pure-Lean4 bind-peeling lemmas (`bind_loadU8/16/32/64_ok`, `bind_rawLoadU16/32/64_ok`,
       `bind_require_ok`, `bind_pureM_ok`, `bind_pureM_unit_ok`, `bind_pure_ok`,
       `bind_checkedAdd64/Sub64/Mul64_ok`) & head-dispatched `svm_peel` / `svm_peels` tactics.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import Lean
import LeanSVM.Verify.TxUnpack
import LeanSVM.Verify.MonadPres

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Generic Fuel `N - i` Bounded Loop Combinators (`boundedLoop_preserves_*`) -/

/-- Generic bounded-index `SolanaM` loop invariant induction (with fuel `N - i`). -/
theorem boundedLoop_preserves_inv {α β : Type} (N : Nat)
    (loop : Nat → α → SolanaM β)
    (Inv : Nat → α → SvmState → Prop) (Post : β → SvmState → Prop)
    (hBase : ∀ i a s r s', N ≤ i → Inv i a s → loop i a s = .ok r s' → Post r s')
    (hStep : ∀ i a s r s', i < N → Inv i a s → loop i a s = .ok r s' →
      Post r s' ∨ ∃ a1 s1, Inv (i + 1) a1 s1 ∧ loop (i + 1) a1 s1 = .ok r s') :
    ∀ i a s r s', Inv i a s → loop i a s = .ok r s' → Post r s' := by
  suffices ∀ fuel i a s r s', N - i = fuel → Inv i a s → loop i a s = .ok r s' → Post r s' from
    fun i a s r s' hInv hOk => this (N - i) i a s r s' rfl hInv hOk
  intro fuel
  induction fuel with
  | zero => intro i a s r s' hF hI hO; exact hBase i a s r s' (by omega) hI hO
  | succ k ih =>
    intro i a s r s' hF hI hO
    rcases hStep i a s r s' (by omega) hI hO with hP | ⟨a1, s1, hI1, hO1⟩
    · exact hP
    · exact ih (i + 1) a1 s1 r s' (by omega) hI1 hO1

/-- Generic `MemStackOr` frame preservation across an arbitrary bounded `i < N` loop. -/
theorem boundedLoop_preserves_memStackOr {α β : Type} (N : Nat)
    (loop : Nat → α → SolanaM β) (W : Ptr → Prop)
    (hBase : ∀ i a s r s', N ≤ i → loop i a s = .ok r s' → MemStackOr s s' W)
    (hStep : ∀ i a s r s', i < N → loop i a s = .ok r s' →
      MemStackOr s s' W ∨ ∃ a1 s1, MemStackOr s s1 W ∧ loop (i + 1) a1 s1 = .ok r s') :
    ∀ i a s r s', loop i a s = .ok r s' → MemStackOr s s' W := fun i a s0 r s' hOk =>
  boundedLoop_preserves_inv N loop (fun _ _ st => MemStackOr s0 st W) (fun _ st => MemStackOr s0 st W)
    (fun j a st r1 st' hGe hM hL => hM.trans_same (hBase j a st r1 st' hGe hL))
    (fun j a st r1 st' hLt hM hL => (hStep j a st r1 st' hLt hL).elim
      (fun hE => Or.inl (hM.trans_same hE)) (fun ⟨a1, s1, h1, hR⟩ => Or.inr ⟨a1, s1, hM.trans_same h1, hR⟩))
    i a s0 r s' (MemStackOr.refl s0 W) hOk

/-- Generic `cpiHandler` preservation across an arbitrary bounded `i < N` loop. -/
theorem boundedLoop_preserves_cpiPres {α β : Type} (N : Nat) (loop : Nat → α → SolanaM β)
    (hBase : ∀ i a s r s', N ≤ i → loop i a s = .ok r s' → s'.cpiHandler = s.cpiHandler)
    (hStep : ∀ i a s r s', i < N → loop i a s = .ok r s' →
      s'.cpiHandler = s.cpiHandler ∨ ∃ a1 s1, s1.cpiHandler = s.cpiHandler ∧ loop (i + 1) a1 s1 = .ok r s') :
    ∀ i a s r s', loop i a s = .ok r s' → s'.cpiHandler = s.cpiHandler := fun i a s0 r s' hOk =>
  boundedLoop_preserves_inv N loop (fun _ _ st => st.cpiHandler = s0.cpiHandler)
    (fun _ st => st.cpiHandler = s0.cpiHandler)
    (fun j a st r1 st' hGe hC hL => (hBase j a st r1 st' hGe hL).trans hC)
    (fun j a st r1 st' hLt hC hL => (hStep j a st r1 st' hLt hL).elim
      (fun hE => Or.inl (hE.trans hC)) (fun ⟨a1, s1, h1, hR⟩ => Or.inr ⟨a1, s1, h1.trans hC, hR⟩))
    i a s0 r s' rfl hOk

private abbrev MetaEq (s1 s2 : SvmState) : Prop :=
  s2.slot = s1.slot ∧ s2.epochStartTimestamp = s1.epochStartTimestamp ∧
  s2.epoch = s1.epoch ∧ s2.leaderScheduleEpoch = s1.leaderScheduleEpoch ∧
  s2.unixTimestamp = s1.unixTimestamp ∧ s2.rent = s1.rent ∧
  s2.callerProgramId = s1.callerProgramId ∧ s2.cpiHandler = s1.cpiHandler

private theorem metaEq_refl (s : SvmState) : MetaEq s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem metaEq_trans {s0 s1 s2 : SvmState} (h1 : MetaEq s0 s1) (h2 : MetaEq s1 s2) : MetaEq s0 s2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

/-- Generic `PreservesMeta` preservation across an arbitrary bounded `i < N` loop. -/
theorem boundedLoop_preserves_metaPres {α β : Type} (N : Nat) (loop : Nat → α → SolanaM β)
    (hBase : ∀ i a s r s', N ≤ i → loop i a s = .ok r s' → MetaEq s s')
    (hStep : ∀ i a s r s', i < N → loop i a s = .ok r s' →
      MetaEq s s' ∨ ∃ a1 s1, MetaEq s s1 ∧ loop (i + 1) a1 s1 = .ok r s') :
    ∀ i a s r s', loop i a s = .ok r s' → MetaEq s s' := fun i a s0 r s' hOk =>
  boundedLoop_preserves_inv N loop (fun _ _ st => MetaEq s0 st) (fun _ st => MetaEq s0 st)
    (fun j a st r1 st' hGe hM hL => metaEq_trans hM (hBase j a st r1 st' hGe hL))
    (fun j a st r1 st' hLt hM hL => (hStep j a st r1 st' hLt hL).elim
      (fun hE => Or.inl (metaEq_trans hM hE)) (fun ⟨a1, s1, h1, hR⟩ => Or.inr ⟨a1, s1, metaEq_trans hM h1, hR⟩))
    i a s0 r s' (metaEq_refl s0) hOk

/-! ### 2. `forRange` / `forU64` Frame & Metadata Combinators -/

theorem forRange_preserves_inv {α : Type} (n : Nat) (body : Nat → α → SolanaM α) (init : α)
    (Inv : Nat → α → SvmState → Prop) (s : SvmState) (hInit : Inv 0 init s)
    (hStep : ∀ i a st a' st', i < n → Inv i a st → body i a st = .ok a' st' → Inv (i + 1) a' st')
    {res : α} {s' : SvmState} (hok : forRange n body init s = .ok res s') : Inv n res s' :=
  forRange_invariant n body init Inv s hInit hStep hok

theorem forRange_preserves_memStackOr {α : Type} {n : Nat} {body : Nat → α → SolanaM α} {init : α}
    {W : Ptr → Prop} (hb : ∀ i a s1 a' s2, i < n → body i a s1 = .ok a' s2 → MemStackOr s1 s2 W)
    {s : SvmState} {res : α} {s' : SvmState} (hok : forRange n body init s = .ok res s') :
    MemStackOr s s' W :=
  forRange_invariant n body init (fun _ _ st => MemStackOr s st W) s (MemStackOr.refl s W)
    (fun i a st a' st' hi hM hOk => hM.trans_same (hb i a st a' st' hi hOk)) hok

theorem forRange_preserves_cpiPres {α : Type} {n : Nat} {body : Nat → α → SolanaM α} {init : α}
    (hb : ∀ i a, i < n → SvmCpiPres (body i a)) : SvmCpiPres (forRange n body init) := fun s _ _ hok =>
  forRange_invariant n body init (fun _ _ st => st.cpiHandler = s.cpiHandler) s rfl
    (fun i a st a' st' hi hC hOk => (hb i a hi st a' st' hOk).trans hC) hok

theorem forRange_preserves_metaPres {α : Type} {n : Nat} {body : Nat → α → SolanaM α} {init : α}
    (hb : ∀ i a, i < n → SvmMetaPres (body i a)) : SvmMetaPres (forRange n body init) := fun s _ _ hok =>
  forRange_invariant n body init (fun _ _ st => MetaEq s st) s (metaEq_refl s)
    (fun i a st a' st' hi hM hOk => metaEq_trans hM (hb i a hi st a' st' hOk)) hok

theorem forU64_preserves_memStackOr {α : Type} {start count : UInt64}
    {body : UInt64 → α → SolanaM α} {init : α} {W : Ptr → Prop}
    (hb : ∀ i a s1 a' s2, i < count.toNat → body (start + UInt64.ofNat i) a s1 = .ok a' s2 → MemStackOr s1 s2 W)
    {s : SvmState} {res : α} {s' : SvmState} (hok : forU64 start count body init s = .ok res s') :
    MemStackOr s s' W := forRange_preserves_memStackOr hb hok

theorem forU64_preserves_cpiPres {α : Type} {start count : UInt64} {body : UInt64 → α → SolanaM α} {init : α}
    (hb : ∀ i a, i < count.toNat → SvmCpiPres (body (start + UInt64.ofNat i) a)) :
    SvmCpiPres (forU64 start count body init) := forRange_preserves_cpiPres hb

theorem forU64_preserves_metaPres {α : Type} {start count : UInt64} {body : UInt64 → α → SolanaM α} {init : α}
    (hb : ∀ i a, i < count.toNat → SvmMetaPres (body (start + UInt64.ofNat i) a)) :
    SvmMetaPres (forU64 start count body init) := forRange_preserves_metaPres hb

/-! ### 3. Pure-Lean4 Bind-Peeling Lemmas & `svm_peel` Tactic -/

theorem bind_rawLoadU16_ok {β : Type} {p : Ptr} {f : UInt16 → SolanaM β} {res : β} {s s' : SvmState}
    (h : (rawLoadU16 p >>= f) s = .ok res s') : f (s.readU16 p) s = .ok res s' := h
theorem bind_rawLoadU32_ok {β : Type} {p : Ptr} {f : UInt32 → SolanaM β} {res : β} {s s' : SvmState}
    (h : (rawLoadU32 p >>= f) s = .ok res s') : f (s.readU32 p) s = .ok res s' := h
theorem bind_rawLoadU64_ok {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {res : β} {s s' : SvmState}
    (h : (rawLoadU64 p >>= f) s = .ok res s') : f (s.readU64 p) s = .ok res s' := h
theorem bind_loadU8_ok {β : Type} {p off : UInt64} {f : UInt8 → SolanaM β} {res : β} {s s' : SvmState}
    (h : (loadU8 p off >>= f) s = .ok res s') : f (s.readU8 (p + off)) s = .ok res s' := h
theorem bind_loadU16_ok {β : Type} {p off : UInt64} {f : UInt16 → SolanaM β} {res : β} {s s' : SvmState}
    (h : (loadU16 p off >>= f) s = .ok res s') : f (s.readU16 (p + off)) s = .ok res s' := h
theorem bind_loadU32_ok {β : Type} {p off : UInt64} {f : UInt32 → SolanaM β} {res : β} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok res s') : f (s.readU32 (p + off)) s = .ok res s' := h
theorem bind_loadU64_ok {β : Type} {p off : UInt64} {f : UInt64 → SolanaM β} {res : β} {s s' : SvmState}
    (h : (loadU64 p off >>= f) s = .ok res s') : f (s.readU64 (p + off)) s = .ok res s' := h

theorem bind_require_ok {β : Type} {c : Bool} {err : UInt64} {f : Unit → SolanaM β}
    {res : β} {s s' : SvmState} (h : (SolanaM.require c err >>= f) s = .ok res s') :
    c = true ∧ f () s = .ok res s' := (DoStep.do_require_bind_ok c err f res s s').mp h

theorem bind_pureM_ok {α β : Type} {m : SolanaM α} (hp : PureM m) {f : α → SolanaM β}
    {res : β} {s s' : SvmState} (h : (m >>= f) s = .ok res s') :
    ∃ a, m s = .ok a s ∧ f a s = .ok res s' := (DoStep.do_bind_pure_ok_iff hp f res s s').mp h

theorem bind_pureM_unit_ok {β : Type} {m : SolanaM Unit} (hp : PureM m) {f : Unit → SolanaM β}
    {res : β} {s s' : SvmState} (h : (m >>= f) s = .ok res s') :
    m s = .ok () s ∧ f () s = .ok res s' := by rcases bind_pureM_ok hp h with ⟨⟨⟩, hm, hf⟩; exact ⟨hm, hf⟩

theorem bind_pure_ok {α β : Type} {a : α} {f : α → SolanaM β} {res : β} {s s' : SvmState}
    (h : (Pure.pure a >>= f) s = .ok res s') : f a s = .ok res s' := h
theorem bind_solanaPure_ok {α β : Type} {a : α} {f : α → SolanaM β} {res : β} {s s' : SvmState}
    (h : (SolanaM.pure a >>= f) s = .ok res s') : f a s = .ok res s' := h
theorem bind_checkedAdd64_ok {β : Type} {a b : UInt64} {f : UInt64 → SolanaM β}
    {res : β} {s s' : SvmState} (h : (checkedAdd64 a b >>= f) s = .ok res s') :
    (a.toNat + b.toNat < 2 ^ 64 ∧ (a + b).toNat = a.toNat + b.toNat) ∧ f (a + b) s = .ok res s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨r, s1, hA, hf⟩
  rcases (checkedAdd64_ok_iff a b r s s1).mp hA with ⟨h1, rfl, h2, rfl⟩; exact ⟨⟨h1, h2⟩, hf⟩
theorem bind_checkedSub64_ok {β : Type} {a b err : UInt64} {f : UInt64 → SolanaM β}
    {res : β} {s s' : SvmState} (h : (checkedSub64 a b err >>= f) s = .ok res s') :
    (b.toNat ≤ a.toNat ∧ (a - b).toNat = a.toNat - b.toNat) ∧ f (a - b) s = .ok res s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨r, s1, hS, hf⟩
  rcases (checkedSub64_ok_iff a b err r s s1).mp hS with ⟨h1, rfl, h2, rfl⟩; exact ⟨⟨h1, h2⟩, hf⟩
theorem bind_checkedMul64_ok {β : Type} {a b : UInt64} {f : UInt64 → SolanaM β}
    {res : β} {s s' : SvmState} (h : (checkedMul64 a b >>= f) s = .ok res s') :
    (a.toNat * b.toNat < 2 ^ 64 ∧ (a * b).toNat = a.toNat * b.toNat) ∧ f (a * b) s = .ok res s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨r, s1, hM, hf⟩
  rcases (checkedMul64_ok_iff a b r s s1).mp hM with ⟨h1, rfl, h2, rfl⟩; exact ⟨⟨h1, h2⟩, hf⟩

section PeelTactic
open Lean Elab Tactic Meta

/-- Pure-Lean4 `svm_peel` tactic: head-dispatches one `SolanaM` bind step (`require`, `loadU*`,
    `rawLoadU*`, `checkedAdd/Sub/Mul64`, `pure`, `storeU8/64`, `nextCursor`). -/
elab "svm_peel" h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
  let some (_, lhsTy, _) := ty.eq? | throwError "svm_peel: expected equality"
  if !lhsTy.isApp then throwError "svm_peel: expected application"
  let appFn := lhsTy.appFn!.headBeta
  let headName :=
    if appFn.isAppOf ``Bind.bind && appFn.getAppArgs.size ≥ 5 then appFn.getAppArgs[4]!.getAppFn.constName?.getD .anonymous
    else if appFn.isAppOf ``LeanSVM.SolanaM.bind && appFn.getAppArgs.size ≥ 3 then appFn.getAppArgs[2]!.getAppFn.constName?.getD .anonymous
    else .anonymous
  let simple : List (Name × Name) := [
    (``LeanSVM.loadU8, ``bind_loadU8_ok), (``LeanSVM.loadU16, ``bind_loadU16_ok),
    (``LeanSVM.loadU32, ``bind_loadU32_ok), (``LeanSVM.loadU64, ``bind_loadU64_ok),
    (``LeanSVM.rawLoadU8, ``bind_rawLoadU8_ok), (``LeanSVM.rawLoadU16, ``bind_rawLoadU16_ok),
    (``LeanSVM.rawLoadU32, ``bind_rawLoadU32_ok), (``LeanSVM.rawLoadU64, ``bind_rawLoadU64_ok),
    (``Pure.pure, ``bind_pure_ok), (``LeanSVM.SolanaM.pure, ``bind_solanaPure_ok),
    (``LeanSVM.storeU8, ``bind_storeU8_ok), (``LeanSVM.storeU64, ``bind_storeU64_ok) ]
  let conds : List (Name × Name) := [
    (``LeanSVM.SolanaM.require, ``bind_require_ok), (``LeanSVM.checkedAdd64, ``bind_checkedAdd64_ok),
    (``LeanSVM.checkedSub64, ``bind_checkedSub64_ok), (``LeanSVM.checkedMul64, ``bind_checkedMul64_ok) ]
  if let some (_, thm) := simple.find? (·.1 == headName) then
    let tid := mkIdent thm; evalTactic (← `(tactic| replace $h := $tid $h))
  else if let some (_, thm) := conds.find? (·.1 == headName) then
    let tid := mkIdent thm; evalTactic (← `(tactic| (have := ($tid $h).1; replace $h := ($tid $h).2)))
  else if headName == ``LeanSVM.AccountView.nextCursor then
    evalTactic (← `(tactic| replace $h := LeanSVM.Verify.bind_nextCursor_at_ok (by assumption) (by omega) _ $h))
  else throwError s!"svm_peel: cannot peel `{headName}`"

macro "svm_peels" h:ident : tactic => `(tactic| repeat svm_peel $h)
end PeelTactic

/-! ### 4. Smoke Test (Compiles Under `-DwarningAsError=true` & `HygieneCheck`) -/

private def sampleHandler (p : Ptr) (delta : UInt64) : SolanaM UInt64 := do
  let tag ← loadU32 p 0
  SolanaM.require (tag == 1) 10
  let cur ← loadU64 p 8
  let nxt ← checkedAdd64 cur delta
  storeU64 p 8 nxt
  return cur

theorem smoke_svm_peel_and_structFrame
    (p : Ptr) (delta res : UInt64) (s s' : SvmState) (hv : SpanValid p 32)
    (hOk : sampleHandler p delta s = .ok res s') :
    s.readU32 p = 1 ∧ res = s.readU64 (p + 8) ∧
    s'.readU64 (p + 16) = s.readU64 (p + 16) ∧
    StructMemWrites p [⟨8, 8⟩] s s' := by
  unfold sampleHandler at hOk; svm_peels hOk; rw [pure_ok_iff] at hOk
  rcases hOk with ⟨rfl, rfl⟩
  have hW : StructMemWrites p [⟨8, 8⟩] s (s.writeU64 (p + 8) (s.readU64 (p + 8) + delta)) :=
    StructMemWrites.writeU64 s p 8 _ (hv.field_noWrap (off := 8) (w := 8) (by decide)).2.1
  have h16 := hW.readU64_of_disj hv (off := 16) (by decide) (by decide) (by decide)
  refine ⟨?_, rfl, h16, hW⟩
  rename_i hTag _; simpa [u64_add_0] using hTag

end LeanSVM.Verify

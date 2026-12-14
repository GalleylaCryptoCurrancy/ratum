import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.HandlerWireAuto
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.TypedMath

/-! Successful handler execution. A rule eliminates a bind and returns the
continuation in the rightmost conjunct. Writes also supply a footprint and a stack cost.
The tactics share the same head-indexed dispatcher and proof-term builder. -/

namespace LeanSVM.Verify.HandlerStepAuto

open AccountFrameAuto MathSpecs SymExec

variable {α β : Type} {s t : SvmState} {r : β}

/-- Lift a state-preserving unit guard while keeping its semantic condition. -/
theorem step_guard {m : SolanaM Unit} {condition : SvmState → Prop} {k : Unit → SolanaM β}
    (spec : ∀ s t, m s = .ok () t ↔ condition s ∧ t = s)
    (run : (m >>= k) s = .ok r t) : condition s ∧ k () s = .ok r t := by
  obtain ⟨⟨⟩, u, ok, next⟩ := step_bind run
  obtain ⟨checked, rfl⟩ := (spec s u).mp ok
  exact ⟨checked, next⟩

/-- Lift the success law generated for each typed field getter, retaining the record projection. -/
theorem step_get {m : SolanaM α} {read : SvmState → α} {k : α → SolanaM β}
    (spec : ∀ v s t, m s = .ok v t ↔ v = read s ∧ t = s)
    (run : (m >>= k) s = .ok r t) : k (read s) s = .ok r t := by
  obtain ⟨v, u, hv, next⟩ := step_bind run
  obtain ⟨rfl, rfl⟩ := (spec v s u).mp hv
  exact next

theorem step_loadI64 {p off : Ptr} {k : Int64 → SolanaM β}
    (run : (ConstructiveAuto.loadI64 p off >>= k) s = .ok r t) :
    k (s.readI64 (p + off)) s = .ok r t := run

/-- Successful division requires a nonzero divisor. -/
@[inline] def checkedDiv64 (a b : UInt64) (err : UInt64 := Err.invalidArgument) : SolanaM UInt64 := do
  SolanaM.require (b != 0) err
  pure (a / b)

theorem step_checkedDiv64 {a b err : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedDiv64 a b err >>= k) s = .ok r t) :
    b ≠ 0 ∧ (a / b).toNat = a.toNat / b.toNat ∧ k (a / b) s = .ok r t := by
  obtain ⟨v, u, hv, next⟩ := step_bind run
  obtain ⟨nz, hp⟩ := step_require hv
  obtain ⟨rfl, rfl⟩ := step_final hp
  exact ⟨bne_iff_ne.mp nz, UInt64.toNat_div .., next⟩

theorem step_checkedAddErr {a b err : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedAdd64Err a b err >>= k) s = .ok r t) :
    a.toNat + b.toNat < 2 ^ 64 ∧ (a + b).toNat = a.toNat + b.toNat ∧ k (a + b) s = .ok r t := by
  obtain ⟨v, u, hv, next⟩ := step_bind run
  obtain ⟨bound, rfl, nat, rfl⟩ := (checkedAdd64Err_ok_iff ..).mp hv
  exact ⟨bound, nat, next⟩

theorem step_add {a b : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedAdd64 a b >>= k) s = .ok r t) :
    a.toNat + b.toNat < 2 ^ 64 ∧ (a + b).toNat = a.toNat + b.toNat ∧ k (a + b) s = .ok r t :=
  step_checkedAddErr (err := Err.arithmeticOverflow) run

theorem step_sub {a b err : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedSub64 a b err >>= k) s = .ok r t) :
    b.toNat ≤ a.toNat ∧ (a - b).toNat = a.toNat - b.toNat ∧ k (a - b) s = .ok r t :=
  let ⟨bound, next⟩ := step_checkedSub64 run
  ⟨bound, MathAuto.toNat_sub_eq bound, next⟩

theorem step_mul {a b : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedMul64 a b >>= k) s = .ok r t) :
    a.toNat * b.toNat < 2 ^ 64 ∧ (a * b).toNat = a.toNat * b.toNat ∧ k (a * b) s = .ok r t :=
  let ⟨bound, next⟩ := step_checkedMul64 run
  ⟨bound, MathAuto.toNat_mul_eq bound, next⟩

theorem step_div {a b err : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedDiv64 a b err >>= k) s = .ok r t) :
    b ≠ 0 ∧ (a / b).toNat = a.toNat / b.toNat ∧ 0 < b.toNat ∧ k (a / b) s = .ok r t := by
  obtain ⟨nz, eq, next⟩ := step_checkedDiv64 run
  exact ⟨nz, eq, Nat.pos_of_ne_zero (fun h => nz (UInt64.toNat_inj.mp h)), next⟩

theorem step_subErr {a b err : UInt64} {k : UInt64 → SolanaM β}
    (run : (checkedSub64Err a b err >>= k) s = .ok r t) :
    b.toNat ≤ a.toNat ∧ (a - b).toNat = a.toNat - b.toNat ∧ k (a - b) s = .ok r t :=
  step_sub run

private theorem natResultBound {v : UInt64} {n : Nat} (eq : v.toNat = n) : n < 2 ^ 64 :=
  eq ▸ v.toNat_lt

open TypedArrayAuto
open SvmPeel (PureOp)

/-- A successful read-only traversal supplies the concrete check at every in-range element. -/
theorem step_arrayForAll {L : ArrayLayout} {base : Ptr} {check : UInt64 → Ptr → SolanaM Unit}
    [hp : ∀ i p, PureOp (check i p)] {k : Unit → SolanaM β}
    (run : (arrayForAll L base check >>= k) s = .ok r t) :
    (∀ i, i < L.cap → check (UInt64.ofNat i) (L.elemPtr base i) s = .ok () s) ∧ k () s = .ok r t := by
  obtain ⟨⟨⟩, u, scan, next⟩ := step_bind run
  obtain ⟨rfl, all⟩ := array_forAll_pure_spec
    (fun i => check (UInt64.ofNat i) (L.elemPtr base i) s = .ok () s) (fun i st _ ok => by
    obtain rfl := (hp _ _).pureM.eq_state ok
    exact ⟨rfl, ok⟩) scan
  exact ⟨all, next⟩

private theorem findFrom {L : ArrayLayout} {base : Ptr} {pred : UInt64 → Ptr → SolanaM Bool}
    [hp : ∀ i p, PureOp (pred i p)] (lo : UInt64) (hle : lo.toNat ≤ L.cap) {idx : UInt64}
    (run : arrayFindFirstFrom L base pred lo s = .ok idx t) :
    t = s ∧ lo.toNat ≤ idx.toNat ∧ idx.toNat ≤ L.cap ∧
    (idx.toNat < L.cap → pred idx (L.elemPtr base idx.toNat) s = .ok true s) ∧
    (∀ j : UInt64, lo.toNat ≤ j.toNat → j.toNat < idx.toNat → pred j (L.elemPtr base j.toNat) s = .ok false s) := by
  rw [arrayFindFirstFrom] at run
  split at run
  · rename_i lt
    obtain ⟨b, u, ok, tail⟩ := step_bind run
    have state := (hp _ _).pureM.eq_state ok
    subst u
    cases b with
    | true =>
      obtain ⟨rfl, rfl⟩ := step_final tail
      exact ⟨rfl, Nat.le_refl _, hle, fun _ => ok, fun j ge lt => (Nat.not_lt_of_ge ge lt).elim⟩
    | false =>
      have succ := LoopAuto.idx_succ_toNat lt
      have fit := UInt64.lt_iff_toNat_lt.mp lt
      rw [L.capU64_toNat] at fit
      obtain ⟨state, ge, le, hit, skipped⟩ := findFrom (lo + 1) (by omega) tail
      refine ⟨state, by omega, le, hit, fun j hj before => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with eq | after
      · exact UInt64.toNat_inj.mp eq ▸ ok
      · exact skipped j (by omega) before
  · obtain ⟨rfl, rfl⟩ := step_final run
    rw [L.capU64_toNat]
    have ge := Nat.le_of_not_lt (fun h => ‹¬ lo < L.capU64› (UInt64.lt_iff_toNat_lt.mpr h))
    rw [L.capU64_toNat] at ge
    exact ⟨rfl, hle, Nat.le_refl _, fun h => (Nat.lt_irrefl _ h).elim, fun _ _ _ => by omega⟩
termination_by L.cap - lo.toNat
decreasing_by
  change L.cap - (lo + 1).toNat < L.cap - lo.toNat
  rw [LoopAuto.idx_succ_toNat ‹lo < L.capU64›]
  have h := UInt64.lt_iff_toNat_lt.mp ‹lo < L.capU64›
  rw [L.capU64_toNat] at h
  omega

/-- The first hit, all skipped callbacks and the capacity sentinel are measured in the input state. -/
theorem step_arrayFindFirst {L : ArrayLayout} {base : Ptr} {pred : UInt64 → Ptr → SolanaM Bool}
    [∀ i p, PureOp (pred i p)] {k : UInt64 → SolanaM β}
    (run : (arrayFindFirst L base pred >>= k) s = .ok r t) :
    ∃ idx, idx.toNat ≤ L.cap ∧
      (idx.toNat < L.cap → pred idx (L.elemPtr base idx.toNat) s = .ok true s) ∧
      (∀ j : UInt64, j.toNat < idx.toNat → pred j (L.elemPtr base j.toNat) s = .ok false s) ∧
      k idx s = .ok r t := by
  obtain ⟨idx, u, scan, next⟩ := step_bind run
  obtain ⟨state, _, bound, hit, skipped⟩ := findFrom 0 (Nat.zero_le _) scan
  subst u
  exact ⟨idx, bound, hit, fun j => skipped j (Nat.zero_le _), next⟩

/-- The pure transition observed by a successful fold. The fallback is unreachable on its visited prefix. -/
def foldValue (step : SolanaM α) (s : SvmState) (fallback : α) : α :=
  match step s with
  | .ok value _ => value
  | .err _ _ => fallback

theorem step_arrayFold {L : ArrayLayout} {base : Ptr} {step : UInt64 → Ptr → α → SolanaM α} {init : α}
    [hp : ∀ i p a, PureOp (step i p a)] {k : α → SolanaM β}
    (run : (arrayFold L base step init >>= k) s = .ok r t) :
    k (natFold (fun i a => foldValue (step (UInt64.ofNat i) (L.elemPtr base i) a) s a) L.cap init) s =
      .ok r t := by
  obtain ⟨v, u, scan, next⟩ := step_bind run
  let f := fun (i : Nat) (a : α) => foldValue (step (UInt64.ofNat i) (L.elemPtr base i) a) s a
  have inv := forLoop_inv (body := fun i a => step i (L.elemPtr base i.toNat) a)
    (Inv := fun i a st => st = s ∧ a = natFold f i.toNat init) (hi := L.capU64)
    (fun i a st b u hi ⟨hst, ha⟩ ok => by
      subst st
      obtain rfl := (hp _ _ _).pureM.eq_state ok
      refine ⟨rfl, ?_⟩
      rw [LoopAuto.idx_succ_toNat hi, natFold_succ, ← ha]
      simp only [f, foldValue, UInt64.ofNat_toNat, ok])
    UInt64.zero_le (a := init) ⟨rfl, rfl⟩ scan
  obtain ⟨rfl, eq⟩ := inv
  rw [L.capU64_toNat] at eq
  exact eq ▸ next

/-- Lift a state-changing bounded fold by composing one callback frame per visited element.
The caller chooses the record invariant, write region and per-element stack cost. -/
theorem step_arrayFold_framed {L : ArrayLayout} {base : Ptr} {step : UInt64 → Ptr → α → SolanaM α} {init : α}
    {k : α → SolanaM β} {W : Ptr → Prop} {cost : Nat} {Inv : Nat → α → SvmState → Prop}
    (initial : Inv 0 init s)
    (element : ∀ i a st b u, i < L.capU64 → Inv i.toNat a st → StepFrame W (i.toNat * cost) s st →
      step i (L.elemPtr base i.toNat) a st = .ok b u → Inv (i.toNat + 1) b u ∧ StepFrame W cost st u)
    (run : (arrayFold L base step init >>= k) s = .ok r t) :
    ∃ b u, Inv L.cap b u ∧ StepFrame W (L.cap * cost) s u ∧ k b u = .ok r t := by
  obtain ⟨b, u, scan, next⟩ := step_bind run
  have inv := forLoop_inv (body := fun i a => step i (L.elemPtr base i.toNat) a)
    (Inv := fun i a st => Inv i.toNat a st ∧ StepFrame W (i.toNat * cost) s st) (hi := L.capU64)
    (fun i a st v st' hi ⟨prev, fr⟩ ok => by
      obtain ⟨post, leaf⟩ := element i a st v st' hi prev fr ok
      rw [LoopAuto.idx_succ_toNat hi, Nat.succ_mul]
      exact ⟨post, fr.trans_same leaf⟩)
    UInt64.zero_le (a := init) ⟨initial, StepFrame.refl _ _ _⟩ scan
  rw [L.capU64_toNat] at inv
  exact ⟨b, u, inv.1, inv.2, next⟩

/-- A check may use stack scratch. Transport its record predicate to the input array
with the lens and keep the cumulative stack cost for the handler continuation. -/
theorem step_arrayForAll_lens {L : ArrayLayout} {read : SvmState → Ptr → α} {base : Ptr}
    {check : UInt64 → Ptr → SolanaM Unit} {k : Unit → SolanaM β} {P : Nat → α → Prop} {cost : Nat}
    (lens : StructArrayLens L read) (valid : L.Valid base) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (element : ∀ i st u, i < L.capU64 → check i (L.elemPtr base i.toNat) st = .ok () u →
      P i.toNat (read st (L.elemPtr base i.toNat)) ∧ StepFrame (fun _ => False) cost st u)
    (run : (arrayForAll L base check >>= k) s = .ok r t) :
    ∃ u, (∀ i, i < L.cap → P i (read s (L.elemPtr base i))) ∧
      StepFrame (fun _ => False) (L.cap * cost) s u ∧ k () u = .ok r t := by
  let all := fun (n : Nat) (_ : Unit) (_ : SvmState) => ∀ j, j < n → P j (read s (L.elemPtr base j))
  obtain ⟨⟨⟩, u, facts, frame, next⟩ := step_arrayFold_framed (L := L) (base := base)
    (step := fun i p _ => check i p) (init := ()) (Inv := all) (cost := cost) (W := fun _ => False)
    (fun _ h => (Nat.not_lt_zero _ h).elim) (fun i _ st ⟨⟩ u hi prev fr ok => by
      obtain ⟨fact, leaf⟩ := element i st u hi ok
      have fit := UInt64.lt_iff_toNat_lt.mp hi
      rw [L.capU64_toNat] at fit
      rw [lens.readElem_eq_of_memStackOr_empty valid fit (fr.to_memStackOr high)] at fact
      refine ⟨fun j hj => ?_, leaf⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact prev j lt
      · exact fact) run
  exact ⟨u, facts, frame, next⟩

open HandlerWireAuto in
theorem step_parseAccounts {tx : WireInput} {T : WireSlotTable n} {k : (Fin n → AccountView) → SolanaM β}
    (bounds : tx.Bounds) (run : (parseAccounts T ACC_MEM_LO >>= k) tx.pre = .ok r t) :
    ∃ views, Parsed tx T views tx.pre ∧ k views tx.pre = .ok r t := by
  obtain ⟨views, u, ok, next⟩ := step_bind run
  have parsed := parseAccounts_ok bounds ok
  obtain rfl := parsed.state
  exact ⟨views, parsed, next⟩

/-- Eliminate a failed arm even when do notation has pushed a continuation inside it. -/
theorem step_if_fail {c : Prop} [Decidable c] {bad good : SolanaM β}
    (fails : ∀ st, ∃ e, bad st = .err e st) (run : (if c then bad else good) s = .ok r t) :
    ¬c ∧ good s = .ok r t := by
  by_cases hc : c
  · have ⟨e, he⟩ := fails s
    rw [ite_eq_left hc, he] at run
    contradiction
  · exact ⟨hc, by simpa only [ite_eq_right hc] using run⟩

theorem step_if_success {c : Prop} [Decidable c] {bad good : SolanaM β}
    (fails : ∀ st, ∃ e, bad st = .err e st) (run : (if c then good else bad) s = .ok r t) :
    c ∧ good s = .ok r t := by
  by_cases hc : c
  · exact ⟨hc, by simpa only [ite_eq_left hc] using run⟩
  · have ⟨e, he⟩ := fails s
    rw [ite_eq_right hc, he] at run
    contradiction

theorem fail_run (e : UInt64) (s : SvmState) : ∃ err, SolanaM.fail (α := α) e s = .err err s :=
  ⟨e, rfl⟩

theorem bind_fail_run {m : SolanaM α} (k : α → SolanaM β)
    (fails : ∀ st, ∃ e, m st = .err e st) (s : SvmState) : ∃ e, (m >>= k) s = .err e s := by
  obtain ⟨e, he⟩ := fails s
  exact ⟨e, by simp only [Bind.bind, SolanaM.bind, he]⟩

theorem step_if_bind {c : Prop} [Decidable c] {yes no : SolanaM α} {k : α → SolanaM β}
    (run : ((if c then yes else no) >>= k) s = .ok r t) :
    (if c then yes >>= k else no >>= k) s = .ok r t := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using run
  · simpa only [hc, ↓reduceIte] using run

private theorem errNotOk {e : UInt64} {u : SvmState} (eq : SvmStep.err e u = .ok r t) : False := by
  cases eq

private theorem impossibleRun {m : SolanaM β} (fails : ∀ st, ∃ e, m st = .err e st)
    (run : m s = .ok r t) : False := by
  obtain ⟨_, err⟩ := fails s
  rw [err] at run
  contradiction

/-- The full remaining budget after any framed step, including a data-dependent allocation. -/
theorem remainingRoom {W : Ptr → Prop} {n cost : Nat} (room : StackRoom s n) (fr : StepFrame W cost s t) :
    StackRoom t (n - cost) :=
  ⟨Nat.le_trans (Nat.sub_le_sub_right room.1 cost) fr.stack.1, fr.stackHi room⟩

private theorem byteStep {dst len : Ptr} {m : SolanaM Unit} {bounds : Prop} {bytes : SvmState → Nat → UInt8}
    {k : Unit → SolanaM β}
    (spec : ∀ {u}, m s = .ok () u → StructUpdateAuto.ByteEffect dst len s u bounds (bytes s))
    (run : (m >>= k) s = .ok r t) :
    ∃ u, StructUpdateAuto.ByteEffect dst len s u bounds (bytes s) ∧
      StepFrame (WSpan dst len.toNat) 0 s u ∧ k () u = .ok r t := by
  obtain ⟨⟨⟩, u, h, next⟩ := step_bind run
  have eff := spec h
  exact ⟨u, eff, StepFrame.of_symexec eff.frame (PeelFrameAuto.StackStep.of_sp_eq 0 eff.stack), next⟩

theorem step_memset {dst val len : Ptr} {k : Unit → SolanaM β}
    (run : (sysMemset dst val len >>= k) s = .ok r t) :
    ∃ u, StructUpdateAuto.ByteEffect dst len s u (dst.toNat + len.toNat ≤ 2 ^ 64) (fun _ => val.toUInt8) ∧
      StepFrame (WSpan dst len.toNat) 0 s u ∧ k () u = .ok r t :=
  byteStep (bytes := fun _ _ => val.toUInt8) StructUpdateAuto.sysMemset_step run

theorem step_memcpy {dst src len : Ptr} {k : Unit → SolanaM β}
    (run : (sysMemcpy dst src len >>= k) s = .ok r t) :
    ∃ u, StructUpdateAuto.ByteEffect dst len s u (dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64)
        (fun i => s.mem (src + UInt64.ofNat i)) ∧
      StepFrame (WSpan dst len.toNat) 0 s u ∧ k () u = .ok r t :=
  byteStep (bytes := fun st i => st.mem (src + UInt64.ofNat i)) StructUpdateAuto.sysMemcpy_step run

private theorem transStackLeft {W : Ptr → Prop} {i j : Nat} {u : SvmState}
    (l : StepFrame (fun _ => False) i s t) (r : StepFrame W j t u) : StepFrame W (i + j) s u :=
  (l.trans r).weaken fun _ h => h.elim False.elim id

private theorem transStackRight {W : Ptr → Prop} {i j : Nat} {u : SvmState}
    (l : StepFrame W i s t) (r : StepFrame (fun _ => False) j t u) : StepFrame W (i + j) s u :=
  (l.trans r).weaken fun _ h => h.elim id False.elim

private theorem setRun {m : SolanaM Unit} {w : SvmState}
    (writes : m s = .ok () w) (eq : t = w) : m s = .ok () t := eq ▸ writes

private theorem frameAtPost {W : Ptr → Prop} {cost : Nat} {post : SvmState}
    (fr : StepFrame W cost s t) (eq : post = t) : StepFrame W cost s post := eq ▸ fr

private theorem roomAtPost {n : Nat} {post : SvmState}
    (room : StackRoom s n) (eq : post = s) : StackRoom post n := eq ▸ room

private theorem require_decide {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h

private theorem require_beq {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) :
    a = b := beq_iff_eq.mp h

private theorem require_bne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a != b) = true) :
    a ≠ b := bne_iff_ne.mp h

private theorem require_not {b : Bool} (h : (!b) = true) : ¬ b = true := by
  intro hb
  simp only [hb, Bool.not_true, Bool.false_eq_true] at h

/-- The frame of a chain of pure setters: memory changes only inside `W` and the stack pointer never moves.
Unlike `StepFrame`, it becomes a `MemStackOr` without any `StackRoom` hypothesis. -/
structure SetterFrame (W : Ptr → Prop) (s t : SvmState) : Prop where
  mem : memEqOutside t.mem s.mem W
  sp : t.stackSp = s.stackSp

namespace SetterFrame

variable {W W₁ W₂ : Ptr → Prop} {u : SvmState}

theorem refl (W : Ptr → Prop) (s : SvmState) : SetterFrame W s s := ⟨fun _ _ => rfl, rfl⟩

theorem of_eq (eq : t = s) (W : Ptr → Prop) : SetterFrame W s t := eq ▸ refl W s

theorem trans (l : SetterFrame W₁ s t) (r : SetterFrame W₂ t u) : SetterFrame (fun x => W₁ x ∨ W₂ x) s u :=
  ⟨fun x hx => (r.mem x fun h => hx (Or.inr h)).trans (l.mem x fun h => hx (Or.inl h)), r.sp.trans l.sp⟩

theorem weaken (h : SetterFrame W₁ s t) (sub : ∀ x, W₁ x → W₂ x) : SetterFrame W₂ s t :=
  ⟨fun x hx => h.mem x fun hw => hx (sub x hw), h.sp⟩

theorem of_writeU8 {a : Ptr} {v : UInt8} (eq : t = s.writeU8 a v) : SetterFrame (WSpan a 1) s t :=
  eq ▸ ⟨fun _ hx => mem_writeU8_of_not_wspan s v hx, rfl⟩

theorem of_writeU16 {a : Ptr} {v : UInt16} (eq : t = s.writeU16 a v) : SetterFrame (WSpan a 2) s t :=
  eq ▸ ⟨fun _ hx => mem_writeU16_of_not_wspan s v hx, rfl⟩

theorem of_writeU32 {a : Ptr} {v : UInt32} (eq : t = s.writeU32 a v) : SetterFrame (WSpan a 4) s t :=
  eq ▸ ⟨fun _ hx => mem_writeU32_of_not_wspan s v hx, rfl⟩

theorem of_writeU64 {a : Ptr} {v : UInt64} (eq : t = s.writeU64 a v) : SetterFrame (WSpan a 8) s t :=
  eq ▸ ⟨fun _ hx => mem_writeU64_of_not_wspan s v hx, rfl⟩

theorem of_writePubkey {a : Ptr} {k : Pubkey} (eq : t = writePubkey s a k) : SetterFrame (WSpan a 32) s t :=
  eq ▸ ⟨fun _ hx => mem_writePubkey_of_not_wspan s k hx, rfl⟩

/-- `pubkeyCopy` loads four words and stores them at `dst`, also when the two keys overlap. -/
theorem of_pubkeyCopy {dst src : Ptr} (run : pubkeyCopy dst src s = .ok () t) : SetterFrame (WSpan dst 32) s t := by
  have sp := PeelFrameAuto.pubkeyCopy_stackSp run
  unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at run
  simp only [Bind.bind, SolanaM.bind] at run
  cases run
  exact ⟨fun _ hx => mem_write4x64_of_not_wspan s _ _ _ _ hx, sp⟩

/-- No stack bound is needed: the write set is already outside the stack clause of `MemStackOr`. -/
theorem toMemStackOr (h : SetterFrame W s t) : MemStackOr s t W :=
  fun x hx => h.mem x fun hw => hx (Or.inr hw)

theorem room {n : Nat} (h : SetterFrame W s t) (budget : StackRoom s n) : StackRoom t n := by
  unfold StackRoom at *
  rw [h.sp]
  exact budget

theorem transLeft (l : SetterFrame (fun _ => False) s t) (r : SetterFrame W t u) : SetterFrame W s u :=
  (l.trans r).weaken fun _ h => h.elim False.elim id

theorem transRight (l : SetterFrame W s t) (r : SetterFrame (fun _ => False) t u) : SetterFrame W s u :=
  (l.trans r).weaken fun _ h => h.elim id False.elim

theorem atPost {post : SvmState} (fr : SetterFrame W s t) (eq : post = t) : SetterFrame W s post := eq ▸ fr

end SetterFrame

open Lean Meta Elab Tactic

private inductive NamedBinder where
  | discard
  | keep (name : Name)

structure NamedPlan where
  binders : Array NamedBinder := #[]
  pos : Nat := 0

private def NamedPlan.next? (plan : NamedPlan) : Option NamedBinder :=
  plan.binders[plan.pos]?

private def NamedPlan.consume? (plan : NamedPlan) : Option NamedBinder × NamedPlan :=
  match plan.next? with
  | some b => (some b, { plan with pos := plan.pos + 1 })
  | none => (none, plan)

private def bindName (oldExpr newExpr e : Expr) : MetaM Expr := do
  let e' ← kabstract e oldExpr
  return e'.instantiate1 newExpr

/-- Check the continuation at registration, so an identity rule cannot make the driver cycle. -/
private partial def checkTail (k rhs : Expr) (out : Expr) : MetaM Unit := do
  let out := out.consumeMData.headBeta
  if out.isAppOfArity ``Exists 2 then
    withLocalDeclD `v (out.getArg! 0) fun v => checkTail k rhs (out.appArg!.beta #[v])
  else if out.isAppOfArity ``And 2 then checkTail k rhs out.appArg!
  else
    let some (_, lhs, tailRhs) := out.eq? | throwError "step spec must end in a continuation run"
    unless lhs.isApp && lhs.appFn!.isApp && lhs.appFn!.appFn! == k && rhs == tailRhs do
      throwError "step spec must end in the original continuation and successful result"

/-- Core entries in the same overridable index as downstream step specs. -/
private def arithmeticRules : List (Name × Name × Name) := [
  (``checkedAdd64, ``step_add, `hadd), (``checkedAdd64Err, ``step_checkedAddErr, `hadd),
  (``checkedSub64, ``step_sub, `hsub), (``checkedSub64Err, ``step_subErr, `hsub),
  (``checkedMul64, ``step_mul, `hmul), (``checkedDiv64, ``step_div, `hdiv),
  (``Math.mulDiv64, ``step_mulDiv64, `hmulDiv), (``Math.mulDiv64Ceil, ``step_mulDiv64Ceil, `hmulDiv)]

private def coreSpecs : Std.HashMap Name Name :=
  .ofList (arithmeticRules.map fun (op, thm, _) => (op, thm))

/-- Index only bind eliminators. Local and scoped attributes obey Lean's normal section rules. -/
private initialize specs : SimpleScopedEnvExtension (Name × Name) (Std.HashMap Name Name) ← do
  let ext ← registerSimpleScopedEnvExtension {
    initial := coreSpecs
    addEntry := fun m (head, thm) => m.insert head thm
  }
  registerBuiltinAttribute {
    name := `svm_step_spec
    descr := "successful bind eliminator for handler peeling tactics"
    add := fun decl _ kind => MetaM.run' do
      let (head, rule) ← RuleRegistry.ofTheorem decl
      unless rule.bindForm do throwError "svm_step_spec expects a successful bind as its last premise"
      forallTelescope (← getConstInfo decl).type fun xs out => do
        let some (_, lhs, rhs) := (← inferType xs.back!).eq? | throwError "expected a final run premise"
        unless lhs.isApp && lhs.appFn!.isAppOfArity ``Bind.bind 6 do throwError "expected a final bind premise"
        let k := lhs.appFn!.appArg!
        unless k.isFVar do throwError "step spec needs a universally quantified continuation"
        checkTail k rhs out
      ext.add (head, decl) kind
  }
  return ext

private structure Rule where
  thm : Name
  fact : Name := `hstep
  args : Array Expr := #[]

private def builtin? (n : Name) : Option Rule := do
  match n with
  | ``ConstructiveAuto.loadI64 => return ⟨``step_loadI64, `hread, #[]⟩
  | ``sysMemset => return ⟨``step_memset, `hbytes, #[]⟩
  | ``sysMemcpy => return ⟨``step_memcpy, `hbytes, #[]⟩
  | ``getClockSlot => return ⟨``AgaveAuto.step_getClockSlot, `hclock, #[]⟩
  | _ =>
    -- Parsing, iteration and invocation have their own engines.
    let .str _ name := n | none
    if n == ``sysInvokeSignedC || n == ``CPI.zeroWords || (`LeanSVM.Input).isPrefixOf n ||
        name.startsWith "unpack" then none
    let r ← Engine.builtinRules[n]?
    return ⟨r.thm, r.fact, #[]⟩

private partial def head (e : Expr) : Expr := Id.run do
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then return head (b.instantiate1 v)
  return e

private def bind? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``SolanaM.bind 4 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

private def lookup (rules : Std.HashMap Name Name) (op : Expr) : MetaM (Option Rule) := do
  let some n := op.getAppFn.constName? | return none
  let lookupName (n : Name) : MetaM (Option Rule) := do
    if let some thm := rules[n]? then
      let fact := (arithmeticRules.find? (fun (op, lemma, _) => op == n && lemma == thm)).map (·.2.2)
      return some { thm, fact := fact.getD `hstep }
    return builtin? n
  if let some r ← lookupName n then return some r
  if ← isMatcher n then return none
  if let .str ns field := n then
    let law := ns.str (field ++ "_ok_iff")
    if (← getEnv).contains law && (← getEnv).contains (ns.str "fieldSpans") then
      let spec := #[mkAppN (mkConst law) op.getAppArgs]
      if field.startsWith "get_" then return some ⟨``step_get, `hread, spec⟩
      if field.startsWith "require_" then return some ⟨``step_guard, `hkey, spec⟩
  -- A thin SDK/struct wrapper may expose a known primitive. Never enter an unknown bind body.
  if let some e ← unfoldDefinition? op then
    if let some name := (head e).getAppFn.constName? then return ← lookupName name
  return none

private partial def fails? (op : Expr) : MetaM (Option Expr) := do
  let op := head op
  if op.isAppOfArity ``SolanaM.fail 2 then
    return some (← mkAppOptM ``fail_run #[some (op.getArg! 0), some op.appArg!])
  if let some (m, k) := bind? op then
    if let some bad ← fails? m then return some (← mkAppM ``bind_fail_run #[k, bad])
  return none

private def guardRule? (op : Expr) : MetaM (Option Rule) := do
  unless op.isAppOfArity ``ite 5 do return none
  if let some bad ← fails? (op.getArg! 3) then return some ⟨``step_if_fail, `hguard, #[bad]⟩
  if let some bad ← fails? (op.getArg! 4) then return some ⟨``step_if_success, `hguard, #[bad]⟩
  return none

/-- A cursor always refers to hypotheses in the main goal. Side goals are queued behind it. -/
private structure StepCursor where
  rules : Std.HashMap Name Name
  run : FVarId
  frame : Option Expr
  room : Option Expr
  frameName : Name
  memName : Name
  initialRoom : Option Expr
  frameRoom : Option Expr
  names : NamedPlan := {}
  advanced : Bool := false
  pureName : Option Name := none
  pure : Option Expr := none

private def addHyp (n : Name) (pf : Expr) (ty? : Option Expr := none) (fresh := true) : TacticM Expr :=
  withMainContext do
    let ty ← match ty? with | some ty => pure ty | none => inferType pf
    let ctx ← getLCtx
    let n := if fresh then ctx.getUnusedName n else n
    let g ← (← getMainGoal).assert n ty pf
    let (id, g) ← g.intro1P
    replaceMainGoal [g]
    return mkFVar id

private def discard (ids : Array FVarId) : TacticM Unit := do
  replaceMainGoal [← (← getMainGoal).tryClearMany ids]

private def reserveName (n : Name) : TacticM Unit := withMainContext do
  if (← getLCtx).findFromUserName? n |>.isSome then
    throwError "name {n} is already in use"

private def takeNamedBinder (c : StepCursor) : Option NamedBinder × StepCursor :=
  let (next, names) := c.names.consume?
  (next, { c with names })

private def bindResultAlias (c : StepCursor) (runTy value : Expr) :
    TacticM (StepCursor × Expr × Expr) :=
  withMainContext do
    let valueTy ← inferType value
    if valueTy.isConstOf ``Unit then return (c, runTy, value)
    let (slot?, c) := takeNamedBinder c
    match slot? with
    | none => return (c, runTy, value)
    | some binder =>
      match binder with
      | .discard => return (c, runTy, value)
      | .keep name =>
        reserveName name
        let goal ← (← getMainGoal).define name valueTy value
        let (aliasId, goal) ← goal.intro1P
        let alias := mkFVar aliasId
        replaceMainGoal [goal]
        return (c, ← bindName value alias runTy, alias)

private def addOffset (base off : Expr) : MetaM Expr :=
  mkAppM ``HAdd.hAdd #[base, off]

private def readAt (read : Name) (pre ptr off : Expr) : MetaM Expr := do
  mkAppM read #[pre, ← addOffset ptr off]

private def getterValue? (op pre : Expr) : MetaM (Option Expr) := do
  let some (.str ns field) := op.getAppFn.constName? | return none
  unless field.startsWith "get_" && op.getAppNumArgs == 1 do return none
  let readName := ns.str "read"
  let projName := ns.str (field.drop 4).toString
  unless (← getEnv).contains readName && (← getEnv).contains projName do return none
  return some (mkApp (mkConst projName) (mkApp2 (mkConst readName) pre op.appArg!))

private def namedResultValue? (op pre lhs : Expr) : MetaM (Option Expr) := do
  let explicit? :=
    if lhs.appFn!.isApp then
      let k := lhs.appFn!.appFn!
      if k.isFVar || k.isLambda then some lhs.appFn!.appArg! else none
    else none
  if explicit?.isSome then return explicit?
  let op := head op
  if (bind? op).isSome || op.isIte || op.isDIte then return none
  if let some value ← getterValue? op pre then return some value
  match op.getAppFn.constName? with
  | some ``Pure.pure => return some op.getAppArgs.back!
  | some ``SolanaM.pure => return some op.getAppArgs.back!
  | some ``loadU8 => return some (← readAt ``SvmState.readU8 pre (op.getArg! 0) (op.getArg! 1))
  | some ``loadU16 => return some (← readAt ``SvmState.readU16 pre (op.getArg! 0) (op.getArg! 1))
  | some ``loadU32 => return some (← readAt ``SvmState.readU32 pre (op.getArg! 0) (op.getArg! 1))
  | some ``loadU64 => return some (← readAt ``SvmState.readU64 pre (op.getArg! 0) (op.getArg! 1))
  | some ``ConstructiveAuto.loadI64 =>
      return some (← mkAppM ``UInt64.toInt64 #[← readAt ``SvmState.readU64 pre (op.getArg! 0) (op.getArg! 1)])
  | some ``checkedAdd64 => return some (← mkAppM ``HAdd.hAdd #[op.getArg! 0, op.getArg! 1])
  | some ``checkedAdd64Err => return some (← mkAppM ``HAdd.hAdd #[op.getArg! 0, op.getArg! 1])
  | some ``checkedSub64 => return some (← mkAppM ``HSub.hSub #[op.getArg! 0, op.getArg! 1])
  | some ``checkedSub64Err => return some (← mkAppM ``HSub.hSub #[op.getArg! 0, op.getArg! 1])
  | some ``checkedMul64 => return some (← mkAppM ``HMul.hMul #[op.getArg! 0, op.getArg! 1])
  | some ``checkedDiv64 => return some (← mkAppM ``HDiv.hDiv #[op.getArg! 0, op.getArg! 1])
  | _ => return none

private def addNamedFact (c : StepCursor) (base : Name) (pf ty : Expr) :
    TacticM (StepCursor × Expr) := do
  let (slot?, c) := takeNamedBinder c
  match slot? with
  | none =>
    let h ← addHyp base pf
    return (c, h)
  | some binder =>
    match binder with
    | .discard => return (c, pf)
    | .keep name =>
      reserveName name
      let h ← addHyp name pf (some ty) false
      return (c, h)

private def normalizedFact (pf ty : Expr) : MetaM Expr := do
  if let some (_, b, rhs) := ty.eq? then
    if rhs.isConstOf ``Bool.true then
      let rule? := if b.isAppOf ``Decidable.decide then some ``require_decide
        else if b.isAppOf ``BEq.beq then some ``require_beq
        else if b.isAppOf ``bne then some ``require_bne else none
      if let some rule := rule? then
        if let some h ← observing? (mkAppM rule #[pf]) then return h
  return pf

private def saturationLaw? (e : Expr) : Option Expr := do
  if e.isAppOfArity ``satAdd64 2 then return mkAppN (mkConst ``satAdd64_toNat) e.getAppArgs
  if e.isAppOfArity ``satSub64 2 then return mkAppN (mkConst ``satSub64_toNat) e.getAppArgs
  none

/-- Rewrite just the natural RHS with earlier exact word equations, including across resumed calls. -/
private def natEquation (pf : Expr) (name : Name) (keep : Bool) : TacticM Unit := withMainContext do
  let some (_, lhs, rhs) := (← inferType pf).eq? | return
  unless lhs.isAppOfArity ``UInt64.toNat 1 do return
  let rewriteWord : Simp.Simproc := fun e => do
    if e.isAppOfArity ``UInt64.toNat 1 then
      if let some proof := saturationLaw? e.appArg! then
        return .visit { expr := (← inferType proof).appArg!, proof? := proof }
      let fact ← (← getLCtx).findDeclRevM? fun d => do
        let some (_, word, value) := d.type.eq? | return none
        return if word == e && word != value then some (value, d.toExpr) else none
      if let some (value, proof) := fact then return .done { expr := value, proof? := proof }
    return .continue
  let ctx ← Simp.mkContext { zeta := false } (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← Simp.main rhs ctx (methods := { pre := rewriteWord })
  let eq ← if result.expr != rhs then mkEqTrans pf (← result.getProof) else pure pf
  if keep || result.expr != rhs then
    let _ ← addHyp name eq
  let bound ← mkAppM ``natResultBound #[eq]
  let ty ← inferType bound
  unless (← getLCtx).any (·.type == ty) do
    let _ ← addHyp `hbound bound

private partial def commitFacts (c : StepCursor) (facts : List (Name × Expr × Expr)) :
    TacticM StepCursor := do
  match facts with
  | [] => pure c
  | (name, factPf, factTy) :: rest =>
    let (c, h) ← addNamedFact c name factPf factTy
    if let some (_, factLhs, factRhs) := factTy.eq? then
      if factLhs.isAppOfArity ``Bool.not 1 && factRhs.isConstOf ``Bool.true then
        let _ ← addHyp `hnot (← mkAppM ``require_not #[h])
        pure ()
      if factLhs.isAppOfArity ``UInt64.toNat 1 then natEquation h `hnat false
    commitFacts c rest

/-- Saturating arithmetic is a pure expression. Inspect consumed arguments, including a returned value. -/
private def saturationFacts (op : Expr) : TacticM Unit := do
  op.forEach fun e => do
    if e.hasLooseBVars then return
    let some pf := saturationLaw? e | return
    withMainContext do
      let ty ← inferType pf
      unless (← getLCtx).any (·.type == ty) do
        let _ ← addHyp `hsat pf
        natEquation pf `hnat false

private def isRoom (ty : Expr) : Bool :=
  ty.isAppOfArity ``StackRoom 2 || ty.isAppOfArity ``PeelFrameAuto.StackRoom 2

private def roomAt? (s : Expr) : MetaM (Option Expr) := do
  return ← (← getLCtx).findDeclRevM? fun d => do
    unless isRoom d.type do return none
    if ← withReducible (isDefEq (d.type.getArg! 0) s) then return some d.toExpr
    return none

private def roomBound? (room : Option Expr) (ty : Expr) : MetaM (Option Expr) := do
  let some hr := room | return none
  unless ty.isAppOfArity ``LE.le 4 && ty.getArg! 0 == mkConst ``Nat do return none
  let lo ← mkAppM ``And.left #[hr]
  let loTy ← inferType lo
  unless ← isDefEq loTy.appArg! ty.appArg! do return none
  let bound ← mkLe (ty.getArg! 2) (loTy.getArg! 2)
  unless ← isDefEq (← mkDecide bound) (mkConst ``Bool.true) do return none
  return some (← mkAppM ``Nat.le_trans #[← mkDecideProof bound, lo])

/-- A speculative discharge commits only a finished proof in the current context. -/
private def checkedClose (g : MVarId) (attempt : TacticM Bool) : TacticM Bool := do
  let saved ← saveState
  let count := (← Core.getMessageLog).toList.length
  if (← withoutRecover (observing? attempt)) == some true then
    let pf ← instantiateMVars (mkMVar g)
    if !pf.hasSorry && !pf.hasMVar && (← Core.getMessageLog).toList.length == count then return true
  saved.restore
  return false

/-- Most rules have just one explicit argument. For stack rules (and user specs), match the
run first, then discharge the instantiated premises or return them as ordinary Lean goals. -/
private def applyRule (rule : Rule) (run : Expr) (room : Option Expr) : TacticM Expr := do
  let lemma ← mkConstWithFreshMVarLevels rule.thm
  let (xs, bis, _) ← forallMetaTelescope (← inferType lemma)
  let last := xs.back!
  unless ← isDefEq (← inferType last) (← inferType run) do
    throwError "step rule {rule.thm} does not match {← inferType run}"
  last.mvarId!.assign run
  let mut j := 0
  for i in [:xs.size - 1] do
    let x := xs[i]!
    if ← x.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType x)
    if bis[i]! == .instImplicit then
      x.mvarId!.assign (← synthInstance ty)
    else if bis[i]! == .default then
      if let some arg := rule.args[j]? then
        unless ← isDefEq (← inferType arg) ty do throwError "invalid premise for {rule.thm}"
        x.mvarId!.assign arg
        j := j + 1
      else
        let goal ← mkFreshExprSyntheticOpaqueMVar ty
        if let some proof ← roomBound? room ty then goal.mvarId!.assign proof
        else unless ← checkedClose goal.mvarId! (Engine.closeSide goal.mvarId!) do appendGoals [goal.mvarId!]
        x.mvarId!.assign goal
  for x in xs do
    unless ← x.mvarId!.isAssigned do throwError "could not infer a parameter of step rule {rule.thm}"
  instantiateMVars (mkAppN lemma xs)

/-- The exact-memory leaf of a zero-stack setter, read off the post-state fact its step rule emitted. -/
private def setterLeaf? (pf ty : Expr) : MetaM (Option Expr) := do
  let some (_, lhs, rhs) := ty.eq? | return none
  let lemma? := match rhs.getAppFn.constName?, lhs.getAppFn.constName? with
    | some ``SvmState.writeU8, _ => some ``SetterFrame.of_writeU8
    | some ``SvmState.writeU16, _ => some ``SetterFrame.of_writeU16
    | some ``SvmState.writeU32, _ => some ``SetterFrame.of_writeU32
    | some ``SvmState.writeU64, _ => some ``SetterFrame.of_writeU64
    | some ``writePubkey, _ => some ``SetterFrame.of_writePubkey
    | _, some ``pubkeyCopy => some ``SetterFrame.of_pubkeyCopy
    | _, _ => none
  let some lemma := lemma? | return none
  try
    return some (← mkAppM lemma #[pf])
  catch _ =>
    return none

/-- Extend the room-free accumulator in lockstep with the `StepFrame` one. Any other write ends it. -/
private def setPure (c : StepCursor) (leaf : Expr) (pureLeaf : Option Expr) (emptyWall : Expr → Bool) :
    TacticM (Option Expr) := withMainContext do
  let some name := c.pureName | return none
  let some exact := pureLeaf | return none
  let leafTy ← inferType leaf
  let exactTy ← inferType exact
  unless (← isDefEq (exactTy.getArg! 0) (leafTy.getArg! 0)) && (← isDefEq (exactTy.getArg! 1) (leafTy.getArg! 2)) &&
      (← isDefEq exactTy.appArg! leafTy.appArg!) do
    return none
  let pf ← match c.frame, c.pure with
    | none, _ => pure exact
    | some prev, some acc => do
      let rule := if emptyWall (← inferType prev) then ``SetterFrame.transLeft
        else if emptyWall leafTy then ``SetterFrame.transRight else ``SetterFrame.trans
      mkAppM rule #[acc, exact]
    | some _, none => return none
  some <$> addHyp name pf (some (← Core.betaReduce (← inferType pf))) false

private def setFrame (c : StepCursor) (leaf : Expr) (pureLeaf : Option Expr := none) :
    TacticM StepCursor := withMainContext do
  let emptyWall (ty : Expr) :=
    let w := ty.getArg! 0
    w.isLambda && w.bindingBody!.isConstOf ``False
  let fr ← match c.frame with
    | some prev => do
      let leafTy ← inferType leaf
      let rule := if emptyWall (← inferType prev) then ``transStackLeft
        else if emptyWall leafTy then ``transStackRight else ``StepFrame.trans
      mkAppM rule #[prev, leaf]
    | none => pure leaf
  let ty ← Core.betaReduce (← inferType fr)
  let cost := ty.getArg! 1
  let cost ← if !cost.hasFVar then whnfD cost else pure cost
  let frame ← addHyp c.frameName fr (some (mkAppN ty.getAppFn (ty.getAppArgs.set! 1 cost))) false
  let room ← match c.room with
    | none => pure none
    | some hr => do
      let pf ← mkAppM ``remainingRoom #[hr, leaf]
      let ty ← inferType pf
      let n := (← inferType hr).appArg!
      let spent := (← inferType leaf).getArg! 1
      let budget ← if ← isDefEq spent (mkNatLit 0) then pure n
        else if !ty.appArg!.hasFVar then whnfD ty.appArg! else pure ty.appArg!
      some <$> addHyp `hroom pf (some (mkApp ty.appFn! budget)) false
  let exact ← setPure c leaf pureLeaf emptyWall
  return { c with frame := frame, room, pure := exact }

/-- Use the generated record law when the corresponding span is available in the context. -/
private def recordUpdate? (op pre eq ty : Expr) : TacticM (Option (Expr × Expr)) := do
  let some (.str ns field) := op.getAppFn.constName? | return none
  unless field.startsWith "set_" && op.getAppNumArgs == 2 do return none
  let law := ns.str (field ++ "_read")
  unless (← getEnv).contains law && (← getEnv).contains (ns.str "size") do return none
  let some (α, _, w) := ty.eq? | return none
  unless α.isConstOf ``SvmState do return none
  let base := op.getArg! 0
  let validity := mkApp2 (mkConst ``SpanValid) base (mkConst (ns.str "size"))
  let some hv ← (← getLCtx).findDeclRevM? (fun d => do
    unless d.type.isAppOf ``SpanValid do return none
    if ← isDefEq d.type validity then return some d.toExpr
    return none) | return none
  let actual := mkApp op pre
  let ok ← mkAppM ``SvmStep.ok #[mkConst ``Unit.unit, w]
  unless ← isDefEq actual ok do return none
  let writes := mkExpectedPropHint (← mkEqRefl ok) (← mkEq actual ok)
  let run ← mkAppM ``setRun #[writes, eq]
  let pf ← mkAppM law (op.getAppArgs ++ #[hv, run])
  return some (pf, ← inferType pf)

/-- Eliminate only outer existentials. Project the right-associated conjunction without running
a tactic on its contents. Its last leaf is always the continuation, even if earlier leaves are runs. -/
private partial def unpack (c : StepCursor) (op pre pf ty : Expr) (fact : Name)
    (temps : Array FVarId := #[]) : TacticM StepCursor := withMainContext do
  if ty.isAppOfArity ``Exists 2 then
    let α := ty.getArg! 0
    let pred := ty.appArg!
    let suggested := if α.isConstOf ``SvmState then `st else if pred.isLambda then pred.bindingName! else `v
    let name := (← getLCtx).getUnusedName suggested
    let g ← getMainGoal
    let target ← g.getType
    unless ← isProp target do throwError "eliminating a successful intermediate state requires a proposition goal"
    let kTy := Expr.forallE name α (.forallE `facts (mkApp pred (.bvar 0)).headBeta target .default) .default
    let k ← mkFreshExprSyntheticOpaqueMVar kTy
    g.assign (mkApp5 (mkConst ``Exists.elim [← getLevel α]) α pred target pf k)
    let (_, g) ← k.mvarId!.intro name
    let (h, g) ← g.intro `facts
    replaceMainGoal [g]
    return ← g.withContext do unpack c op pre (mkFVar h) (← h.getType) fact (temps.push h)
  let mut p := pf
  let mut body := ty
  let mut pendingFacts : Array (Name × Expr × Expr) := #[]
  let mut frame := none
  let mut sym := none
  let mut pureLeaf := none
  while body.isAppOfArity ``And 2 do
    let a := body.getArg! 0
    let b := body.appArg!
    let left := mkApp3 (mkConst ``And.left) a b p
    if a.isAppOfArity ``StepFrame 4 then frame := some left
    else if a.isAppOfArity ``SymFrame 3 then sym := some left
    else if a.isAppOfArity ``StackStep 3 && sym.isSome then
      frame := some (← mkAppM ``StepFrame.of_symexec #[sym.get!, left])
    else
      -- Keep the two legacy hdiv names per division when adding the natural positivity fact.
      let label := if fact == `hdiv && a.isAppOf ``LT.lt then `hdivPos else fact
      if c.pureName.isSome && pureLeaf.isNone then pureLeaf ← setterLeaf? left a
      let factPf ← normalizedFact left a
      let factTy ← inferType factPf
      pendingFacts := pendingFacts.push (label, factPf, factTy)
      if let some update := ← recordUpdate? op pre left a then
        pendingFacts := pendingFacts.push (`hupdate, update.1, update.2)
    p := mkApp3 (mkConst ``And.right) a b p
    body := b
  let some (_, lhs, rhs) := body.eq? | throwError "step spec must end in a successful continuation"
  unless rhs.isAppOfArity ``SvmStep.ok 3 && lhs.isApp do throwError "expected a continuation run"
  let mut c := c
  let mut runTy := mkApp2 body.appFn!.appFn! (mkApp (head lhs.appFn!) lhs.appArg!) rhs
  let mut facts := pendingFacts
  if let some value ← namedResultValue? op pre lhs then
    if !(← inferType value).isConstOf ``Unit then
      let (c', runTy', value') ← bindResultAlias c runTy value
      c := c'
      runTy := runTy'
      facts ← facts.mapM fun (name, factPf, factTy) => do
        return (name, factPf, ← bindName value value' factTy)
  if let some fr := frame then
    let ty ← inferType fr
    unless (← isDefEq (ty.getArg! 2) pre) && (← isDefEq ty.appArg! lhs.appArg!) do
      throwError "step frame endpoints must match the peeled action"
  else unless ← isDefEq pre lhs.appArg! do
    throwError "a state-changing step spec must include a StepFrame"
  let cCommitted ← commitFacts c facts.toList
  let c' ← if let some leaf := frame then setFrame cCommitted leaf pureLeaf else pure cCommitted
  let run ← addHyp (← c'.run.getUserName) p (some runTy) false
  let mut old := temps.push cCommitted.run
  if cCommitted.frame != c'.frame then
    if let some fr := cCommitted.frame then old := old.push (Expr.fvarId! fr)
    if let some hr := cCommitted.room then
      if cCommitted.initialRoom != some hr then old := old.push (Expr.fvarId! hr)
    if let some acc := cCommitted.pure then old := old.push (Expr.fvarId! acc)
  if c.names.binders.isEmpty then discard old
  return { c' with run := Expr.fvarId! run, advanced := true }

private def finish (c : StepCursor) : TacticM StepCursor := withMainContext do
  let facts ← mkAppM ``step_final #[mkFVar c.run]
  let val ← mkAppM ``And.left #[facts]
  let some (ty, a, b) := (← inferType val).eq? | unreachable!
  unless a == b do
    let _ ← addHyp `hret val
    if ty.isConstOf ``UInt64 then natEquation (← mkCongrArg (mkConst ``UInt64.toNat) val) `hretNat true
  let eq ← addHyp `hpost (← mkAppM ``And.right #[facts])
  let frame ← withMainContext do
    let pf ← if let some fr := c.frame then mkAppM ``frameAtPost #[fr, eq]
      else mkAppM ``StepFrame.of_eq #[eq, .lam `_ (mkConst ``Ptr) (mkConst ``False) .default, mkNatLit 0]
    addHyp c.frameName pf none false
  let room ← withMainContext do
    if let some hr := c.room then return some (← addHyp `hroom (← mkAppM ``roomAtPost #[hr, eq]) none false)
    return none
  let exact ← withMainContext do
    let some name := c.pureName | return none
    let wall := Expr.lam `_ (mkConst ``Ptr) (mkConst ``False) .default
    let pf ← match c.frame, c.pure with
      | none, _ => mkAppM ``SetterFrame.of_eq #[eq, wall]
      | some _, some acc => mkAppM ``SetterFrame.atPost #[acc, eq]
      | some _, none => return none
    return some (← addHyp name pf none false)
  let mut old := #[c.run]
  if let some acc := c.pure then old := old.push (Expr.fvarId! acc)
  if let some fr := c.frame then old := old.push (Expr.fvarId! fr)
  if let some hr := c.room then
    if c.initialRoom != some hr then old := old.push (Expr.fvarId! hr)
  if c.names.binders.isEmpty then discard old
  return { c with frame := frame, room, pure := exact, advanced := true }

private inductive Mode where
  | one | body | branches | loops
  deriving BEq

private def loopRule? (op : Expr) : Option Rule := do
  match op.getAppFn.constName? with
  | some ``arrayForAll => return ⟨``step_arrayForAll, `hall, #[]⟩
  | some ``arrayFindFirst => return ⟨``step_arrayFindFirst, `hfind, #[]⟩
  | some ``arrayFold => return ⟨``step_arrayFold, `hfold, #[]⟩
  | some ``HandlerWireAuto.parseAccounts => return ⟨``step_parseAccounts, `hparsed, #[]⟩
  | some ``ConstructiveChainAuto.checkHeader => return ⟨``step_bind_assoc, `hheader, #[]⟩
  | _ => none

private partial def drive (c : StepCursor) (mode : Mode) : TacticM StepCursor := withMainContext do
  let run := mkFVar c.run
  let some (_, lhs, _) := (head (← instantiateMVars (← c.run.getType))).eq? | throwError "expected a run equation"
  let fn := head lhs.appFn!
  let bound := bind? fn
  let op := head (bound.map (·.1) |>.getD fn)
  if bound.isNone && (op.isAppOf ``Pure.pure || op.isAppOf ``SolanaM.pure) then
    saturationFacts op
    return ← finish c
  if op.isIte || op.isDIte then saturationFacts (op.getArg! 1)
  let next? ← if op.isAppOf ``ite then do
    if let some rule ← guardRule? op then
      if bound.isSome then
        let dist ← mkAppM ``step_if_bind #[run]
        let some (_, left, _) := (← inferType dist).eq? | unreachable!
        let some rule ← guardRule? left.appFn! | unreachable!
        pure (some (rule, dist))
      else pure (some (rule, run))
    else pure none
  else if (bind? op).isSome then
    pure (some (⟨``step_bind_assoc, `hstep, #[]⟩, run))
  else if let some rule := (← lookup c.rules op) <|> (if mode == Mode.loops then loopRule? op else none) then
    let h ← if bound.isNone then mkAppM ``step_terminal #[run] else pure run
    pure (some (rule, h))
  else pure none
  let some (rule, h) := next? | return c
  unless rule.thm == ``step_bind_assoc || op.isAppOf ``ite do saturationFacts op
  let pf ← applyRule rule h c.room
  let next ← unpack c op lhs.appArg! pf (← inferType pf) rule.fact
  if mode == Mode.one && rule.thm != ``step_bind_assoc then return next
  drive next mode

/-- Select the control operation at the execution cursor. A later match in a continuation
or in a returned data value must never select the branch to split. -/
private def splitRun (id : FVarId) (op : Expr) : TacticM (Option (List MVarId)) := do
  let g ← getMainGoal
  if op.isIte || op.isDIte then
    let name := (← getLCtx).getUnusedName `hbranch
    let (yes, no) ← g.byCasesDec (op.getArg! 1) (op.getArg! 2) name
    return some [← simpIfLocalDecl yes.mvarId id (useNewSemantics := true),
      ← simpIfLocalDecl no.mvarId id (useNewSemantics := true)]
  if let some matcher ← matchMatcherApp? op then
    for discr in matcher.discrs do saturationFacts discr
    let (deps, goal) ← (← getMainGoal).revert #[id]
    let arms ← Split.splitMatch goal op
    return some (← arms.mapM fun arm => return (← arm.introNP deps.size).2)
  return none

private def pruneInconsistent (g : MVarId) : TacticM Bool :=
  checkedClose g (withReducible (g.contradictionCore { useDecide := false, emptyType := false }))

private partial def peel (h : Ident) (room frame : Option Ident) (mode : Mode)
    (branched := false) (names : NamedPlan := {}) (memName : Name := `hmem)
    (pureName : Option Name := none) : TacticM Unit :=
    withMainContext do
  let id ← getFVarId h
  let some (_, lhs, rhs) := (head (← instantiateMVars (← id.getType))).eq?
    | throwError "expected a successful SolanaM run"
  unless lhs.isApp && rhs.isAppOfArity ``SvmStep.ok 3 do throwError "expected a successful SolanaM run"
  let s := lhs.appArg!
  let name := (frame.map (·.getId)).getD `hframe
  let prev := (← getLCtx).findFromUserName? name
  let fr := prev.bind fun d =>
    if d.type.isAppOfArity ``StepFrame 4 && d.type.appArg! == s then some d.toExpr else none
  if frame.isSome && prev.isSome && fr.isNone then
    throwError "existing accumulator {name} must be a StepFrame ending at the current state"
  let ctx ← getLCtx
  let name := if fr.isNone then ctx.getUnusedName name else name
  let start ← match fr with
    | some f => do pure ((← inferType f).getArg! 2)
    | none => pure s
  let supplied ← room.mapM fun r => mkFVar <$> getFVarId r
  let mut hr ← roomAt? s
  let mut initRoom ← roomAt? start
  if let some h := supplied then
    let ty ← inferType h
    unless isRoom ty do throwError "expected a StackRoom hypothesis"
    if ← isDefEq (ty.getArg! 0) s then hr := some h
    else if ← isDefEq (ty.getArg! 0) start then initRoom := some h
    else throwError "StackRoom must describe the current state or the start of the accumulator"
  if start == s then initRoom := hr
  if hr.isNone then
    if let some f := fr then
      if let some initial := initRoom then hr := some (← mkAppM ``remainingRoom #[initial, f])
  let env ← getEnv
  -- Lean initializes attributes at import time. The defining module can already use the core rules.
  let rules := if isAttribute env `svm_step_spec then specs.getState env else coreSpecs
  -- Exact setter frames are tracked only when no budget is available, so every room path is unchanged.
  let pureName := if initRoom.isNone then pureName else none
  let resumed := match pureName, fr with
    | some pn, some _ => (ctx.findFromUserName? pn).bind fun d =>
      if d.type.isAppOfArity ``SetterFrame 3 && d.type.appArg! == s && d.type.getArg! 1 == start then
        some d.toExpr
      else none
    | _, _ => none
  let c ← drive ⟨rules, id, fr, hr, name, memName, hr, initRoom, names, branched, pureName, resumed⟩ mode
  if mode == Mode.branches || mode == Mode.loops then
    let handled ← withMainContext do
      if c.advanced && (← pruneInconsistent (← getMainGoal)) then
        replaceMainGoal []
        return true
      unless (← getLCtx).contains c.run do return false
      let some (_, lhs, _) := (head (← instantiateMVars (← c.run.getType))).eq? | return false
      let fn := head lhs.appFn!
      if let some fails ← fails? fn then
        let bad ← mkAppM ``impossibleRun #[fails, mkFVar c.run]
        (← getMainGoal).assign (← mkFalseElim (← getMainTarget) bad)
        replaceMainGoal []
        return true
      let op := head ((bind? fn).map (·.1) |>.getD fn)
      if (head (mkApp op lhs.appArg!)).isAppOfArity ``SvmStep.err 3 then
        let bad ← mkAppM ``errNotOk #[mkFVar c.run]
        (← getMainGoal).assign (← mkFalseElim (← getMainTarget) bad)
        replaceMainGoal []
        return true
      let some arms ← withoutRecover (splitRun c.run op) | return false
      let side := (← getGoals).tail!
      let mut remaining := []
      for g in arms do
        setGoals [g]
        unless ← pruneInconsistent g do
          peel h room (some (mkIdent name)) mode true c.names c.memName c.pureName
          remaining := remaining ++ (← getGoals)
      setGoals (remaining ++ side)
      return true
    if handled then return
  unless c.advanced do
    if mode == Mode.one then throwErrorAt h "no straight-line step at this boundary"
    return
  let wall := Expr.lam `_ (mkConst ``Ptr) (mkConst ``False) .default
  let fr ← withMainContext do
    match c.frame with
    | some fr => pure fr
    | none => addHyp name (← mkAppM ``StepFrame.refl #[wall, mkNatLit 0, s])
  let exact ← withMainContext do
    match c.pureName, c.frame with
    | some pn, none => some <$> addHyp pn (← mkAppM ``SetterFrame.refl #[wall, s]) none false
    | _, _ => pure c.pure
  -- Each new hypothesis changes the goal, so the frame is assembled in the context that contains them.
  withMainContext do
    if let some hr := c.frameRoom then
      let mem ← mkAppM ``StepFrame.to_memStackOr #[fr, ← mkAppM ``And.right #[hr]]
      let _ ← addHyp c.memName mem none false
      pure ()
    else if let some acc := exact then
      let _ ← addHyp c.memName (← mkAppM ``SetterFrame.toMemStackOr #[acc]) none false
      pure ()

/-- Peel one recognized action, leaving the residual run under the same name. -/
syntax "svm_step_one " ident (" using " ident)? (" with " ident)? : tactic

/-- Peel the straight-line prefix and expose the accumulated frame at the stopping state. -/
syntax "svm_peel_body " ident (" using " ident)? (" with " ident)? : tactic

/-- Peel every successful control-flow arm, retaining its local arithmetic, room and frame facts. -/
syntax "svm_peel_branches " ident (" using " ident)? (" with " ident)? : tactic

/-- Include read-only bounded scans and the checked wire-account prefix in branch peeling. -/
syntax "svm_peel_loop " ident (" using " ident)? (" with " ident)? : tactic

declare_syntax_cat svmNamedBinder
syntax ident : svmNamedBinder
syntax "_" : svmNamedBinder

/-- Peel the straight-line prefix while naming returned values and emitted facts in order. -/
syntax "svm_peel_named " ident " as " "[" sepBy(svmNamedBinder, ",") "]"
    (" using " ident)? (" with " ident)? : tactic

/-- Like `svm_peel_named`, but split surviving `if`/`match` arms and continue through the join. -/
syntax "svm_peel_named_branches " ident " as " "[" sepBy(svmNamedBinder, ",") "]"
    (" using " ident)? (" with " ident)? : tactic

/-- Like `svm_peel_named_branches`, with array scans and wire parsing enabled. -/
syntax "svm_peel_named_loop " ident " as " "[" sepBy(svmNamedBinder, ",") "]"
    (" using " ident)? (" with " ident)? : tactic

/-- Peel a straight-line write prefix and keep a single named `MemStackOr` hypothesis. With no `StackRoom`
in scope, a chain whose only writes are `writeU8`/`writeU16`/`writeU32`/`writeU64`/pubkey setters still
yields it, through the exact `SetterFrame` accumulator `<frame>_pure`. -/
syntax "svm_struct_writes " ident (" using " ident)? " with " ident : tactic

/-- Peel a write chain, bind the frame, then continue with the remaining proof script. -/
syntax "svm_field_chain " ident (" using " ident)? " with " ident " => " tacticSeq : tactic

/-- Close typed or raw readback goals from local frame and geometry facts. -/
syntax "svm_read_frame" : tactic

/-- Alias for `svm_read_frame`, kept for proof scripts that emphasize disjointness transport. -/
syntax "svm_disjoint_reads" : tactic

private def parseNamedBinders (bs : Array Syntax) : NamedPlan :=
  { binders := bs.map fun b =>
      match b with
      | `(svmNamedBinder| $id:ident) => NamedBinder.keep id.getId.eraseMacroScopes
      | `(svmNamedBinder| _) => NamedBinder.discard
      | _ => NamedBinder.discard }

private def frameStepName (frame : Name) : Name :=
  Name.mkSimple (frame.toString ++ "_step")

private def clearNamedMem? (name : Name) : TacticM Unit := withMainContext do
  let some decl := (← getLCtx).findFromUserName? name | return
  unless decl.type.isAppOfArity ``MemStackOr 3 do
    throwError "existing hypothesis {name} is not a MemStackOr accumulator"
  replaceMainGoal [← (← getMainGoal).tryClear decl.fvarId]

private def ensureNamedMem (name : Name) : TacticM Unit := withMainContext do
  let some decl := (← getLCtx).findFromUserName? name
    | throwError "expected {name} : MemStackOr ..., provide or resume a StackRoom budget"
  unless decl.type.isAppOfArity ``MemStackOr 3 do
    throwError "expected {name} : MemStackOr ..."

private def peelNamed (h : Ident) (bs : Array Syntax) (room frame : Option Ident)
    (mode : Mode) : TacticM Unit := do
  let memName := (frame.map (·.getId)).getD `hFrame
  let wantMem := room.isSome || frame.isSome
  let step := mkIdent (frameStepName memName)
  clearNamedMem? memName
  let pureName := if wantMem then some (Name.mkSimple (memName.toString ++ "_pure")) else none
  peel h room (some step) mode false (parseNamedBinders bs) memName pureName
  if wantMem then ensureNamedMem memName

elab_rules : tactic
  | `(tactic| svm_step_one $h $[using $room]? $[with $fr]?) => do
    peel h room fr Mode.one
  | `(tactic| svm_peel_body $h $[using $room]? $[with $fr]?) => do
    peel h room fr Mode.body
  | `(tactic| svm_peel_branches $h $[using $room]? $[with $fr]?) => do
    peel h room fr Mode.branches
  | `(tactic| svm_peel_loop $h $[using $room]? $[with $fr]?) => do
    peel h room fr Mode.loops
  | `(tactic| svm_peel_named $h as [$bs,*] $[using $room]? $[with $fr]?) => do
    peelNamed h bs room fr Mode.body
  | `(tactic| svm_peel_named_branches $h as [$bs,*] $[using $room]? $[with $fr]?) => do
    peelNamed h bs room fr Mode.branches
  | `(tactic| svm_peel_named_loop $h as [$bs,*] $[using $room]? $[with $fr]?) => do
    peelNamed h bs room fr Mode.loops
  | `(tactic| svm_struct_writes $h $[using $room]? with $fr) => do
    evalTactic (← `(tactic| svm_peel_named $h as [] $[using $room]? with $fr))
  | `(tactic| svm_field_chain $h $[using $room]? with $fr => $body:tacticSeq) => do
    evalTactic (← `(tactic| svm_peel_named $h as [] $[using $room]? with $fr))
    evalTactic body
  | `(tactic| svm_read_frame) => do
    evalTactic (← `(tactic| svm_field_eq))
  | `(tactic| svm_disjoint_reads) => do
    evalTactic (← `(tactic| svm_field_eq))

namespace SelfTest

svm_struct Counter where
  | tag : u8
  | balance : u64

svm_struct Cell where
  | flag : u8
  | amount : u64
  | spare : u32

def copyFlag (p src : UInt64) : SolanaM UInt64 := do
  let flag ← Cell.get_flag p
  SolanaM.require (flag == 0) 1
  let delta ← loadU64 src 0
  pure delta

def touchCell (p src : UInt64) : SolanaM UInt64 := do
  let amount ← Cell.get_amount p
  let delta ← loadU64 src 0
  let sum ← checkedAdd64 amount delta
  Cell.set_amount p sum
  Cell.set_flag p 7
  pure sum

def divideEcho (a b : UInt64) : SolanaM UInt64 := do
  let quotient ← checkedDiv64 a b
  pure quotient

local elab "check_named_budget " proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  withoutRecover (evalTactic proof)
  let used := (← IO.getNumHeartbeats) - start
  unless (← getGoals).isEmpty do throwError "named benchmark left open goals"
  if used ≥ 2000 * 1000 then throwError "named benchmark used {used} raw heartbeats (limit 2000000)"
  logInfo m!"named peel handler: {used / 1000} heartbeats ({used} raw)"

private theorem namedCopyFlag {p src q : UInt64} {s t : SvmState} {n : Nat}
    (room : StackRoom s n) (run : copyFlag p src s = .ok q t) :
    (Cell.read s p).flag = 0 ∧ q = s.readU64 (src + 0) ∧ t = s ∧ StackRoom t n ∧
      MemStackOr s t (fun _ => False) := by
  check_named_budget
    unfold copyFlag at run
    svm_peel_named run as [flag, okFlag, delta] using room with frame
    refine ⟨?_, ?_, hpost, hroom, frame⟩
    · change flag = 0
      exact okFlag
    · have hdelta : delta = s.readU64 (src + 0) := by rfl
      exact hret.trans hdelta

private theorem namedCopyFlag_discard {p src q : UInt64} {s t : SvmState} {n : Nat}
    (_room : StackRoom s n) (_run : copyFlag p src s = .ok q t) : q.toNat < 2 ^ 64 := by
  unfold copyFlag at _run
  svm_peel_named _run as [_] using _room with frame
  simpa [hret] using hbound

private theorem namedDivide_alias {a b q : UInt64} {s t : SvmState}
    (_room : StackRoom s 0) (run : divideEcho a b s = .ok q t) : q.toNat = a.toNat / b.toNat := by
  unfold divideEcho at run
  svm_peel_named run as [quotient, _, hquotNat, _] using _room with frame
  have hquot : quotient.toNat = a.toNat / b.toNat := by
    exact hquotNat
  simpa [hret] using hquot

private theorem touchCell_preserves_spare {p src q : UInt64} {s t : SvmState} {n : Nat}
    (_valid : SpanValid p Cell.size) (_room : StackRoom s n)
    (_run : touchCell p src s = .ok q t) : (Cell.read t p).spare = (Cell.read s p).spare := by
  unfold touchCell at _run
  svm_struct_writes _run using _room with frame
  svm_read_frame

private theorem touchCell_preserves_spare_raw {p src q : UInt64} {s t : SvmState} {n : Nat}
    (_valid : SpanValid p Cell.size) (_room : StackRoom s n)
    (_run : touchCell p src s = .ok q t) :
    t.readU32 (p + Cell.spareOff) = s.readU32 (p + Cell.spareOff) := by
  unfold touchCell at _run
  svm_field_chain _run using _room with frame =>
    svm_disjoint_reads

/-- Zero-stack setter chain: no `StackRoom` anywhere in the context, same frame and same typed readback. -/
private theorem touchCell_bare {p src q : UInt64} {s t : SvmState}
    (_valid : SpanValid p Cell.size) (_run : touchCell p src s = .ok q t) :
    (Cell.read t p).spare = (Cell.read s p).spare ∧ (Cell.read t p).flag = 7 ∧
      MemStackOr s t (fun x => SymExec.WSpan (p + Cell.amountOff) 8 x ∨ SymExec.WSpan (p + Cell.flagOff) 1 x) ∧
      t.stackSp = s.stackSp := by
  check_named_budget
    unfold touchCell at _run
    svm_struct_writes _run with frame
    refine ⟨by svm_read_frame, ?_, frame, frame_pure.sp⟩
    rw [hpost, hupdate_1]

private theorem touchCell_bare_raw {p src q : UInt64} {s t : SvmState}
    (_valid : SpanValid p Cell.size) (_run : touchCell p src s = .ok q t) :
    t.readU32 (p + Cell.spareOff) = s.readU32 (p + Cell.spareOff) := by
  unfold touchCell at _run
  svm_field_chain _run with frame =>
    svm_disjoint_reads

/-- Every pure setter width: a 32-byte key copy, `u16`, `u32`, a pubkey store and a `u64`. -/
def stampKey (p src : UInt64) (k : Pubkey) : SolanaM Unit := do
  pubkeyCopy p src
  storeU16 p 32 5
  storeU32 p 40 6
  storePubkeyAt p 48 k
  storeU64 p 80 9

private theorem stampKey_bare {p src : UInt64} {k : Pubkey} {s t : SvmState}
    (_run : stampKey p src k s = .ok () t) :
    MemStackOr s t (fun x => (((SymExec.WSpan p 32 x ∨ SymExec.WSpan (p + 32) 2 x) ∨ SymExec.WSpan (p + 40) 4 x) ∨
      SymExec.WSpan (p + 48) 32 x) ∨ SymExec.WSpan (p + 80) 8 x) := by
  check_named_budget
    unfold stampKey at _run
    svm_struct_writes _run with frame
    exact frame

/-- A chain that spends stack is not a setter chain: with no budget it yields no frame, with one it does. -/
def scaleCell (p a b d : UInt64) : SolanaM Unit := do
  let r ← Math.mulDiv64 a b d
  Cell.set_amount p r

example {p a b d : UInt64} {s t : SvmState} {n : Nat} (_room : StackRoom s (n + 80))
    (_run : scaleCell p a b d s = .ok () t) : True := by
  fail_if_success
    have _ : MemStackOr s t (SymExec.WSpan (p + Cell.amountOff) 8) := by
      clear _room
      unfold scaleCell at _run
      svm_struct_writes _run with frame
      all_goals first | exact frame | assumption
  have _ : MemStackOr s t (SymExec.WSpan (p + Cell.amountOff) 8) := by
    unfold scaleCell at _run
    svm_struct_writes _run using _room with frame
    exact frame
  trivial

/-- Without room the frame is exactly the written spans: a written field is not transported, and the
footprint cannot be narrowed to one of the two writes. -/
example {p src q : UInt64} {s t : SvmState} (_valid : SpanValid p Cell.size)
    (_run : touchCell p src s = .ok q t) : True := by
  fail_if_success
    have : (Cell.read t p).amount = (Cell.read s p).amount := by
      unfold touchCell at _run
      svm_struct_writes _run with frame
      svm_read_frame
  fail_if_success
    have : MemStackOr s t (SymExec.WSpan (p + Cell.flagOff) 1) := by
      unfold touchCell at _run
      svm_struct_writes _run with frame
      first | exact frame | exact frame_pure.toMemStackOr | assumption
  trivial

/-- Room-free frames survive a branch: each arm keeps its own exact footprint. -/
def toggleCell (p : UInt64) (flag : Bool) : SolanaM Unit := do
  Cell.set_amount p 1
  if flag then Cell.set_flag p 2 else Cell.set_spare p 3

example {p : UInt64} {flag : Bool} {s t : SvmState} (_run : toggleCell p flag s = .ok () t) :
    MemStackOr s t (fun x => SymExec.WSpan (p + Cell.amountOff) 8 x ∨
      (SymExec.WSpan (p + Cell.flagOff) 1 x ∨ SymExec.WSpan (p + Cell.spareOff) 4 x)) := by
  unfold toggleCell at _run
  svm_peel_named_branches _run as [] with frame
  · exact frame.weaken fun x hx => hx.elim Or.inl fun h => Or.inr (Or.inl h)
  · exact frame.weaken fun x hx => hx.elim Or.inl fun h => Or.inr (Or.inr h)

/-- A peel that stops at a branch before any write still leaves the empty frame, with or without room. -/
def probeCell (p : UInt64) : SolanaM Unit := do
  let amount ← Cell.get_amount p
  if amount = 0 then Cell.set_flag p 2 else Cell.set_spare p 3

example {p : UInt64} {s t : SvmState} (_run : probeCell p s = .ok () t) : MemStackOr s s (fun _ => False) := by
  unfold probeCell at _run
  svm_struct_writes _run with frame
  exact frame

example {p : UInt64} {s t : SvmState} {n : Nat} (_room : StackRoom s n) (_run : probeCell p s = .ok () t) :
    MemStackOr s s (fun _ => False) := by
  unfold probeCell at _run
  svm_struct_writes _run using _room with frame
  exact frame

/-- A straight-line benchmark with two writes to a typed account. -/
def update (p src fee scale divisor : UInt64) : SolanaM UInt64 := do
  let tag ← Counter.get_tag p
  SolanaM.require (tag == 1) 1
  let balance ← Counter.get_balance p
  let len ← loadU16 src 0
  SolanaM.require (len != 0) 2
  let delta ← loadU64 src 8
  requirePos64 delta
  let sum ← checkedAdd64 balance delta
  let net ← checkedSub64 sum fee
  let product ← checkedMul64 net scale
  let q ← checkedDiv64 product divisor
  Counter.set_balance p q
  let version ← loadU8 src 2
  SolanaM.require (version == 3) 3
  Counter.set_tag p version
  pure q

local elab "check_body_budget " proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  withoutRecover (evalTactic proof)
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 2500 * 1000 then throwError "15-step handler used {used / 1000} heartbeats (limit 2500)"
  logInfo m!"15-step handler with record, room and memory postconditions: {used / 1000} heartbeats"

/-- Fifteen actions and a terminal return. The byte read after the first write may alias the counter. -/
theorem update_spec {p src fee scale d q : UInt64} {s t : SvmState} {n : Nat}
    (valid : SpanValid p Counter.size) (room : StackRoom s n)
    (run : update p src fee scale d s = .ok q t) :
    (Counter.read s p).tag = 1 ∧ d ≠ 0 ∧
    q = (((Counter.read s p).balance + s.readU64 (src + 8) - fee) * scale) / d ∧
    Counter.read t p = ⟨3, q⟩ ∧ StackRoom t n ∧
    MemStackOr s t (fun x => WSpan (p + Counter.balanceOff) 8 x ∨ WSpan (p + Counter.tagOff) 1 x) := by
  check_body_budget
    unfold update at run
    svm_peel_body run using room with writes
    refine ⟨hreq, hdiv, hret, ?_, hroom, hmem⟩
    rw [hpost, hupdate_1, hupdate, hret]
    simp only [hreq_3]

/-- Resume a named accumulator, charge each stack operation once, and keep the syscall readback. -/
private theorem scratch {p q d a b : UInt64} {s t : SvmState} (room : StackRoom s 80)
    (run : (do
      let n ← mulDivCeil64 a b d
      let dst ← stackAlloc 16
      memset dst 0 16
      memcpy p dst 16
      let slot ← getClockSlot
      pure (n, slot)) s = .ok (q, s.slot) t) :
    q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StackRoom t 16 ∧ t.slot = s.slot := by
  svm_step_one run using room with writes
  svm_peel_body run with writes
  exact ⟨congrArg (fun pair : UInt64 × UInt64 => pair.1.toNat) hret |>.trans hmulDiv_2, hroom, writes.slotEq⟩

/-- Failure guards in either direction are evidence. A two-way branch remains available for case analysis. -/
private theorem branchBoundary {s t : SvmState} {p q : Prop} [Decidable p] [Decidable q]
    {flag : Bool} {left right : SolanaM Unit}
    (run : (do
      unless p do SolanaM.fail 1
      if q then SolanaM.fail 2
      if flag then left else right) s = .ok () t) :
    p ∧ ¬q ∧ (if flag then left else right) s = .ok () t := by
  svm_peel_body run
  fail_if_success svm_step_one run
  exact ⟨hguard, hguard_1, run⟩

private theorem loopBoundary {n : Nat} {init r : UInt64} {body : Nat → UInt64 → SolanaM UInt64}
    {s t : SvmState} {ok : Bool}
    (run : (do
      SolanaM.require ok 1
      forRange n body init) s = .ok r t) :
    ok = true ∧ forRange n body init s = .ok r t := by
  svm_peel_body run
  fail_if_success svm_step_one run
  exact ⟨hreq, run⟩

private theorem cpiBoundary {p rc : UInt64} {s t : SvmState}
    (run : (do
      storeU64 p 0 7
      sysInvokeSignedC p 0 0 0 0) s = .ok rc t) :
    ∃ u, StepFrame (WSpan (p + 0) 8) 0 s u ∧ sysInvokeSignedC p 0 0 0 0 u = .ok rc t := by
  svm_peel_body run
  fail_if_success svm_step_one run
  exact ⟨_, hframe, run⟩

open HandlerWireAuto

/-- Check every element tag before applying a signed direction to the header balance. -/
def scanUpdate (T : WireSlotTable 2) (L : ArrayLayout) (pid delta fee : UInt64) (increase : Bool) :
    SolanaM UInt64 := do
  let views ← parseAccounts T ACC_MEM_LO
  let p := AccountView.dataPtr (views 0)
  ConstructiveChainAuto.checkHeader (views 0) (views 1) pid L.totalSizeU64 1
  arrayForAll L p fun _ elem => do
    let tag ← Counter.get_tag elem
    SolanaM.require (tag != 0) Err.invalidAccountData
  let old ← Counter.get_balance p
  let amount := satSub64 delta fee
  let q ← if increase then checkedAdd64Err old amount else checkedSub64Err old amount
  Counter.set_balance p q
  return q

local elab "check_branch_budget " proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  withoutRecover (evalTactic proof)
  let used := (← IO.getNumHeartbeats) - start
  unless (← getGoals).isEmpty do throwError "branch benchmark left open goals"
  if used ≥ 2000 * 1000 then throwError "branch benchmark used {used} raw heartbeats (limit 2000000)"
  logInfo m!"branching array handler: {used / 1000} heartbeats ({used} raw)"

theorem scanUpdate_spec {tx : WireInput} {T : WireSlotTable 2} {L : ArrayLayout}
    {pid delta fee q : UInt64} {increase : Bool} {post : SvmState}
    (bounds : tx.Bounds) (room : StackRoom tx.pre 16)
    (run : scanUpdate T L pid delta fee increase tx.pre = .ok q post) :
    ∃ views, Parsed tx T views tx.pre ∧
      let p := AccountView.dataPtr (views 0)
      let old := (Counter.read tx.pre p).balance.toNat
      (∀ i, i < L.cap → (Counter.read tx.pre (L.elemPtr p i)).tag ≠ 0) ∧
      q.toNat = (if increase then old + (delta.toNat - fee.toNat) else old - (delta.toNat - fee.toNat)) ∧
      post = tx.pre.writeU64 (p + Counter.balanceOff) q ∧ StackRoom post 16 := by
  check_branch_budget
    unfold scanUpdate at run
    svm_peel_loop run using room
    all_goals
      refine ⟨_, hparsed, fun i hi => ?_, ?_, hpost.trans ?_, hroom⟩
      · have ok := hall i hi
        svm_peel_body ok
        exact hreq
      · simpa only [hbranch, Bool.false_eq_true, ↓reduceIte] using hretNat
      · rw [hst, hret]

/-- Constructor, literal and catch-all arms in a bound match after a write. -/
private theorem matchArms {choice : Option Bool} {tag : UInt8} {a b q p : UInt64} {s t : SvmState}
    (room : StackRoom s 8)
    (run : (do
      storeU8 p 0 tag
      let v ← match choice with
        | none => SolanaM.fail 1
        | some flag => match flag with
          | true => checkedMul64 a b
          | false => match tag with
            | 7 => checkedDiv64 a b
            | _ => fun st => .err 2 st
      pure v) s = .ok q t) :
    (q.toNat = a.toNat * b.toNat ∨ q.toNat = a.toNat / b.toNat) ∧ StackRoom t 8 := by
  svm_peel_branches run using room
  all_goals exact ⟨by first | exact Or.inl hretNat | exact Or.inr hretNat, hroom⟩

/-- A first match constrains the returned index and the skipped prefix, even at zero capacity. -/
private theorem scanIndex {L : ArrayLayout} {p idx : UInt64} {s t : SvmState}
    (pred : UInt64 → Ptr → SolanaM Bool) [∀ i ptr, PureOp (pred i ptr)]
    (run : arrayFindFirst L p pred s = .ok idx t) :
    t = s ∧ idx.toNat ≤ L.cap ∧
    ∀ j : UInt64, j.toNat < idx.toNat → pred j (L.elemPtr p j.toNat) s = .ok false s := by
  svm_peel_loop run
  exact ⟨hpost, hret ▸ hfind, hret ▸ hfind_2⟩

private theorem scanFold {L : ArrayLayout} {p init n : UInt64} {s t : SvmState}
    (run : arrayFold L p (fun _ ptr acc => pure (satAdd64 acc ptr)) init s = .ok n t) :
    n = natFold (fun i acc => satAdd64 acc (L.elemPtr p i)) L.cap init ∧ t = s := by
  svm_peel_loop run
  exact ⟨hret, hpost⟩

private theorem saturation {a b c r : UInt64} {s t : SvmState}
    (run : (pure (satAdd64 (satSub64 a b) c) : SolanaM UInt64) s = .ok r t) :
    r.toNat = min (2 ^ 64 - 1) (a.toNat - b.toNat + c.toNat) ∧ t = s := by
  svm_peel_body run
  exact ⟨hretNat, hpost⟩

private theorem rounded {a b d r : UInt64} {s t : SvmState} (room : StackRoom s 16)
    (run : (do
      let lo ← Math.mulDiv64 a b d
      Math.mulDiv64Ceil lo b d) s = .ok r t) :
    r.toNat = (a.toNat * b.toNat / d.toNat * b.toNat + d.toNat - 1) / d.toNat ∧
    (a.toNat * b.toNat / d.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64 ∧ StackRoom t 0 := by
  svm_peel_body run using room
  exact ⟨hretNat, by assumption, hroom⟩

/-- A contradictory guard can become visible only after the straight-line prefix of the arm. -/
private theorem guardedArm {p : Ptr} {s t : SvmState} {ok : Bool}
    (run : (if ok then do
      let tag ← loadU8 p 0
      SolanaM.require (tag != 0) 1
      SolanaM.require (!ok) 2
      storeU8 p 0 0
    else pure ()) s = .ok () t) : t = s := by
  by_cases hok : ok
  · simp only [hok, ↓reduceIte] at run
    have step1 := step_loadU8 run
    obtain ⟨_, step2⟩ := step_require step1
    have hbad := (step_require step2).1
    simp at hbad
  · simp only [hok] at run
    exact (step_final run).2

/-- Discarded binders must not let a named guard fact prove the wrong condition. -/
example {p src q : UInt64} {s t : SvmState} {n : Nat} (_room : StackRoom s n)
    (_run : copyFlag p src s = .ok q t) : True := by
  fail_if_success
    have : (Cell.read s p).flag = 1 := by
      unfold copyFlag at _run
      svm_peel_named _run as [okFlag] using _room with frame
      exact okFlag
  trivial

/-- Readback must not treat a written field as unchanged. -/
example {p src q : UInt64} {s t : SvmState} {n : Nat}
    (_valid : SpanValid p Cell.size) (_room : StackRoom s n)
    (_run : touchCell p src s = .ok q t) : True := by
  fail_if_success
    have : (Cell.read t p).amount = (Cell.read s p).amount := by
      unfold touchCell at _run
      svm_struct_writes _run using _room with frame
      svm_read_frame
  trivial

/-- Missing room on the surviving arm must leave a side goal, even with room at another state. -/
example {a b d r : UInt64} {s t other : SvmState} {flag : Bool} (_room : StackRoom other 8)
    (_run : (if flag then SolanaM.fail 1 else Math.mulDiv64 a b d) s = .ok r t) : r.toNat < 2 ^ 64 := by
  fail_if_success
    have _ : r.toNat = a.toNat * b.toNat / d.toNat := by
      svm_peel_branches _run
      all_goals assumption
  exact r.toNat_lt

/-- Accepting only the first feasible arm would incorrectly identify the return on the second arm. -/
example {flag : Bool} {s t : SvmState} {r : UInt64}
    (_run : (if flag then pure 1 else pure 2 : SolanaM UInt64) s = .ok r t) : r.toNat < 2 ^ 64 := by
  fail_if_success
    have _ : r = 1 := by
      svm_peel_branches _run
      all_goals exact hret
  exact r.toNat_lt

section PrefixCompose

open HandlerWireAuto TxCommitFrame

/-- One owned, writable `Cell` account. Anything may follow it. -/
private def cellPrefix (pid : Pubkey) : WireSlotTable 1 where
  slot _ := { owner? := some pid, dataLen := .min 16, writable := some true }

/-- Engine #16 v2 with Engine #11 v3: parse a prefix, peel the typed writes, lift the frame once, and read
the committed record back with `svm_read_frame`. -/
private theorem prefix_touchCell {tx : WireInput} {v : Fin 1 → AccountView} {s t : SvmState} {src q : UInt64}
    (bounds : tx.Bounds) (parse : parseAccountsPrefix (cellPrefix tx.pid) ACC_MEM_LO tx.pre = .ok v s)
    (run : touchCell (AccountView.dataPtr (v 0)) src s = .ok q t) :
    (Cell.readBytes ((tx.commit t).acctOrEmpty (accKey s (v 0))).data).spare =
        (Cell.read s (AccountView.dataPtr (v 0))).spare ∧
      (Cell.readBytes ((tx.commit t).acctOrEmpty (accKey s (v 0))).data).flag = 7 ∧
      ((tx.commit t).acctOrEmpty (accKey s (v 0))).owner = tx.pid := by
  check_named_budget
    let w : PrefixWireBundle tx (cellPrefix tx.pid) v s := by svm_wire_extract_prefix
    have own : OwnedSlot w tx.pid 0 := .ofTable rfl rfl
    have size := w.minLength 0 (k := 16) rfl
    have fit : Cell.size.toNat ≤ (w.b.acct 0).data.size := Nat.le_trans (by decide) size
    have _valid := w.fitSpan 0 fit
    have _room := w.room (k := 0) (Nat.zero_le _)
    rw [w.data_cursor 0, w.key_pre 0] at *
    unfold touchCell at run
    svm_struct_writes run using _room with frame
    have amountDirty : ∀ x,
        SymExec.WSpan (w.b.dataPtr (0 : Fin 1).val + Cell.amountOff) 8 x → dirtyData w.b [0] x :=
      w.dirty_of_field List.mem_cons_self (Nat.le_trans (by decide) size)
    have flagDirty : ∀ x,
        SymExec.WSpan (w.b.dataPtr (0 : Fin 1).val + Cell.flagOff) 1 x → dirtyData w.b [0] x :=
      w.dirty_of_field List.mem_cons_self (Nat.le_trans (by decide) size)
    have post : PrefixCommitPost w ((([0] : List (Fin 1)) : PrefixDirty w)) t :=
      .ofMemStackOr (dirty := ((([0] : List (Fin 1)) : PrefixDirty w))) w
      (frame.weaken fun x hx => hx.elim (amountDirty x) (flagDirty x))
    have read : Cell.readBytes ((tx.commit t).acctOrEmpty (w.b.key 0)).data =
        Cell.read t (w.b.dataPtr (0 : Fin 1).val) :=
      post.ownedStruct own (svm_codec Cell) fit
    rw [read]
    refine ⟨by svm_read_frame, ?_, (post.owned own).owner⟩
    rw [hpost, hupdate_1]

/-- After the same peel, readback transports the untouched field and refuses the written one. -/
example {tx : WireInput} {v : Fin 1 → AccountView} {s t : SvmState} {src q : UInt64}
    (bounds : tx.Bounds) (parse : parseAccountsPrefix (cellPrefix tx.pid) ACC_MEM_LO tx.pre = .ok v s)
    (run : touchCell (AccountView.dataPtr (v 0)) src s = .ok q t) : True := by
  let w : PrefixWireBundle tx (cellPrefix tx.pid) v s := by svm_wire_extract_prefix
  have _valid := w.fitSpan 0 (Nat.le_trans (by decide) (w.minLength 0 (k := 16) rfl) :
    Cell.size.toNat ≤ (w.b.acct 0).data.size)
  have _room := w.room (k := 0) (Nat.zero_le _)
  rw [w.data_cursor 0] at run
  unfold touchCell at run
  svm_struct_writes run using _room with frame
  have _ : (Cell.read t (w.b.dataPtr (0 : Fin 1).val)).spare =
      (Cell.read s (w.b.dataPtr (0 : Fin 1).val)).spare := by svm_read_frame
  fail_if_success
    have _ : (Cell.read t (w.b.dataPtr (0 : Fin 1).val)).amount =
        (Cell.read s (w.b.dataPtr (0 : Fin 1).val)).amount := by svm_read_frame
  trivial

/-- `svm_struct_writes` finds an in-scope `StackRoom` without an explicit `using` binder. -/
example {tx : WireInput} {v : Fin 1 → AccountView} {s t : SvmState} {src q : UInt64}
    (bounds : tx.Bounds) (parse : parseAccountsPrefix (cellPrefix tx.pid) ACC_MEM_LO tx.pre = .ok v s)
    (run : touchCell (AccountView.dataPtr (v 0)) src s = .ok q t) : True := by
  let w : PrefixWireBundle tx (cellPrefix tx.pid) v s := by svm_wire_extract_prefix
  have _valid := w.fitSpan 0 (Nat.le_trans (by decide) (w.minLength 0 (k := 16) rfl) :
    Cell.size.toNat ≤ (w.b.acct 0).data.size)
  have _room := w.room (k := 0) (Nat.zero_le _)
  rw [w.data_cursor 0] at run
  unfold touchCell at run
  svm_struct_writes run with frame
  have _ : (Cell.read t (w.b.dataPtr (0 : Fin 1).val)).spare =
      (Cell.read s (w.b.dataPtr (0 : Fin 1).val)).spare := by svm_read_frame
  trivial

/-- The same prefix proof with no stack budget at all: neither `w.room` nor any other `StackRoom`. -/
private theorem prefix_touchCell_bare {tx : WireInput} {v : Fin 1 → AccountView} {s t : SvmState} {src q : UInt64}
    (bounds : tx.Bounds) (parse : parseAccountsPrefix (cellPrefix tx.pid) ACC_MEM_LO tx.pre = .ok v s)
    (run : touchCell (AccountView.dataPtr (v 0)) src s = .ok q t) :
    (Cell.readBytes ((tx.commit t).acctOrEmpty (accKey s (v 0))).data).spare =
        (Cell.read s (AccountView.dataPtr (v 0))).spare ∧
      (Cell.readBytes ((tx.commit t).acctOrEmpty (accKey s (v 0))).data).flag = 7 ∧
      ((tx.commit t).acctOrEmpty (accKey s (v 0))).owner = tx.pid := by
  check_named_budget
    let w : PrefixWireBundle tx (cellPrefix tx.pid) v s := by svm_wire_extract_prefix
    have own : OwnedSlot w tx.pid 0 := .ofTable rfl rfl
    have size := w.minLength 0 (k := 16) rfl
    have fit : Cell.size.toNat ≤ (w.b.acct 0).data.size := Nat.le_trans (by decide) size
    have _valid := w.fitSpan 0 fit
    rw [w.data_cursor 0, w.key_pre 0] at *
    unfold touchCell at run
    svm_struct_writes run with frame
    have amountDirty : ∀ x,
        SymExec.WSpan (w.b.dataPtr (0 : Fin 1).val + Cell.amountOff) 8 x → dirtyData w.b [0] x :=
      w.dirty_of_field List.mem_cons_self (Nat.le_trans (by decide) size)
    have flagDirty : ∀ x,
        SymExec.WSpan (w.b.dataPtr (0 : Fin 1).val + Cell.flagOff) 1 x → dirtyData w.b [0] x :=
      w.dirty_of_field List.mem_cons_self (Nat.le_trans (by decide) size)
    have post : PrefixCommitPost w ((([0] : List (Fin 1)) : PrefixDirty w)) t :=
      .ofMemStackOr (dirty := ((([0] : List (Fin 1)) : PrefixDirty w))) w
      (frame.weaken fun x hx => hx.elim (amountDirty x) (flagDirty x))
    have read : Cell.readBytes ((tx.commit t).acctOrEmpty (w.b.key 0)).data =
        Cell.read t (w.b.dataPtr (0 : Fin 1).val) :=
      post.ownedStruct own (svm_codec Cell) fit
    rw [read]
    refine ⟨by svm_read_frame, ?_, (post.owned own).owner⟩
    rw [hpost, hupdate_1]

/-- A footprint that leaves the slot's original data is not a commit footprint. -/
example {tx : WireInput} {v : Fin 1 → AccountView} {s : SvmState} (w : PrefixWireBundle tx (cellPrefix tx.pid) v s)
    (_size : (w.b.acct 0).data.size = 16) : True := by
  have _ : ∀ x, SymExec.WSpan (w.b.dataPtr (0 : Fin 1).val + 8) 8 x → dirtyData w.b [0] x :=
    w.dirty_of_field List.mem_cons_self (by
      have width : (8 : UInt64).toNat = 8 := rfl
      omega)
  fail_if_success
    have : ∀ x, SymExec.WSpan (w.b.dataPtr (0 : Fin 1).val + 12) 8 x → dirtyData w.b [0] x :=
      w.dirty_of_field List.mem_cons_self (by
        have width : (12 : UInt64).toNat = 12 := rfl
        omega)
  trivial

/-- A handler-body lemma over an abstract data pointer: `svm_field_chain` returns the raw field frame
and the write footprint. -/
private theorem touchCell_chain {p src q : UInt64} {s t : SvmState} {n : Nat}
    (_valid : SpanValid p Cell.size) (_room : StackRoom s n) (_run : touchCell p src s = .ok q t) :
    t.readU32 (p + Cell.spareOff) = s.readU32 (p + Cell.spareOff) ∧
      MemStackOr s t (fun x => SymExec.WSpan (p + Cell.amountOff) 8 x ∨ SymExec.WSpan (p + Cell.flagOff) 1 x) := by
  unfold touchCell at _run
  svm_field_chain _run using _room with frame =>
    exact ⟨by svm_disjoint_reads, frame⟩

/-- Instantiate it at a prefix slot: the footprint lifts through `dirty_of_field` to the commit. -/
example {tx : WireInput} {v : Fin 1 → AccountView} {s t : SvmState} {src q : UInt64}
    (bounds : tx.Bounds) (parse : parseAccountsPrefix (cellPrefix tx.pid) ACC_MEM_LO tx.pre = .ok v s)
    (run : touchCell (AccountView.dataPtr (v 0)) src s = .ok q t) :
    ((tx.commit t).acctOrEmpty (accKey s (v 0))).lamports = (tx.chain.acctOrEmpty (accKey s (v 0))).lamports ∧
      t.readU32 (AccountView.dataPtr (v 0) + Cell.spareOff) =
        s.readU32 (AccountView.dataPtr (v 0) + Cell.spareOff) := by
  let w : PrefixWireBundle tx (cellPrefix tx.pid) v s := by svm_wire_extract_prefix
  have own : OwnedSlot w tx.pid 0 := .ofTable rfl rfl
  have size := w.minLength 0 (k := 16) rfl
  rw [w.data_cursor 0, w.key_pre 0] at *
  obtain ⟨raw, frame⟩ := touchCell_chain (w.fitSpan 0 (Nat.le_trans (by decide) size))
    (w.room (k := 0) (Nat.zero_le _)) run
  have amountDirty : ∀ x,
      SymExec.WSpan (w.b.dataPtr (0 : Fin 1).val + Cell.amountOff) 8 x → dirtyData w.b [0] x :=
    w.dirty_of_field List.mem_cons_self (Nat.le_trans (by decide) size)
  have flagDirty : ∀ x,
      SymExec.WSpan (w.b.dataPtr (0 : Fin 1).val + Cell.flagOff) 1 x → dirtyData w.b [0] x :=
    w.dirty_of_field List.mem_cons_self (Nat.le_trans (by decide) size)
  have post : PrefixCommitPost w ((([0] : List (Fin 1)) : PrefixDirty w)) t :=
    .ofMemStackOr (dirty := ((([0] : List (Fin 1)) : PrefixDirty w))) w
    (frame.weaken fun x hx => hx.elim (amountDirty x) (flagDirty x))
  exact ⟨(post.owned own).lamports, raw⟩

end PrefixCompose

end SelfTest

end LeanSVM.Verify.HandlerStepAuto

open LeanSVM.Verify in
#eval Hygiene.auditNamespace "LeanSVM.Verify.HandlerStepAuto."

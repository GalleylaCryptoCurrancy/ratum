/-
  LeanSVM.Verify.SvmPeel
  Reusable forward symbolic-execution layer for `SolanaM` handlers.

  Replaces the per-file continuation towers (`from_mint`, `from_tprog`, `peel_raw8`, `peel_req`,
  `peel_load64`, `peel_store64`, ...) by
    1. `PureOp` : an instance-resolved wrapper of `PureM`, closed under `pure`, `bind`, `require`,
       `ite`, `dite` and instantiated for every read-only primitive, so purity of a whole
       `do`-prefix is *inferred* (no hand-built `PureM.bind (PureM.loadU8 _ _) ...` terms);
    2. `bind_pureM_ok` / `bind_*_ok` : one-step peel lemmas, with the intermediate state
       substituted away (`s' = s` for pure steps, `writeUxx` for stores);
    3. the tactics `svm_peel h` (one step, may split a general one-armed `if`) and
       `svm_peel_all h` (all linear steps, stops at a branch / CPI / custom helper).

  Strictly `[propext, Classical.choice, Quot.sound]`; no `sorry`, no heartbeat overrides.
-/
import Lean
import LeanSVM.Verify.DoStep
import LeanSVM.Verify.Specs
import LeanSVM.Verify.Memory
import LeanSVM.Verify.Pure

namespace LeanSVM.Verify.SvmPeel

open LeanSVM LeanSVM.Verify

/-! ### 1. Instance-resolved purity (`PureOp`) -/

namespace PureOp

instance instPure {α : Type} (a : α) : PureOp (Pure.pure a : SolanaM α) := ⟨PureM.pure a⟩
instance instSolanaPure {α : Type} (a : α) : PureOp (SolanaM.pure a) := ⟨PureM.solanaPure a⟩
instance instFail {α : Type} (code : UInt64) : PureOp (SolanaM.fail code : SolanaM α) :=
  ⟨PureM.fail code⟩
instance instRequire (c : Bool) (e : UInt64) : PureOp (SolanaM.require c e) := ⟨PureM.require c e⟩

instance instBind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    [hm : PureOp m] [hf : ∀ a, PureOp (f a)] : PureOp (m >>= f) :=
  ⟨PureM.bind hm.pureM fun a => (hf a).pureM⟩

instance instIte {α : Type} (c : Prop) [Decidable c] (t e : SolanaM α)
    [ht : PureOp t] [he : PureOp e] : PureOp (if c then t else e) :=
  ⟨PureM.ite c (fun _ => ht.pureM) fun _ => he.pureM⟩

instance instDite {α : Type} (c : Prop) [Decidable c] (t : c → SolanaM α) (e : ¬ c → SolanaM α)
    [ht : ∀ h, PureOp (t h)] [he : ∀ h, PureOp (e h)] : PureOp (if h : c then t h else e h) :=
  ⟨PureM.dite c (fun h => (ht h).pureM) fun h => (he h).pureM⟩

instance instRawLoadU8 (p : Ptr) : PureOp (rawLoadU8 p) := ⟨PureM.rawLoadU8 p⟩
instance instRawLoadU16 (p : Ptr) : PureOp (rawLoadU16 p) := ⟨PureM.rawLoadU16 p⟩
instance instRawLoadU32 (p : Ptr) : PureOp (rawLoadU32 p) := ⟨PureM.rawLoadU32 p⟩
instance instRawLoadU64 (p : Ptr) : PureOp (rawLoadU64 p) := ⟨PureM.rawLoadU64 p⟩
instance instLoadU8 (p o : UInt64) : PureOp (loadU8 p o) := ⟨PureM.loadU8 p o⟩
instance instLoadU16 (p o : UInt64) : PureOp (loadU16 p o) := ⟨PureM.loadU16 p o⟩
instance instLoadU32 (p o : UInt64) : PureOp (loadU32 p o) := ⟨PureM.loadU32 p o⟩
instance instLoadU64 (p o : UInt64) : PureOp (loadU64 p o) := ⟨PureM.loadU64 p o⟩
instance instDataLen (a : AccountView) : PureOp (AccountView.dataLen a) := ⟨PureM.dataLen a⟩
instance instIsSigner (a : AccountView) : PureOp (AccountView.isSigner a) := ⟨PureM.isSigner a⟩
instance instIsWritable (a : AccountView) : PureOp (AccountView.isWritable a) :=
  ⟨PureM.isWritable a⟩
instance instIsExecutable (a : AccountView) : PureOp (AccountView.isExecutable a) :=
  ⟨PureM.isExecutable a⟩
instance instLamports (a : AccountView) : PureOp (AccountView.lamports a) := ⟨PureM.lamports a⟩
instance instNextCursor (a : AccountView) : PureOp (AccountView.nextCursor a) :=
  ⟨PureM.nextCursor a⟩
instance instRequireNonDup (a : AccountView) (e : UInt64) : PureOp (requireNonDup a e) :=
  ⟨PureM.requireNonDup a e⟩
instance instRequireSigner (a : AccountView) (e : UInt64) : PureOp (requireSigner a e) :=
  ⟨PureM.requireSigner a e⟩
instance instRequireWritable (a : AccountView) (e : UInt64) : PureOp (requireWritable a e) :=
  ⟨PureM.requireWritable a e⟩
instance instPubkeyEq (p q : Ptr) : PureOp (pubkeyEq p q) := ⟨PureM.pubkeyEq p q⟩
instance instCheckedAdd64 (a b : UInt64) : PureOp (checkedAdd64 a b) := ⟨PureM.checkedAdd64 a b⟩
instance instCheckedSub64 (a b e : UInt64) : PureOp (checkedSub64 a b e) :=
  ⟨PureM.checkedSub64 a b e⟩
instance instCheckedMul64 (a b : UInt64) : PureOp (checkedMul64 a b) := ⟨PureM.checkedMul64 a b⟩

end PureOp

/-! ### 2. One-step peel lemmas -/

/-- Peel ANY pure prefix in one step; the intermediate state is already identified with `s`. -/
theorem bind_pureM_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {r : β} {s s' : SvmState}
    [hm : PureOp m] (h : (m >>= f) s = .ok r s') :
    ∃ a, m s = .ok a s ∧ f a s = .ok r s' := by
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff m f r s s').mp h
  cases hm.pureM s a s1 h1
  exact ⟨a, h1, h2⟩

theorem bind_require_ok {β : Type} {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (SolanaM.require c e >>= f) s = .ok r s') :
    c = true ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := bind_pureM_ok h
  cases u
  exact ⟨((require_ok_iff c e () s s).mp h1).1, h2⟩

theorem bind_rawLoadU8_ok {β : Type} {p : Ptr} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU8 p >>= f) s = .ok r s') : f (s.readU8 p) s = .ok r s' := by
  obtain ⟨a, h1, h2⟩ := bind_pureM_ok h
  rw [((rawLoadU8_ok_iff p a s s).mp h1).1] at h2; exact h2

theorem bind_rawLoadU16_ok {β : Type} {p : Ptr} {f : UInt16 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU16 p >>= f) s = .ok r s') : f (s.readU16 p) s = .ok r s' := by
  obtain ⟨a, h1, h2⟩ := bind_pureM_ok h
  rw [((rawLoadU16_ok_iff p a s s).mp h1).1] at h2; exact h2

theorem bind_rawLoadU32_ok {β : Type} {p : Ptr} {f : UInt32 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU32 p >>= f) s = .ok r s') : f (s.readU32 p) s = .ok r s' := by
  obtain ⟨a, h1, h2⟩ := bind_pureM_ok h
  rw [((rawLoadU32_ok_iff p a s s).mp h1).1] at h2; exact h2

theorem bind_rawLoadU64_ok {β : Type} {p : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (rawLoadU64 p >>= f) s = .ok r s') : f (s.readU64 p) s = .ok r s' := by
  obtain ⟨a, h1, h2⟩ := bind_pureM_ok h
  rw [((rawLoadU64_ok_iff p a s s).mp h1).1] at h2; exact h2

theorem bind_loadU8_ok {β : Type} {b o : UInt64} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (loadU8 b o >>= f) s = .ok r s') : f (s.readU8 (b + o)) s = .ok r s' :=
  bind_rawLoadU8_ok h

theorem bind_loadU16_ok {β : Type} {b o : UInt64} {f : UInt16 → SolanaM β} {r : β}
    {s s' : SvmState} (h : (loadU16 b o >>= f) s = .ok r s') :
    f (s.readU16 (b + o)) s = .ok r s' :=
  bind_rawLoadU16_ok h

theorem bind_loadU32_ok {β : Type} {b o : UInt64} {f : UInt32 → SolanaM β} {r : β}
    {s s' : SvmState} (h : (loadU32 b o >>= f) s = .ok r s') :
    f (s.readU32 (b + o)) s = .ok r s' :=
  bind_rawLoadU32_ok h

theorem bind_loadU64_ok {β : Type} {b o : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s s' : SvmState} (h : (loadU64 b o >>= f) s = .ok r s') :
    f (s.readU64 (b + o)) s = .ok r s' :=
  bind_rawLoadU64_ok h

theorem bind_rawStoreU8_ok {β : Type} {p : Ptr} {v : UInt8} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (rawStoreU8 p v >>= f) s = .ok r s') :
    f () (s.writeU8 p v) = .ok r s' := by
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u; cases (rawStoreU8_ok_iff p v () s s1).mp h1; exact h2

theorem bind_rawStoreU16_ok {β : Type} {p : Ptr} {v : UInt16} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (rawStoreU16 p v >>= f) s = .ok r s') :
    f () (s.writeU16 p v) = .ok r s' := by
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u; cases (rawStoreU16_ok_iff p v () s s1).mp h1; exact h2

theorem bind_rawStoreU32_ok {β : Type} {p : Ptr} {v : UInt32} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (rawStoreU32 p v >>= f) s = .ok r s') :
    f () (s.writeU32 p v) = .ok r s' := by
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u; cases (rawStoreU32_ok_iff p v () s s1).mp h1; exact h2

theorem bind_rawStoreU64_ok {β : Type} {p v : UInt64} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (rawStoreU64 p v >>= f) s = .ok r s') :
    f () (s.writeU64 p v) = .ok r s' := by
  obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u; cases (rawStoreU64_ok_iff p v () s s1).mp h1; exact h2

theorem bind_storeU8_ok {β : Type} {p o : UInt64} {v : UInt8} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (storeU8 p o v >>= f) s = .ok r s') :
    f () (s.writeU8 (p + o) v) = .ok r s' :=
  bind_rawStoreU8_ok h

theorem bind_storeU16_ok {β : Type} {p o : UInt64} {v : UInt16} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (storeU16 p o v >>= f) s = .ok r s') :
    f () (s.writeU16 (p + o) v) = .ok r s' :=
  bind_rawStoreU16_ok h

theorem bind_storeU32_ok {β : Type} {p o : UInt64} {v : UInt32} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (storeU32 p o v >>= f) s = .ok r s') :
    f () (s.writeU32 (p + o) v) = .ok r s' :=
  bind_rawStoreU32_ok h

theorem bind_storeU64_ok {β : Type} {p o v : UInt64} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (storeU64 p o v >>= f) s = .ok r s') :
    f () (s.writeU64 (p + o) v) = .ok r s' :=
  bind_rawStoreU64_ok h

theorem bind_dataLen_ok {β : Type} {a : AccountView} {f : UInt64 → SolanaM β} {r : β}
    {s s' : SvmState} (h : (AccountView.dataLen a >>= f) s = .ok r s') :
    f (s.readU64 (a + ABI.accDataLenOffset)) s = .ok r s' :=
  bind_rawLoadU64_ok h

theorem bind_isSigner_ok {β : Type} {a : AccountView} {f : Bool → SolanaM β} {r : β}
    {s s' : SvmState} (h : (AccountView.isSigner a >>= f) s = .ok r s') :
    f (s.readU8 (a + ABI.accIsSignerOffset) != 0) s = .ok r s' := by
  obtain ⟨b, h1, h2⟩ := bind_pureM_ok h
  obtain ⟨v, s1, h3, h4⟩ := (bind_ok_iff _ _ b s s).mp h1
  obtain ⟨hv, hs⟩ := (rawLoadU8_ok_iff _ v s s1).mp h3
  subst hs
  obtain ⟨hb, _⟩ := (pure_ok_iff _ b s1 s1).mp h4
  rw [hb, hv] at h2; exact h2

theorem bind_isWritable_ok {β : Type} {a : AccountView} {f : Bool → SolanaM β} {r : β}
    {s s' : SvmState} (h : (AccountView.isWritable a >>= f) s = .ok r s') :
    f (s.readU8 (a + ABI.accIsWritableOffset) != 0) s = .ok r s' := by
  obtain ⟨b, h1, h2⟩ := bind_pureM_ok h
  obtain ⟨v, s1, h3, h4⟩ := (bind_ok_iff _ _ b s s).mp h1
  obtain ⟨hv, hs⟩ := (rawLoadU8_ok_iff _ v s s1).mp h3
  subst hs
  obtain ⟨hb, _⟩ := (pure_ok_iff _ b s1 s1).mp h4
  rw [hb, hv] at h2; exact h2

theorem bind_pubkeyEq_ok {β : Type} {p q : Ptr} {f : Bool → SolanaM β} {r : β} {s s' : SvmState}
    (h : (pubkeyEq p q >>= f) s = .ok r s') :
    f (decide (readPubkey s p = readPubkey s q)) s = .ok r s' := by
  obtain ⟨b, h1, h2⟩ := bind_pureM_ok h
  rw [((pubkeyEq_ok_iff p q b s s).mp h1).1] at h2; exact h2

theorem bind_checkedAdd64_ok {β : Type} {a b : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s s' : SvmState} (h : (checkedAdd64 a b >>= f) s = .ok r s') :
    a.toNat + b.toNat < 2 ^ 64 ∧ f (a + b) s = .ok r s' := by
  obtain ⟨v, h1, h2⟩ := bind_pureM_ok h
  obtain ⟨hno, hv, _, _⟩ := (checkedAdd64_ok_iff a b v s s).mp h1
  rw [hv] at h2; exact ⟨hno, h2⟩

theorem bind_checkedSub64_ok {β : Type} {a b err : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s s' : SvmState} (h : (checkedSub64 a b err >>= f) s = .ok r s') :
    b.toNat ≤ a.toNat ∧ f (a - b) s = .ok r s' := by
  obtain ⟨v, h1, h2⟩ := bind_pureM_ok h
  obtain ⟨hle, hv, _, _⟩ := (checkedSub64_ok_iff a b err v s s).mp h1
  rw [hv] at h2; exact ⟨hle, h2⟩

/-- `if c then require g e` (one-armed `if`, pure guard action): peels to `c → g = true`. -/
theorem bind_ite_require_ok {β : Type} {c : Prop} [Decidable c] {g : Bool} {e : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : ((if c then SolanaM.require g e else pure ()) >>= f) s = .ok r s') :
    (c → g = true) ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := bind_pureM_ok h
  cases u
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h1
    exact ⟨fun _ => ((require_ok_iff g e () s s).mp h1).1, h2⟩
  · exact ⟨fun hc' => absurd hc' hc, h2⟩

/-- `if c then m` with a pure unit action `m`: peels to `c → m s = .ok () s`. -/
theorem bind_ite_pureM_ok {β : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} [PureOp m]
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : ((if c then m else pure ()) >>= f) s = .ok r s') :
    (c → m s = .ok () s) ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := bind_pureM_ok h
  cases u
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h1; exact ⟨fun _ => h1, h2⟩
  · exact ⟨fun hc' => absurd hc' hc, h2⟩

/-- General `if c then m` (arbitrary unit action): the two branches, with the threaded state. -/
theorem bind_ite_unit_ok {β : Type} {c : Prop} [Decidable c] {m : SolanaM Unit}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : ((if c then m else pure ()) >>= f) s = .ok r s') :
    (c ∧ ∃ s1, m s = .ok () s1 ∧ f () s1 = .ok r s') ∨ (¬ c ∧ f () s = .ok r s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff m f r s s').mp h
    cases u
    exact Or.inl ⟨hc, s1, h1, h2⟩
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
    obtain ⟨_, hs⟩ := (pure_ok_iff _ u s s1).mp h1
    cases u; cases hs
    exact Or.inr ⟨hc, h2⟩

/-- Do-notation shape of a one-armed `if c then require g e` followed by a join point `jp`. -/
theorem ite_jp_require_ok {β : Type} {c : Prop} [Decidable c] {g : Bool} {e : UInt64}
    {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then (SolanaM.require g e >>= fun u => jp u) else jp ()) s = .ok r s') :
    (c → g = true) ∧ jp () s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨hg, h2⟩ := bind_require_ok h
    exact ⟨fun _ => hg, h2⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨fun hc' => absurd hc' hc, h⟩

/-- Do-notation shape of `if c then m` (pure unit `m`) followed by a join point. -/
theorem ite_jp_pureM_ok {β : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} [PureOp m]
    {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then (m >>= fun u => jp u) else jp ()) s = .ok r s') :
    (c → m s = .ok () s) ∧ jp () s = .ok r s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨u, h1, h2⟩ := bind_pureM_ok h
    cases u
    exact ⟨fun _ => h1, h2⟩
  · simp only [hc, ↓reduceIte] at h
    exact ⟨fun hc' => absurd hc' hc, h⟩

/-- Do-notation shape of a general one-armed `if c then m` followed by a join point. -/
theorem ite_jp_unit_ok {β : Type} {c : Prop} [Decidable c] {m : SolanaM Unit}
    {jp : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then (m >>= fun u => jp u) else jp ()) s = .ok r s') :
    (c ∧ ∃ s1, m s = .ok () s1 ∧ jp () s1 = .ok r s') ∨ (¬ c ∧ jp () s = .ok r s') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨u, s1, h1, h2⟩ := (bind_ok_iff m _ r s s').mp h
    cases u
    exact Or.inl ⟨hc, s1, h1, h2⟩
  · simp only [hc, ↓reduceIte] at h
    exact Or.inr ⟨hc, h⟩

/-! ### 3. Tactics -/

/-- Normalise a freshly produced guard fact (`decide`/`beq`/`!` wrappers). -/
macro "svm_norm_guard " g:ident : tactic =>
  `(tactic| try simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not] at $g:ident)

/-- Zeta/beta clean-up of the remaining continuation. -/
macro "svm_clean " h:ident : tactic => `(tactic| try dsimp (config := { zeta := false }) only at $h:ident)

open Lean Elab Tactic Meta in
/-- Fail fast unless `h : (m >>= f) s = _` (or a `have`/`let`/`if` prefix of one). Keeps the tactic
from unfolding a terminal action (e.g. a bare `storeU64 ..`) while trying to unify with `>>=`. -/
elab "svm_check_peelable " h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← inferType (mkFVar (← getFVarId h)))
  let some (_, lhs, _) := ty.eq? | throwError "svm_peel: {h} is not an equation"
  let hd := lhs.appFn!.getAppFn
  unless hd.isConstOf ``Bind.bind || hd.isConstOf ``ite || hd.isConstOf ``letFun || hd.isLet do
    throwError "svm_peel: {h} has no leading `>>=` step"

/-- One linear peel step (never branches). Guard facts are introduced as `hg`. -/
syntax (name := svmPeelStep) "svm_peel_step " ident : tactic

macro_rules
  | `(tactic| svm_peel_step $h:ident) => do
    let hg := Lean.mkIdentFrom h `hg
    `(tactic| svm_check_peelable $h; first
    | (replace $h:ident := bind_checkedAdd64_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_clean $h)
    | (replace $h:ident := bind_checkedSub64_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_clean $h)
    | (replace $h:ident := bind_require_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_norm_guard $hg; svm_clean $h)
    | (replace $h:ident := ite_jp_require_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_norm_guard $hg; svm_clean $h)
    | (replace $h:ident := bind_ite_require_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_clean $h)
    | (replace $h:ident := bind_rawLoadU8_ok $h; svm_clean $h)
    | (replace $h:ident := bind_rawLoadU16_ok $h; svm_clean $h)
    | (replace $h:ident := bind_rawLoadU32_ok $h; svm_clean $h)
    | (replace $h:ident := bind_rawLoadU64_ok $h; svm_clean $h)
    | (replace $h:ident := bind_loadU8_ok $h; svm_clean $h)
    | (replace $h:ident := bind_loadU16_ok $h; svm_clean $h)
    | (replace $h:ident := bind_loadU32_ok $h; svm_clean $h)
    | (replace $h:ident := bind_loadU64_ok $h; svm_clean $h)
    | (replace $h:ident := bind_rawStoreU8_ok $h; svm_clean $h)
    | (replace $h:ident := bind_rawStoreU16_ok $h; svm_clean $h)
    | (replace $h:ident := bind_rawStoreU32_ok $h; svm_clean $h)
    | (replace $h:ident := bind_rawStoreU64_ok $h; svm_clean $h)
    | (replace $h:ident := bind_storeU8_ok $h; svm_clean $h)
    | (replace $h:ident := bind_storeU16_ok $h; svm_clean $h)
    | (replace $h:ident := bind_storeU32_ok $h; svm_clean $h)
    | (replace $h:ident := bind_storeU64_ok $h; svm_clean $h)
    | (replace $h:ident := bind_dataLen_ok $h; svm_clean $h)
    | (replace $h:ident := bind_isSigner_ok $h; svm_clean $h)
    | (replace $h:ident := bind_isWritable_ok $h; svm_clean $h)
    | (replace $h:ident := bind_pubkeyEq_ok $h; svm_clean $h)
    | (replace $h:ident := ite_jp_pureM_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_clean $h)
    | (replace $h:ident := bind_ite_pureM_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_clean $h)
    | (replace $h:ident := bind_pureM_ok $h; obtain ⟨_, _, $h:ident⟩ := $h; svm_clean $h))

/-- Peel one leading `SolanaM` step of `h : (do ...) s = .ok r s'`. A general one-armed
`if c then m` (non-pure `m`) splits into two goals. -/
syntax (name := svmPeel) "svm_peel " ident : tactic

macro_rules
  | `(tactic| svm_peel $h:ident) => do
    let hc := Lean.mkIdentFrom h `hc
    `(tactic| svm_check_peelable $h; first
    | svm_peel_step $h
    | (replace $h:ident := ite_jp_unit_ok $h; obtain ⟨$hc:ident, _, _, $h:ident⟩ | ⟨$hc:ident, $h:ident⟩ := $h)
    | (replace $h:ident := bind_ite_unit_ok $h; obtain ⟨$hc:ident, _, _, $h:ident⟩ | ⟨$hc:ident, $h:ident⟩ := $h))

/-- Peel every linear leading step of `h`; stops at a branch, CPI or custom helper. -/
macro "svm_peel_all " h:ident : tactic => `(tactic| repeat svm_peel_step $h)

/-! ### 4. Self-test: a realistic 15-step handler peeled by ONE tactic call -/

/-- A deposit-style handler: header checks, instruction decode, guarded amount, checked add, store. -/
private def demoHandler (acc other : AccountView) (ix : Ptr) : SolanaM Unit := do
  let dup ← rawLoadU8 acc
  SolanaM.require (dup == ABI.nonDupMarker) 1
  SolanaM.require (← AccountView.isSigner acc) 2
  SolanaM.require (← AccountView.isWritable acc) 3
  SolanaM.require ((← AccountView.dataLen acc) == 64) 4
  SolanaM.require ((← loadU32 (AccountView.dataPtr acc) 0) == 0xABCD) 5
  SolanaM.require (← pubkeyEq (AccountView.keyPtr acc) (AccountView.keyPtr other)) 6
  let tag ← loadU8 ix 0
  SolanaM.require (tag <= 2) 7
  let amt ← loadU64 ix 1
  let bal ← loadU64 (AccountView.dataPtr acc) 8
  if tag == 0 then
    SolanaM.require (amt > 0) 8
  let nb ← checkedAdd64 bal amt
  SolanaM.require (nb <= 1000000) 9
  storeU64 (AccountView.dataPtr acc) 8 nb

private example (acc other : AccountView) (ix : Ptr) (s s' : SvmState)
    (h : demoHandler acc other ix s = .ok () s') :
    s' = s.writeU64 (AccountView.dataPtr acc + 8)
      (s.readU64 (AccountView.dataPtr acc + 8) + s.readU64 (ix + 1)) := by
  unfold demoHandler at h
  svm_peel_all h
  exact (storeU64_ok_iff _ _ _ _ _ _).mp h

/-- The guard facts are available as hypotheses after peeling. -/
private example (acc other : AccountView) (ix : Ptr) (s s' : SvmState)
    (h : demoHandler acc other ix s = .ok () s') :
    s.readU8 ix ≤ 2 ∧ s.readU64 (AccountView.dataPtr acc + 8) + s.readU64 (ix + 1) ≤ 1000000 := by
  unfold demoHandler at h
  svm_peel_all h
  simp_all

/-- Generic `PureOp` fallback (`nextCursor`, `requireNonDup`) and a state-changing branch that
`svm_peel_all` stops at and `svm_peel` splits. -/
private def demoCursor (a : AccountView) (ix : Ptr) : SolanaM Unit := do
  let n ← AccountView.nextCursor a
  requireNonDup n
  let tag ← loadU8 ix 0
  if tag == 1 then
    storeU8 n 0 7
  storeU8 n 1 9

private example (a : AccountView) (ix : Ptr) (s s' : SvmState)
    (h : demoCursor a ix s = .ok () s') :
    (s.readU8 (ix + 0) = 1 ∨ s.readU8 (ix + 0) ≠ 1) := by
  unfold demoCursor at h
  svm_peel_all h
  svm_peel h
  · exact Or.inl (by simpa using hc)
  · exact Or.inr (by simpa using hc)

end LeanSVM.Verify.SvmPeel


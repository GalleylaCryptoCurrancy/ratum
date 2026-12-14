/-
  LeanSVM.Verify.CpiLoopSpecs
  General Multi-CPI Sequence & Loop Induction over Arbitrary `s.cpiHandler`:
    1. `CpiCallArgs`, `CpiInfosAboveStack`, and single-step `CpiStep` lemmas
       (privileges, `cpiTrace`, caller metadata, caller stack `< STACK_MEM_HI`, non-writable frame).
    2. Inductive relational multi-CPI trace `CpiRelTrace` + `committedCpiInvs` lifting:
       - Caller metadata (`stackSp`, `slot`, `cpiHandler`, `callerProgramId`, etc.) preserved,
       - Caller stack bytes `< STACK_MEM_HI` preserved across all iterations,
       - Any address `a` non-writable (`cpiAddrWritable = false`) at every step preserved,
       - Every `rc = 0` step satisfied `cpiPrivilegesValid = true`,
       - Exact ghost trace & prefix monotonicity (`sEnd.cpiTrace = s0.cpiTrace ++ suffix` with
         exact suffix length & `rc = 0` invocation membership).
    3. Executable `List`-indexed CPI loop (`runCpiCalls`) & bounded `forRange` CPI loop lifter
       (`forRange_cpiLoop_lift`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.Cpi
import LeanSVM.Verify.Footprint

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. CPI Call Descriptor & Single-Step Lemmas -/

/-- Argument tuple for one `sysInvokeSignedC` invocation. -/
structure CpiCallArgs where
  ixPtr    : UInt64
  infosPtr : UInt64
  infosLen : UInt64
  seedsPtr : UInt64
  seedsLen : UInt64
  deriving Repr, BEq

/-- Decoded `CpiInvocation` for `call` in state `s`. -/
def CpiCallArgs.inv (call : CpiCallArgs) (s : SvmState) : CpiInvocation :=
  decodeCpiInvocation s.mem call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
    s.callerProgramId s.txDataAllocated

/-- All callee-writable account buffers in `inv` lie above `STACK_MEM_HI` (without wraparound). -/
def CpiInfosAboveStack (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ info ∈ inv.infos,
    cpiMetaAllowsWrite mem inv info = true →
    STACK_MEM_HI.toNat ≤ info.lamportsPtr.toNat ∧ info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ info.ownerPtr.toNat ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (info.infoPtr + 16).toNat ∧ (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (info.lamportsPtr + 8).toNat ∧ (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ info.dataPtr.toNat ∧
    info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ 2 ^ 64

/-- Single recorded `sysInvokeSignedC` transition from `s` to `s'` returning `rc`. -/
def CpiStep (call : CpiCallArgs) (rc : UInt64) (s s' : SvmState) : Prop :=
  sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s = .ok rc s'

theorem CpiStep.privileges_valid {call : CpiCallArgs} {s s' : SvmState}
    (h : CpiStep call 0 s s') :
    cpiPrivilegesValid s.mem (call.inv s) = true := by
  unfold CpiStep sysInvokeSignedC at h
  by_cases hBad : (call.ixPtr == 0 || (call.infosLen != 0 && call.infosPtr == 0) || call.infosLen > 255) = true
  · simp -zeta only [hBad, ↓reduceIte] at h; cases h
  · simp -zeta only [hBad, Bool.false_eq_true, ↓reduceIte] at h
    unfold CpiCallArgs.inv
    cases hpv : cpiPrivilegesValid s.mem (decodeCpiInvocation s.mem call.ixPtr call.infosPtr
        call.infosLen call.seedsPtr call.seedsLen s.callerProgramId s.txDataAllocated)
    · simp [hpv] at h
    · rfl

theorem CpiStep.cpiTrace_spec {call : CpiCallArgs} {rc : UInt64} {s s' : SvmState}
    (h : CpiStep call rc s s') :
    (rc = 0 → s'.cpiTrace = s.cpiTrace ++ [call.inv s]) ∧
    (rc ≠ 0 → s'.cpiTrace = s.cpiTrace) :=
  sysInvokeSignedC_cpiTrace_spec call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
    s s' rc h

theorem CpiStep.preserves_caller_meta {call : CpiCallArgs} {rc : UInt64} {s s' : SvmState}
    (h : CpiStep call rc s s') :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧
    s'.epochStartTimestamp = s.epochStartTimestamp ∧ s'.epoch = s.epoch ∧
    s'.leaderScheduleEpoch = s.leaderScheduleEpoch ∧ s'.unixTimestamp = s.unixTimestamp ∧
    s'.rent = s.rent ∧ s'.callerProgramId = s.callerProgramId ∧ s'.cpiHandler = s.cpiHandler :=
  sysInvokeSignedC_preserves_caller_meta call.ixPtr call.infosPtr call.infosLen call.seedsPtr
    call.seedsLen s s' rc h

theorem CpiStep.preserves_stack {call : CpiCallArgs} {rc : UInt64} {s s' : SvmState}
    (h : CpiStep call rc s s') (hAbove : CpiInfosAboveStack s.mem (call.inv s)) :
    ∀ x : UInt64, x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x :=
  (sysInvokeSignedC_preserves_caller_frame call.ixPtr call.infosPtr call.infosLen call.seedsPtr
    call.seedsLen s s' rc h hAbove).2.2.2

theorem CpiStep.preserves_non_writable {call : CpiCallArgs} {rc : UInt64} {s s' : SvmState}
    (h : CpiStep call rc s s') (a : UInt64)
    (hnw : cpiAddrWritable s.mem (s.cpiHandler s.mem (call.inv s)).2 (call.inv s) a = false) :
    s'.mem a = s.mem a :=
  (sysInvokeSignedC_preserves_non_writable call.ixPtr call.infosPtr call.infosLen call.seedsPtr
    call.seedsLen s s' rc h).2 a hnw

/-! ### 2. Inductive Multi-CPI Trace (`CpiRelTrace`) -/

/-- Relational multi-CPI execution trace recording `(preState, call, rc)` for every iteration
    starting at `s0` and ending at `sEnd`, quantified over arbitrary `s0.cpiHandler`. -/
inductive CpiRelTrace : List (SvmState × CpiCallArgs × UInt64) → SvmState → SvmState → Prop where
  | nil (s : SvmState) : CpiRelTrace [] s s
  | cons {s0 s1 s2 : SvmState} {call : CpiCallArgs} {rc : UInt64}
      {rest : List (SvmState × CpiCallArgs × UInt64)}
      (hStep : CpiStep call rc s0 s1)
      (hRest : CpiRelTrace rest s1 s2) :
      CpiRelTrace ((s0, call, rc) :: rest) s0 s2

/-- Exact sequence of `CpiInvocation`s committed (`rc = 0`) along a multi-CPI trace. -/
def committedCpiInvs (steps : List (SvmState × CpiCallArgs × UInt64)) : List CpiInvocation :=
  steps.filterMap fun (st, call, rc) => if rc == 0 then some (call.inv st) else none

theorem CpiRelTrace.trans {steps1 steps2 : List (SvmState × CpiCallArgs × UInt64)}
    {s0 s1 s2 : SvmState}
    (h1 : CpiRelTrace steps1 s0 s1) (h2 : CpiRelTrace steps2 s1 s2) :
    CpiRelTrace (steps1 ++ steps2) s0 s2 := by
  induction h1 with
  | nil _ => exact h2
  | cons hStep _ ih => exact CpiRelTrace.cons hStep (ih h2)

/-- Caller metadata (`stackSp`, `slot`, `cpiHandler`, `callerProgramId`, etc.) is preserved
    across ALL iterations of a `CpiRelTrace` for ANY `s0.cpiHandler`. -/
theorem CpiRelTrace.preserves_caller_meta {steps : List (SvmState × CpiCallArgs × UInt64)}
    {s0 sEnd : SvmState} (hTr : CpiRelTrace steps s0 sEnd) :
    sEnd.stackSp = s0.stackSp ∧ sEnd.slot = s0.slot ∧
    sEnd.epochStartTimestamp = s0.epochStartTimestamp ∧ sEnd.epoch = s0.epoch ∧
    sEnd.leaderScheduleEpoch = s0.leaderScheduleEpoch ∧ sEnd.unixTimestamp = s0.unixTimestamp ∧
    sEnd.rent = s0.rent ∧ sEnd.callerProgramId = s0.callerProgramId ∧ sEnd.cpiHandler = s0.cpiHandler := by
  induction hTr with
  | nil _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons hStep _ ih =>
    have hm := hStep.preserves_caller_meta
    exact ⟨ih.1.trans hm.1, ih.2.1.trans hm.2.1, ih.2.2.1.trans hm.2.2.1,
      ih.2.2.2.1.trans hm.2.2.2.1, ih.2.2.2.2.1.trans hm.2.2.2.2.1,
      ih.2.2.2.2.2.1.trans hm.2.2.2.2.2.1, ih.2.2.2.2.2.2.1.trans hm.2.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.2.1.trans hm.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2.trans hm.2.2.2.2.2.2.2.2⟩

/-- Caller stack bytes `< STACK_MEM_HI` are byte-for-byte preserved across ALL iterations. -/
theorem CpiRelTrace.preserves_stack {steps : List (SvmState × CpiCallArgs × UInt64)}
    {s0 sEnd : SvmState} (hTr : CpiRelTrace steps s0 sEnd)
    (hAbove : ∀ p ∈ steps, CpiInfosAboveStack p.1.mem (p.2.1.inv p.1)) :
    ∀ x : UInt64, x.toNat < STACK_MEM_HI.toNat → sEnd.mem x = s0.mem x := by
  induction hTr with
  | nil _ => intro _ _; rfl
  | @cons sa sb sc call rc rest hStep _ ih =>
    intro x hx
    have hNow := hStep.preserves_stack (hAbove (sa, call, rc) List.mem_cons_self) x hx
    have hRest := ih (fun p hp => hAbove p (List.mem_cons_of_mem _ hp)) x hx
    exact hRest.trans hNow

/-- Any address `a` that is non-writable (`cpiAddrWritable = false`) at every step of the
    multi-CPI trace is byte-for-byte preserved (`sEnd.mem a = s0.mem a`). -/
theorem CpiRelTrace.preserves_non_writable {steps : List (SvmState × CpiCallArgs × UInt64)}
    {s0 sEnd : SvmState} (hTr : CpiRelTrace steps s0 sEnd) (a : UInt64)
    (hnw : ∀ p ∈ steps,
      cpiAddrWritable p.1.mem (p.1.cpiHandler p.1.mem (p.2.1.inv p.1)).2 (p.2.1.inv p.1) a = false) :
    sEnd.mem a = s0.mem a := by
  induction hTr with
  | nil _ => rfl
  | @cons sa sb sc call rc rest hStep _ ih =>
    have hNow := hStep.preserves_non_writable a (hnw (sa, call, rc) List.mem_cons_self)
    have hRest := ih (fun p hp => hnw p (List.mem_cons_of_mem _ hp))
    exact hRest.trans hNow

/-- Every `rc = 0` step in a `CpiRelTrace` satisfied `cpiPrivilegesValid = true`. -/
theorem CpiRelTrace.privileges_valid {steps : List (SvmState × CpiCallArgs × UInt64)}
    {s0 sEnd : SvmState} (hTr : CpiRelTrace steps s0 sEnd) :
    ∀ p ∈ steps, p.2.2 = 0 → cpiPrivilegesValid p.1.mem (p.2.1.inv p.1) = true := by
  induction hTr with
  | nil _ => intro _ hmem; cases hmem
  | @cons sa sb sc call rc rest hStep _ ih =>
    intro p hmem hrc
    cases hmem with
    | head =>
      dsimp only at hrc
      subst hrc
      exact hStep.privileges_valid
    | tail _ hp => exact ih p hp hrc

/-- Exact ghost `cpiTrace` transition along `CpiRelTrace`:
    `sEnd.cpiTrace = s0.cpiTrace ++ committedCpiInvs steps`. -/
theorem CpiRelTrace.cpiTrace_exact {steps : List (SvmState × CpiCallArgs × UInt64)}
    {s0 sEnd : SvmState} (hTr : CpiRelTrace steps s0 sEnd) :
    sEnd.cpiTrace = s0.cpiTrace ++ committedCpiInvs steps := by
  induction hTr with
  | nil _ => simp [committedCpiInvs]
  | @cons sa sb sc call rc rest hStep _ ih =>
    have hSpec := hStep.cpiTrace_spec
    unfold committedCpiInvs at ih ⊢
    by_cases h0 : rc = 0
    · subst h0
      rw [ih, hSpec.1 rfl]
      simp [List.append_assoc]
    · rw [ih, hSpec.2 h0]
      simp [h0]

private theorem committedCpiInvs_length (steps : List (SvmState × CpiCallArgs × UInt64)) :
    (committedCpiInvs steps).length = (steps.filter (fun p => p.2.2 == 0)).length := by
  induction steps with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨st, call, rc⟩
    unfold committedCpiInvs at ih ⊢
    by_cases h0 : rc = 0
    · subst h0
      simp only [List.filterMap_cons, beq_self_eq_true, ↓reduceIte, List.length_cons,
        List.filter_cons]
      exact congrArg (· + 1) ih
    · simp only [List.filterMap_cons, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte,
        List.filter_cons]
      exact ih

private theorem mem_committedCpiInvs_of_rc0 {steps : List (SvmState × CpiCallArgs × UInt64)}
    {p : SvmState × CpiCallArgs × UInt64} (hp : p ∈ steps) (hrc : p.2.2 = 0) :
    p.2.1.inv p.1 ∈ committedCpiInvs steps := by
  unfold committedCpiInvs
  rw [List.mem_filterMap]
  refine ⟨p, hp, ?_⟩
  simp [hrc]

private theorem exists_of_mem_committedCpiInvs {steps : List (SvmState × CpiCallArgs × UInt64)}
    {inv : CpiInvocation} (hmem : inv ∈ committedCpiInvs steps) :
    ∃ p ∈ steps, p.2.2 = 0 ∧ inv = p.2.1.inv p.1 := by
  unfold committedCpiInvs at hmem
  rcases List.mem_filterMap.mp hmem with ⟨⟨st, call, rc⟩, hp, heq⟩
  by_cases h0 : rc = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at heq
    exact ⟨(st, call, 0), hp, rfl, heq.symm⟩
  · simp [beq_false_of_ne h0] at heq

/-- **Master `cpiTrace` Lift for `CpiRelTrace`**:
    Prefix monotonicity (`∃ suffix, sEnd.cpiTrace = s0.cpiTrace ++ suffix`), exact suffix
    length matching the number of `rc = 0` steps, and exact membership bijection with all
    `rc = 0` invocations! -/
theorem CpiRelTrace.cpiTrace_lift {steps : List (SvmState × CpiCallArgs × UInt64)}
    {s0 sEnd : SvmState} (hTr : CpiRelTrace steps s0 sEnd) :
    ∃ suffix,
      sEnd.cpiTrace = s0.cpiTrace ++ suffix ∧
      suffix.length = (steps.filter (fun p => p.2.2 == 0)).length ∧
      (∀ p ∈ steps, p.2.2 = 0 → p.2.1.inv p.1 ∈ suffix) ∧
      (∀ inv ∈ suffix, ∃ p ∈ steps, p.2.2 = 0 ∧ inv = p.2.1.inv p.1) :=
  ⟨committedCpiInvs steps, hTr.cpiTrace_exact, committedCpiInvs_length steps,
    fun _ hp hrc => mem_committedCpiInvs_of_rc0 hp hrc,
    fun _ hmem => exists_of_mem_committedCpiInvs hmem⟩

/-! ### 3. `List`-Indexed CPI Call Loop (`runCpiCalls`) & `forRange` Loop Lifter -/

/-- Execute a `List` of CPI calls sequentially in `SolanaM`, returning the list of return codes. -/
def runCpiCalls : List CpiCallArgs → SolanaM (List UInt64)
  | [] => pure []
  | c :: cs => do
    let rc ← sysInvokeSignedC c.ixPtr c.infosPtr c.infosLen c.seedsPtr c.seedsLen
    let rest ← runCpiCalls cs
    pure (rc :: rest)

/-- Lift any successful `runCpiCalls` execution to an explicit `CpiRelTrace`. -/
theorem runCpiCalls_to_relTrace (calls : List CpiCallArgs) (s0 sEnd : SvmState)
    (rcs : List UInt64) (h : runCpiCalls calls s0 = .ok rcs sEnd) :
    ∃ steps, CpiRelTrace steps s0 sEnd ∧ steps.map (·.2.1) = calls ∧ steps.map (·.2.2) = rcs := by
  induction calls generalizing s0 rcs with
  | nil =>
    unfold runCpiCalls at h
    rcases (pure_ok_iff [] rcs s0 sEnd).mp h with ⟨rfl, rfl⟩
    exact ⟨[], CpiRelTrace.nil _, rfl, rfl⟩
  | cons c cs ih =>
    unfold runCpiCalls at h
    rcases (bind_ok_iff _ _ rcs s0 sEnd).mp h with ⟨rc, s1, hCpi, hRest⟩
    rcases (bind_ok_iff _ _ rcs s1 sEnd).mp hRest with ⟨restRcs, s2, hLoop, hPure⟩
    rcases (pure_ok_iff (rc :: restRcs) rcs s2 sEnd).mp hPure with ⟨rfl, rfl⟩
    rcases ih s1 restRcs hLoop with ⟨steps, hTr, hMapC, hMapR⟩
    exact ⟨(s0, c, rc) :: steps, CpiRelTrace.cons hCpi hTr,
      by simp [hMapC], by simp [hMapR]⟩

/-- Combined safety, privilege, frame, and `cpiTrace` theorem for `runCpiCalls`. -/
theorem runCpiCalls_spec (calls : List CpiCallArgs) (s0 sEnd : SvmState) (rcs : List UInt64)
    (h : runCpiCalls calls s0 = .ok rcs sEnd) :
    ∃ steps,
      CpiRelTrace steps s0 sEnd ∧
      steps.map (·.2.1) = calls ∧ steps.map (·.2.2) = rcs ∧
      sEnd.stackSp = s0.stackSp ∧ sEnd.slot = s0.slot ∧
      sEnd.cpiHandler = s0.cpiHandler ∧ sEnd.callerProgramId = s0.callerProgramId ∧
      (∀ p ∈ steps, p.2.2 = 0 → cpiPrivilegesValid p.1.mem (p.2.1.inv p.1) = true) ∧
      ((∀ p ∈ steps, CpiInfosAboveStack p.1.mem (p.2.1.inv p.1)) →
        ∀ x : UInt64, x.toNat < STACK_MEM_HI.toNat → sEnd.mem x = s0.mem x) ∧
      (∀ a : UInt64,
        (∀ p ∈ steps, cpiAddrWritable p.1.mem (p.1.cpiHandler p.1.mem (p.2.1.inv p.1)).2 (p.2.1.inv p.1) a = false) →
        sEnd.mem a = s0.mem a) ∧
      (∃ suffix,
        sEnd.cpiTrace = s0.cpiTrace ++ suffix ∧
        suffix.length = (steps.filter (fun p => p.2.2 == 0)).length ∧
        (∀ p ∈ steps, p.2.2 = 0 → p.2.1.inv p.1 ∈ suffix)) := by
  rcases runCpiCalls_to_relTrace calls s0 sEnd rcs h with ⟨steps, hTr, hMapC, hMapR⟩
  have hMeta := hTr.preserves_caller_meta
  obtain ⟨suffix, hTrEq, hLen, hMem, _⟩ := hTr.cpiTrace_lift
  exact ⟨steps, hTr, hMapC, hMapR, hMeta.1, hMeta.2.1, hMeta.2.2.2.2.2.2.2.2,
    hMeta.2.2.2.2.2.2.2.1, hTr.privileges_valid, hTr.preserves_stack,
    hTr.preserves_non_writable, ⟨suffix, hTrEq, hLen, hMem⟩⟩

/-- **General `forRange` Multi-CPI Loop Lifter**:
    Lifts caller metadata (`stackSp`, `slot`, `cpiHandler`, `callerProgramId`), caller stack
    preservation (`< STACK_MEM_HI`), arbitrary non-writable address preservation (`ReadOnly a`),
    and `cpiTrace` prefix monotonicity (with per-invocation invariant `InvTrace`) across ANY
    bounded `forRange n body init` loop (allowing mixed local setup + CPI calls per iteration!). -/
theorem forRange_cpiLoop_lift {α : Type}
    (n : Nat) (body : Nat → α → SolanaM α) (init : α)
    (ReadOnly : UInt64 → Prop)
    (InvTrace : CpiInvocation → Prop)
    (s0 sEnd : SvmState) {res : α}
    (hStep : ∀ i a st a' st', i < n → body i a st = .ok a' st' →
      st'.stackSp = st.stackSp ∧ st'.slot = st.slot ∧
      st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
      (∀ x : UInt64, x.toNat < STACK_MEM_HI.toNat → st'.mem x = st.mem x) ∧
      (∀ a : UInt64, ReadOnly a → st'.mem a = st.mem a) ∧
      (∃ Δ, st'.cpiTrace = st.cpiTrace ++ Δ ∧ ∀ inv ∈ Δ, InvTrace inv))
    (hok : forRange n body init s0 = .ok res sEnd) :
    sEnd.stackSp = s0.stackSp ∧ sEnd.slot = s0.slot ∧
    sEnd.cpiHandler = s0.cpiHandler ∧ sEnd.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, x.toNat < STACK_MEM_HI.toNat → sEnd.mem x = s0.mem x) ∧
    (∀ a : UInt64, ReadOnly a → sEnd.mem a = s0.mem a) ∧
    (∃ suffix, sEnd.cpiTrace = s0.cpiTrace ++ suffix ∧ ∀ inv ∈ suffix, InvTrace inv) := by
  let Inv : Nat → α → SvmState → Prop := fun _ _ st =>
    st.stackSp = s0.stackSp ∧ st.slot = s0.slot ∧
    st.cpiHandler = s0.cpiHandler ∧ st.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, x.toNat < STACK_MEM_HI.toNat → st.mem x = s0.mem x) ∧
    (∀ a : UInt64, ReadOnly a → st.mem a = s0.mem a) ∧
    (∃ suffix, st.cpiTrace = s0.cpiTrace ++ suffix ∧ ∀ inv ∈ suffix, InvTrace inv)
  refine forRange_invariant n body init Inv s0
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
      ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h)⟩⟩
    (fun i a st a' st' hi hInv hb => by
      rcases hInv with ⟨hSp, hSl, hH, hC, hStk, hRo, ⟨suf, hTr, hInvSuf⟩⟩
      rcases hStep i a st a' st' hi hb with ⟨hSp1, hSl1, hH1, hC1, hStk1, hRo1, ⟨Δ, hTr1, hInvD⟩⟩
      refine ⟨hSp1.trans hSp, hSl1.trans hSl, hH1.trans hH, hC1.trans hC,
        fun x hx => (hStk1 x hx).trans (hStk x hx),
        fun x hx => (hRo1 x hx).trans (hRo x hx),
        ⟨suf ++ Δ, by rw [hTr1, hTr, List.append_assoc], fun inv hmem => by
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hInvSuf inv h1
          · exact hInvD inv h2⟩⟩)
    hok

end LeanSVM.Verify

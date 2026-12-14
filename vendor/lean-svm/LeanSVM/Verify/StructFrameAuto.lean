import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.StructUpdateAuto

/-! Layout contexts, readback through mixed state transitions, and pure fixed-point arithmetic. -/

namespace LeanSVM.Verify.StructFrameAuto

open LeanSVM HandlerAuto

section Layout
open Lean Elab Command Parser.Term

declare_syntax_cat svmLayoutSpan
syntax "(" ident " : " ident ")" : svmLayoutSpan
syntax "(" ident " : " ident "," &"size" ":=" term ")" : svmLayoutSpan

/-- Declare a proposition-valued context for two to six named account spans. -/
syntax (name := svmLayoutCtx) (docComment)? "svm_layout_ctx " ident (colGt svmLayoutSpan)+ : command

private def layoutName (pre : String) (a : Ident) (suffix : String := "") : Ident :=
  mkIdentFrom a (Name.mkSimple (pre ++ a.getId.toString ++ suffix))

private def pairName (pre : String) (a b : Ident) : Ident :=
  layoutName pre a ("_" ++ b.getId.toString)

@[command_elab svmLayoutCtx] private def elabLayoutCtx : CommandElab := fun stx => do
  let ctx : Ident := ⟨stx[2]⟩
  let spans := stx[3].getArgs
  unless 2 ≤ spans.size && spans.size ≤ 6 do
    throwErrorAt stx "svm_layout_ctx requires two to six spans"
  let mut ptrs : Array Ident := #[]
  let mut sizes : Array Term := #[]
  for span in spans do
    let (ptr, size) ← match span with
      | `(svmLayoutSpan| ($ptr:ident : $kind:ident)) =>
        pure (ptr, (mkIdentFrom kind (kind.getId ++ `size) : Term))
      | `(svmLayoutSpan| ($ptr:ident : $kind:ident, size := $size:term)) =>
        unless kind.getId == `Ptr || kind.getId == `ptr do
          throwErrorAt kind "explicit sizes require Ptr"
        pure (ptr, ← `(($size : UInt64)))
      | _ => throwUnsupportedSyntax
    unless ptr.getId.isAtomic && !(ptrs.any (·.getId == ptr.getId)) do
      throwErrorAt ptr "expected a distinct, unqualified span name"
    ptrs := ptrs.push ptr
    sizes := sizes.push size
  let mut fields := #[]
  for i in [:ptrs.size] do
    let ptr := ptrs[i]!
    let size := sizes[i]!
    fields := fields.push (← `(Lean.Parser.Command.structSimpleBinder|
      $(layoutName "valid_" ptr):ident : SpanValid $ptr $size))
    fields := fields.push (← `(Lean.Parser.Command.structSimpleBinder|
      $(layoutName "above_" ptr):ident : STACK_MEM_HI.toNat ≤ ($ptr).toNat))
    for j in [i+1:ptrs.size] do
      fields := fields.push (← `(Lean.Parser.Command.structSimpleBinder|
        $(pairName "disj_" ptr ptrs[j]!):ident : spansDisjoint $ptr $size $(ptrs[j]!) $(sizes[j]!)))
  let doc := stx[0].getOptional?.map (⟨·⟩ : Syntax → TSyntax `Lean.Parser.Command.docComment)
  let explicit := #[← `(bracketedBinderF| ($ptrs:ident* : Ptr))]
  let implicit := #[← `(bracketedBinderF| {$ptrs:ident* : Ptr})]
  elabCommand (← `(command| $[$doc]? structure $ctx:ident $explicit:bracketedBinder* : Prop where $[$fields]*))
  let ctxType ← `($ctx $ptrs*)
  -- Use qualified declaration names so the elaborator does not change the caller's namespace.
  let qualify := fun (id : Ident) => mkIdentFrom id (ctx.getId ++ id.getId)
  for i in [:ptrs.size] do
    let p := ptrs[i]!
    let sz := sizes[i]!
    let valid := qualify (layoutName "valid_" p)
    elabCommand (← `(command|
      theorem $(qualify (layoutName "inAccMem_" p)):ident $implicit:bracketedBinder* (h : $ctxType) :
          WireAuto.CpiBufAuto.inAccMem $p ($sz).toNat := $valid h))
    for j in [:ptrs.size] do
      if i == j then continue
      let q := ptrs[j]!
      let n := sizes[j]!
      let disj := qualify (pairName "disj_" p q)
      if j < i then
        let forward := qualify (pairName "disj_" q p)
        elabCommand (← `(command|
          theorem $disj $implicit:bracketedBinder* (h : $ctxType) :
              spansDisjoint $p $sz $q $n := spansDisjoint_symm ($forward h)))
      let disjIn := qualify (pairName "disj_inSpan_" p q)
      let label := "preserves_" ++ p.getId.toString ++ "_of_write_" ++ q.getId.toString
      let preserve := qualify (mkIdentFrom p (Name.mkSimple label))
      let below := qualify (mkIdentFrom p (Name.mkSimple (label ++ "_belowSp")))
      elabCommand (← `(command|
        theorem $disjIn $implicit:bracketedBinder* (h : $ctxType) {x : Ptr}
            (hx : inSpan $p $sz x) : ¬ inSpan $q $n x :=
          not_inSpan_of_spansDisjoint (spansDisjoint_symm ($disj h)) hx))
      elabCommand (← `(command|
        theorem $preserve $implicit:bracketedBinder* (h : $ctxType) {s s' : SvmState}
            (frame : MemStackOr s s' (inSpan $q $n)) : AccMemUnchanged s s' $p $sz :=
          frame.accMemUnchanged ($valid h) (fun _ hx => $disjIn h hx)))
      elabCommand (← `(command|
        theorem $below $implicit:bracketedBinder* (h : $ctxType) {s s' : SvmState}
            (frame : MemBelowSpOr s s' (inSpan $q $n))
            (bound : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : AccMemUnchanged s s' $p $sz :=
          $preserve h (frame.to_memStackOr bound)))

end Layout

section Readback
open Lean Meta Elab Tactic

private structure ReadWriteOps where
  width : Nat
  read : Name
  write : Name
  store : Name
  storeOk : Name
  same : Name
  outside : Name
  range : Name

private def readWriteOps : Array ReadWriteOps := #[
  ⟨1, ``SvmState.readU8, ``SvmState.writeU8, ``storeU8, ``storeU8_ok_iff,
    ``readU8_writeU8_same, ``mem_writeU8_outside, ``readU8_eq_of_memEqRange⟩,
  ⟨2, ``SvmState.readU16, ``SvmState.writeU16, ``storeU16, ``storeU16_ok_iff,
    ``readU16_writeU16_same, ``mem_writeU16_outside, ``readU16_eq_of_memEqRange⟩,
  ⟨4, ``SvmState.readU32, ``SvmState.writeU32, ``storeU32, ``storeU32_ok_iff,
    ``readU32_writeU32_same, ``mem_writeU32_outside, ``readU32_eq_of_memEqRange⟩,
  ⟨8, ``SvmState.readU64, ``SvmState.writeU64, ``storeU64, ``storeU64_ok_iff,
    ``SvmState.readU64_writeU64_same, ``mem_writeU64_outside_span, ``readU64_eq_of_memEqRange⟩,
  ⟨32, ``readPubkey, ``writePubkey, ``storePubkeyAt, ``storePubkeyAt_ok_iff,
    ``readPubkey_writePubkey_same, ``mem_writePubkey_outside_span, ``readPubkey_eq_of_memEqRange⟩]

private inductive StateStep where
  | equal (before after proof : Expr)
  | outside (before after region proof : Expr)
  | range (before after base size proof : Expr)

private def call (name : Name) (args : Array Expr) : Expr := mkAppN (mkConst name) args

private def storeEquality (lhs rhs proof : Expr) : MetaM (Option StateStep) := do
  unless rhs.isAppOfArity ``SvmStep.ok 3 do return none
  let lhs ← match lhs.getAppFn.constName? with
    | some (.str _ name) =>
      if name.startsWith "set_" then pure ((← unfoldDefinition? lhs).getD lhs) else pure lhs
    | _ => pure lhs
  let some ops := readWriteOps.find? (lhs.isAppOfArity ·.store 4) | return none
  let args := lhs.getAppArgs
  let after := rhs.appArg!
  let mut okArgs := args.extract 0 3
  if ops.width != 32 then
    okArgs := okArgs.push rhs.getAppArgs[1]!
  let ok := call ops.storeOk (okArgs ++ #[args[3]!, after])
  let eq ← mkAppM ``Iff.mp #[ok, proof]
  let some (_, _, result) := (← inferType eq).eq? | return none
  return some (.equal result after eq)

private def belowStep (bound s t writes proof : Expr) : MetaM StateStep := do
  let region ← withLocalDeclD `x (mkConst ``UInt64) fun x => do
    let lt ← mkAppM ``LT.lt #[call ``UInt64.toNat #[x], bound]
    mkLambdaFVars #[x] (mkApp2 (mkConst ``Or) lt (writes.beta #[x]))
  return .outside s t region proof

private def stackBound (state : Expr) : Expr :=
  call ``UInt64.toNat #[call ``SvmState.stackSp #[state]]

private def stepOfHyp (type proof : Expr) : MetaM (Option StateStep) := do
  let args := type.getAppArgs
  match type.getAppFn.constName? with
  | some ``MemStackOr =>
    return some (.outside args[0]! args[1]! (call ``stackOrRegion #[args[2]!]) proof)
  | some ``MemBelowSpOr =>
    return some (← belowStep (stackBound args[0]!) args[0]! args[1]! args[2]! proof)
  | some ``MemBelowBoundOr =>
    return some (← belowStep args[0]! args[1]! args[2]! args[3]! proof)
  | some ``StepFrame =>
    let mem ← mkAppM ``StepFrame.mem #[proof]
    return some (← belowStep (stackBound args[1]!) args[1]! args[2]! args[0]! mem)
  | some ``AccMemUnchanged =>
    return some (.range args[0]! args[1]! args[2]! args[3]! (← mkAppM ``AccMemUnchanged.symm #[proof]))
  | some ``memEqOutside | some ``memEqRange =>
    unless args[0]!.isAppOfArity ``SvmState.mem 1 && args[1]!.isAppOfArity ``SvmState.mem 1 do
      return none
    let s := args[1]!.appArg!
    let t := args[0]!.appArg!
    if type.isAppOf ``memEqOutside then
      return some (.outside s t args[2]! proof)
    return some (.range s t args[2]! args[3]! proof)
  | _ =>
    let some (ty, lhs, rhs) := type.eq? | return none
    if ty.isConstOf ``SvmState then
      return some (.equal lhs rhs (← mkEqSymm proof))
    unless ty.isAppOfArity ``SvmStep 1 do return none
    let result ← storeEquality lhs rhs proof
    if result.isSome then return result
    storeEquality rhs lhs (← mkEqSymm proof)

private structure ReadContext where
  steps : Array StateStep := #[]
  geometry : Array Expr := #[]

private def isGeometry (ty : Expr) : Bool :=
  ty.isAppOf ``SpanValid || ty.isAppOf ``spansDisjoint || ty.isAppOf ``LE.le ||
    ty.isAppOf ``LT.lt || ty.isAppOf ``WireAuto.CpiBufAuto.inAccMem

private def readContext : MetaM ReadContext := do
  let env ← getEnv
  let mut result : ReadContext := {}
  let mut reverseRaw := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let proof := decl.toExpr
    if let some step ← stepOfHyp ty proof then
      result := { result with steps := result.steps.push step }
      -- A raw memory equality can be written with either memory map first.
      match step with
      | .outside s t region h =>
        if ty.isAppOf ``memEqOutside then
          reverseRaw := reverseRaw.push (.outside t s region (← mkAppM ``memEqOutside_symm #[h]))
      | .range s t base sz h =>
        if ty.isAppOf ``memEqRange then
          reverseRaw := reverseRaw.push (.range t s base sz (← mkAppM ``memEqRange_symm #[h]))
      | _ => pure ()
    let some name := ty.getAppFn.constName? | continue
    unless isStructure env name && (← isProp ty) do continue
    for field in getStructureFields env name do
      let some proj := getProjFnForField? env name field | continue
      let projected ← mkAppM proj #[proof]
      if isGeometry (← inferType projected) then
        result := { result with geometry := result.geometry.push projected }
  return { result with steps := result.steps ++ reverseRaw }

private def geometryTac : TacticM (TSyntax `tactic) :=
  `(tactic| first
    | assumption
    | (simp (config := { failIfUnchanged := false }) only
        [SpanValid, WireAuto.CpiBufAuto.inAccMem, spansDisjoint, stackOrRegion, inSpan,
         MathAuto.eq_iff_toNat, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
         STACK_MEM_HI, UInt64.reduceToNat, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, u64_add_0,
         writeU8_stackSp, writeU16_stackSp, writeU32_stackSp, writeU64_stackSp, writePubkey_stackSp] at *
       first
       | omega
       | (simp (config := { failIfUnchanged := false }) (disch := omega) only
            [MathAuto.toNat_add_eq, UInt64.reduceToNat, Nat.reducePow] at *
          omega)
       | (simp (config := { failIfUnchanged := false }) only
            [UInt64.toNat_add, UInt64.reduceToNat, Nat.reducePow] at *
          omega)))

private def proveSide (ctx : ReadContext) (ty : Expr) (tac : TSyntax `tactic) :
    TacticM (Option Expr) := do
  let saved ← Tactic.saveState
  let goal ← mkFreshExprSyntheticOpaqueMVar ty
  let mut g := goal.mvarId!
  for fact in ctx.geometry do
    let (_, next) ← g.note (← mkFreshUserName `layout) fact
    g := next
  let goals ← getGoals
  setGoals [g]
  try
    withMainContext do
      let env ← getEnv
      let mut names := (← getMainTarget).foldConsts #[] fun n ns => ns.push n
      for d in ← getLCtx do
        if isGeometry d.type then
          names := d.type.foldConsts names fun n ns => ns.push n
      let mut rules := #[]
      for n in names do
        let some (.defnInfo info) := env.find? n | continue
        unless info.hints matches .abbrev do continue
        unless ← withReducible (isDefEq info.type (mkConst ``UInt64)) do continue
        unless rules.contains n do rules := rules.push n
      unless rules.isEmpty do
        let simpRules ← rules.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
        evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only [$simpRules,*] at *))
      evalTactic tac
    unless (← getUnsolvedGoals).isEmpty do
      saved.restore
      return none
    setGoals goals
    return some (← instantiateMVars goal)
  catch _ =>
    saved.restore
    return none

private def widthExpr (width : Nat) : TacticM Expr :=
  elabTerm (⟨Syntax.mkNumLit (toString width)⟩ : Term) (some (mkConst ``UInt64))

private def noWrap (ctx : ReadContext) (addr : Expr) (width : Nat) : TacticM (Option Expr) := do
  let addr ← Term.exprToSyntax addr
  let width : Term := ⟨Syntax.mkNumLit (toString width)⟩
  let ty ← elabTerm (← `(($addr : UInt64).toNat + $width ≤ 2 ^ 64)) none
  proveSide ctx ty (← geometryTac)

private def readFromRange (ops : ReadWriteOps) (post pre addr range : Expr)
    (bound : Option Expr) : Expr :=
  call ops.range (#[post, pre, addr] ++ bound.toArray ++ #[range])

private def fromOutside (ctx : ReadContext) (s t addr region frame : Expr)
    (ops : ReadWriteOps) (readBound : Option Expr) : TacticM (Option Expr) := do
  let sz ← widthExpr ops.width
  let ty ← withLocalDeclD `x (mkConst ``UInt64) fun x => do
    mkForallFVars #[x] (← mkArrow (call ``inSpan #[addr, sz, x])
      (mkApp (mkConst ``Not) (region.beta #[x])))
  let arith ← geometryTac
  let some disj ← proveSide ctx ty (← `(tactic| first
    | assumption
    | (intro x hx; $arith:tactic)
    | (intro x hx; repeat' apply not_or_intro
       all_goals first | solve_by_elim (maxDepth := 2) only [*] | $arith:tactic))) | return none
  let range ← mkAppM ``memEqRange_of_memEqOutside #[frame, disj]
  return some (readFromRange ops t s addr range readBound)

private def fromRange (ctx : ReadContext) (s t addr base size frame : Expr)
    (ops : ReadWriteOps) (readBound : Option Expr) : TacticM (Option Expr) := do
  let addrTerm ← Term.exprToSyntax addr
  let baseTerm ← Term.exprToSyntax base
  let sizeTerm ← Term.exprToSyntax size
  let width : Term := ⟨Syntax.mkNumLit (toString ops.width)⟩
  let arith ← geometryTac
  let lower ← elabTerm (← `(($baseTerm : UInt64).toNat ≤ ($addrTerm : UInt64).toNat)) none
  let upper ← elabTerm (← `(($addrTerm : UInt64).toNat + $width ≤
    ($baseTerm : UInt64).toNat + ($sizeTerm : UInt64).toNat)) none
  let some lo ← proveSide ctx lower arith | return none
  let some hi ← proveSide ctx upper arith | return none
  let sz ← widthExpr ops.width
  let range := call ``memEqRange_sub
    #[call ``SvmState.mem #[t], call ``SvmState.mem #[s], addr, sz, base, size, frame, lo, hi]
  return some (readFromRange ops t s addr range readBound)

private def throughWrite (ctx : ReadContext) (ops : ReadWriteOps) (state addr : Expr) :
    TacticM (Option Expr) := do
  let some w := readWriteOps.find? (state.isAppOfArity ·.write 3) | return none
  let args := state.getAppArgs
  let src := args[0]!
  let dest := args[1]!
  let value := args[2]!
  if ops.width == w.width then
    let addrEq ← if ← withReducible (isDefEq addr dest) then
        pure (some (← mkEqRefl addr))
      else
        let ty ← mkEq addr dest
        let arith ← geometryTac
        proveSide ctx ty (← `(tactic| (rw [UInt64.toNat_inj.symm]; $arith:tactic)))
    if let some eq := addrEq then
      let sameArgs := #[src, dest, value]
      let same ← if w.width != 32 then pure (some (call w.same sameArgs)) else do
        let bound ← noWrap ctx dest w.width
        pure (bound.map fun h => call w.same (sameArgs.push h))
      if let some same := same then
        let congr ← mkCongrArg (mkApp (mkConst ops.read) state) eq
        return some (← mkEqTrans congr same)
  let writeBound ← if w.width == 1 then pure none else noWrap ctx dest w.width
  if w.width != 1 && writeBound.isNone then return none
  let readBound ← if ops.width == 1 then pure none else noWrap ctx addr ops.width
  if ops.width != 1 && readBound.isNone then return none
  let size ← widthExpr w.width
  let region := call ``inSpan #[dest, size]
  let frame ← withLocalDeclD `x (mkConst ``UInt64) fun x => do
    mkLambdaFVars #[x] (← withLocalDeclD `hx (mkApp (mkConst ``Not) (mkApp region x)) fun hx =>
      mkLambdaFVars #[hx] (call w.outside (#[src, dest, x, value] ++ writeBound.toArray ++ #[hx])))
  fromOutside ctx src state addr region frame ops readBound

private def readView (expr : Expr) : MetaM (Option (ReadWriteOps × Expr × Expr)) := do
  let expr ← withReducible (zetaReduce expr.consumeMData)
  let some ops := readWriteOps.find? (expr.isAppOfArity ·.read 2) | return none
  return some (ops, expr.appFn!.appArg!, expr.appArg!)

private def visitSteps (ctx : ReadContext) (e : Expr) (visit : Expr → TacticM (Option Expr)) :
    TacticM (Option Expr) := do
  let some (ops, state, addr) ← readView e | return none
  let state ← withReducible (zetaReduce state)
  if let some eq ← throughWrite ctx ops state addr then
    if let some result ← visit eq then return some result
  let mut bounds : Option (Option Expr) := none
  for step in ctx.steps do
    let eq ← match step with
      | .equal s t h =>
        let proof ← if ← withReducible (isDefEq state t) then pure (some h)
          else if ← withReducible (isDefEq state s) then pure (some (← mkEqSymm h)) else pure none
        if let some h := proof then
          let f ← withLocalDeclD `s (mkConst ``SvmState) fun v =>
            mkLambdaFVars #[v] (call ops.read #[v, addr])
          pure (some (← mkCongrArg f h))
        else pure none
      | .outside s t _ _ | .range s t _ _ _ =>
        unless ← withReducible (isDefEq state t) do continue
        if ← withReducible (isDefEq s t) then continue
        if bounds.isNone then
          bounds := some (← if ops.width == 1 then pure none else noWrap ctx addr ops.width)
        let bound := bounds.get!
        if ops.width != 1 && bound.isNone then continue
        match step with
        | .outside s t region h => fromOutside ctx s t addr region h ops bound
        | .range s t base size h => fromRange ctx s t addr base size h ops bound
        | _ => pure none
    if let some eq := eq then
      if let some result ← visit eq then return some result
  return none

private partial def solveRead (ctx : ReadContext) (lhs rhs : Expr)
    (seen : List (Expr × Expr) := []) : TacticM (Option Expr) := do
  if ← withReducible (isDefEq lhs rhs) then return some (← mkEqRefl lhs)
  if seen.contains (lhs, rhs) then return none
  let seen := (lhs, rhs) :: seen
  let forward ← visitSteps ctx lhs fun eq => do
    let next := (← inferType eq).eq?.get!.2.2
    let some tail ← solveRead ctx next rhs seen | return none
    return some (← mkEqTrans eq tail)
  if forward.isSome then return forward
  visitSteps ctx rhs fun eq => do
    let next := (← inferType eq).eq?.get!.2.2
    let some head ← solveRead ctx lhs next seen | return none
    return some (← mkEqTrans head (← mkEqSymm eq))

private def typedReaders (expr : Expr) : CoreM (Array Ident) := do
  let env ← getEnv
  let names := expr.foldConsts #[] fun name acc =>
    match name with
    | .str ns "read" =>
      if isStructure env ns && env.contains (ns ++ `read_eq_of_mem_agree) then
        let inj := (getStructureCtor env ns).name ++ `injEq
        if env.contains inj then acc ++ #[name, inj] else acc.push name
      else acc
    | _ => acc
  return names.map mkIdent

private def evalFieldEq (typed : Bool) : TacticM Unit := focus do
  -- whole `svm_struct` records and their fields: one generated lemma per step, no unfolding
  if typed then
    if ← StructUpdateAuto.closeStructRead (← getMainGoal) then
      replaceMainGoal []
      return
  if typed then withMainContext do
    let readers ← typedReaders (← getMainTarget)
    unless readers.isEmpty do
      let rules ← readers.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:term)
      evalTactic (← `(tactic| simp only [$rules,*] <;> repeat' apply And.intro))
  for goal in ← getUnsolvedGoals do
    setGoals [goal]
    withMainContext do
      let target ← goal.getType
      let some (_, lhs, rhs) := (← whnf target).eq?
        | throwError "expected a read equality:{indentExpr target}"
      let some proof ← solveRead (← readContext) lhs rhs
        | throwError "missing state or span facts for readback:{indentExpr target}"
      unless ← isDefEq (← inferType proof) target do
        throwError "generated proof does not match the read equality:{indentExpr target}"
      goal.assign proof
  setGoals []

/-- Close a raw scalar or public-key read equality through writes and local memory frames. -/
elab "svm_raw_read" : tactic => evalFieldEq false

/-- Like `svm_raw_read`, with support for `svm_struct` records and their field projections. -/
elab "svm_field_eq" : tactic => evalFieldEq true

end Readback

namespace PureMathAuto

open MathSpecs (ceilDiv)

/-- Splitting a position before flooring cannot increase the combined allocation. -/
theorem mul_div_add_mul_div_le (a b rate d : Nat) (hd : 0 < d) :
    a * rate / d + b * rate / d ≤ (a + b) * rate / d := by
  rw [Nat.add_mul]
  exact div_add_div_le _ _ _ hd

/-- Subtracting a floored allocation leaves at least the floored complementary allocation. -/
theorem sub_floor_mul_ge (a b d : Nat) (hb : b ≤ d) :
    a * (d - b) / d ≤ a - a * b / d := by
  by_cases hd : d = 0
  · simp [hd]
  have h := mul_div_add_mul_div_le b (d - b) a d (Nat.pos_of_ne_zero hd)
  rw [Nat.add_sub_of_le hb, Nat.mul_comm d a, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd),
    Nat.mul_comm b a, Nat.mul_comm (d - b) a] at h
  omega

/-- The ceiling allocation times the denominator covers the original numerator. -/
theorem ceil_mul_div_ge (a b d : Nat) (hd : 0 < d) : a * b ≤ ceilDiv (a * b) d * d :=
  MathSpecs.ceilDiv_mul_ge _ _ hd

/-- A funded transfer between two natural-number balances conserves their sum. -/
theorem sum_conserved_of_transfer {src dst amount : Nat} (h : amount ≤ src) :
    (src - amount) + (dst + amount) = src + dst := by omega

/-- Flooring a basis-point rate of at most 100% cannot exceed the input amount. -/
theorem bps_scale_le (a bps : Nat) (h : bps ≤ 10000) : a * bps / 10000 ≤ a :=
  MathSpecs.floorMulDiv_le_left a bps 10000 h

/-- A floored basis-point share and its ceiled complement add up to the input amount. -/
theorem bps_complement_sum (a bps : Nat) (h : bps ≤ 10000) :
    a * bps / 10000 + ceilDiv (a * (10000 - bps)) 10000 = a := by
  have hSum : a * bps + a * (10000 - bps) = a * 10000 := by
    rw [← Nat.mul_add, Nat.add_sub_of_le h]
  unfold ceilDiv
  omega

/-- Restore the original amount after a natural-number subtraction within its balance. -/
theorem sat_sub_add_cancel_of_le {a b : Nat} (h : b ≤ a) : a - b + b = a :=
  Nat.sub_add_cancel h

/-- Addition and subtraction cancel in modular `UInt64` arithmetic. -/
theorem u64_add_sub_cancel (a b : UInt64) : a + b - b = a :=
  UInt64.add_sub_cancel a b

/-- An upper bound on the numerator yields an upper bound on its floor quotient. -/
theorem div_le_of_mul_le {n d q : Nat} (h : n ≤ q * d) : n / d ≤ q :=
  Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm d q] using h)

/-- A bound below the numerator yields a lower bound on its floor quotient for positive divisors. -/
theorem le_div_of_mul_le {n d q : Nat} (hd : 0 < d) (h : q * d ≤ n) : q ≤ n / d :=
  (Nat.le_div_iff_mul_le hd).2 h

private theorem u64_div_mul_toNat (a d : UInt64) :
    ((a / d) * d).toNat = a.toNat / d.toNat * d.toNat := by
  apply MathAuto.toNat_mul_eq
  rw [UInt64.toNat_div]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) a.toNat_lt

/-- Normalize unsigned arithmetic and prove common floor/ceiling quotient bounds with Lean core. -/
macro "svm_nat_div" : tactic => do
  let rules ← `(tactic| solve_by_elim only [*, Nat.div_le_div_right, Nat.mul_le_mul,
    Nat.mul_le_mul_left, Nat.mul_le_mul_right, MathSpecs.ceilDiv_mono, MathSpecs.ceilDiv_mul_ge,
    MathSpecs.floor_le_ceil, MathSpecs.ceil_le_floor_add_one, MathAuto.ceilDiv_mul_lt,
    Nat.div_mul_le_self, div_le_of_mul_le, le_div_of_mul_le,
    mul_div_add_mul_div_le, sub_floor_mul_ge, ceil_mul_div_ge, sum_conserved_of_transfer,
    bps_scale_le, bps_complement_sum, sat_sub_add_cancel_of_le, u64_add_sub_cancel])
  let quotients ← `(tactic| simp (config := { failIfUnchanged := false }) (disch := omega) only
    [MathAuto.ceilDiv_le_iff, Nat.le_div_iff_mul_le, Nat.div_lt_iff_lt_mul,
     Nat.div_le_iff_le_mul, Nat.lt_div_iff_mul_lt] at *)
  `(tactic| first
    | $rules:tactic
    | (simp (config := { failIfUnchanged := false }) only
        [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, MathAuto.eq_iff_toNat, UInt64.toNat_div,
         u64_div_mul_toNat, UInt64.reduceToNat, Nat.reducePow, MathSpecs.ceilMulDiv, MathSpecs.floorMulDiv] at *
       simp (config := { failIfUnchanged := false }) (disch := omega) only
        [MathAuto.toNat_add_eq, MathAuto.toNat_sub_eq, MathAuto.toNat_mul_eq] at *
       first
       | $rules:tactic
       | omega
       | ($quotients:tactic; omega)
       | (simp (config := { failIfUnchanged := false }) only [MathAuto.ceilDiv_eq] at *
          $quotients:tactic
          omega)
       | u64_arith))

/-- Prove unsigned division bounds, including their natural-number formulations. -/
macro "u64_div_bounds" : tactic => `(tactic| svm_nat_div)

end PureMathAuto

namespace SelfTest

svm_struct Dex where
  | amount : u64
  | flags : u32
  | mode : u8
  | owner : pubkey @ 16
  | count : u16 @ 48

svm_struct Mkt where
  | price : u64

svm_struct Pfl where
  | stake : u64

svm_struct Leg where
  | fee : u32

svm_layout_ctx Four (dex : Dex) (mkt : Mkt) (pfl : Pfl) (leg : Leg)

example {d m p l : Ptr} (ctx : Four d m p l) {s t : SvmState} (h : MemStackOr s t (inSpan m Mkt.size)) :
    AccMemUnchanged s t d Dex.size ∧ spansDisjoint l Leg.size p Pfl.size ∧ spansDisjoint p Pfl.size l Leg.size :=
  ⟨ctx.preserves_dex_of_write_mkt h, ctx.disj_leg_pfl, ctx.disj_pfl_leg⟩

example {p : Ptr} (s : SvmState) (v : UInt64) :
    (s.writeU64 p v).readU64 p = v := by svm_raw_read

example {p : Ptr} (s : SvmState) (v : UInt32) (h : SpanValid p Dex.size) :
    (s.writeU32 (p + 8) v).readU64 p = s.readU64 p := by svm_raw_read

example {p : Ptr} (s t : SvmState) (v : UInt32) (h : SpanValid p Dex.size)
    (hw : Dex.set_flags p v s = .ok () t) :
    Dex.read t p = { Dex.read s p with flags := v } := by svm_field_eq

-- The four layouts have six forward pairs and six reverse accessors.
example {d m p l : Ptr} (ctx : Four d m p l) :
    spansDisjoint d Dex.size m Mkt.size ∧ spansDisjoint d Dex.size p Pfl.size ∧
    spansDisjoint d Dex.size l Leg.size ∧ spansDisjoint m Mkt.size p Pfl.size ∧
    spansDisjoint m Mkt.size l Leg.size ∧ spansDisjoint p Pfl.size l Leg.size :=
  ⟨ctx.disj_dex_mkt, ctx.disj_dex_pfl, ctx.disj_dex_leg, ctx.disj_mkt_pfl, ctx.disj_mkt_leg, ctx.disj_pfl_leg⟩

example {d m p l : Ptr} (ctx : Four d m p l) :
    spansDisjoint m Mkt.size d Dex.size ∧ spansDisjoint p Pfl.size d Dex.size ∧
    spansDisjoint l Leg.size d Dex.size ∧ spansDisjoint p Pfl.size m Mkt.size ∧
    spansDisjoint l Leg.size m Mkt.size ∧ spansDisjoint l Leg.size p Pfl.size :=
  ⟨ctx.disj_mkt_dex, ctx.disj_pfl_dex, ctx.disj_leg_dex, ctx.disj_pfl_mkt, ctx.disj_leg_mkt, ctx.disj_leg_pfl⟩

svm_layout_ctx Two (dex : Dex) (other : Ptr, size := 64)
svm_layout_ctx Three (dex : Dex) (mkt : Mkt) (pfl : Pfl)
svm_layout_ctx Five (dex : Dex) (mkt : Mkt) (pfl : Pfl) (leg : Leg) (pool : ptr, size := 16)
svm_layout_ctx Six
  (dex : Dex) (mkt : Mkt) (pfl : Pfl) (leg : Leg) (pool : ptr, size := 16) (receipt : Ptr, size := 32)

section MixedChain

variable {d m p l : Ptr} (ctx : Four d m p l)
  {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : SvmState}
  {amount : UInt64} {flags : UInt32} {mode : UInt8} {key : Pubkey}
  (h₁ : s₁ = s₀.writeU64 (d + Dex.amountOff) amount)
  (h₂ : s₂ = s₁.writeU32 (d + Dex.flagsOff) flags)
  (h₃ : s₃ = s₂.writeU8 (d + Dex.modeOff) mode)
  (h₄ : s₄ = writePubkey s₃ (d + Dex.ownerOff) key)
  (h₅ : MemBelowSpOr s₄ s₅ (inSpan m Mkt.size))
  (h₆ : StepFrame (inSpan l Leg.size) s₅ s₆)
  (sp₄ : s₄.stackSp.toNat ≤ STACK_MEM_HI.toNat)
  (sp₅ : s₅.stackSp.toNat ≤ STACK_MEM_HI.toNat)

-- Include the full mixed chain in both examples, including steps discovered only by the tactic.
include ctx h₁ h₂ h₃ h₄ h₅ h₆ sp₄ sp₅ in
private theorem mixed_read_written : s₆.readU64 (d + Dex.amountOff) = amount := by svm_field_eq

include ctx h₁ h₂ h₃ h₄ h₅ h₆ sp₄ sp₅ in
private theorem mixed_read_untouched :
    s₆.readU16 (d + Dex.countOff) = s₀.readU16 (d + Dex.countOff) := by svm_field_eq

include ctx h₄ h₅ h₆ sp₄ sp₅ in
private theorem mixed_read_key : readPubkey s₆ (d + Dex.ownerOff) = key := by svm_field_eq

end MixedChain

-- A 35-field record: `svm_field_eq` uses the generated lemmas instead of unfolding every field.
open StructUpdateAuto.Bench in
example (p : Ptr) (s₀ s₁ s₂ s₃ : SvmState) (seq fee : UInt64) (admin : Pubkey)
    (hp : SpanValid p Market.size) (h₁ : Market.set_seq p seq s₀ = .ok () s₁)
    (h₂ : Market.set_feeBps p fee s₁ = .ok () s₂) (h₃ : Market.set_admin p admin s₂ = .ok () s₃) :
    Market.read s₃ p = { Market.read s₀ p with seq, feeBps := fee, admin } := by
  svm_field_eq

example {p q : Ptr} {s t : SvmState} (hp : SpanValid p Dex.size) (_hq : SpanValid q Mkt.size)
    (hd : spansDisjoint p Dex.size q Mkt.size)
    (h : memEqOutside t.mem s.mem (inSpan q Mkt.size)) :
    (Dex.read t p).count = (Dex.read s p).count := by svm_field_eq

example {p q : Ptr} {s mid t : SvmState} {v : UInt64} (hp : SpanValid p Dex.size)
    (hd : spansDisjoint p Dex.size q Mkt.size) (hw : mid = s.writeU64 p v)
    (h : memEqOutside mid.mem t.mem (inSpan q Mkt.size)) :
    t.readU64 p = v := by svm_raw_read

example {p ro wo : Ptr} {s : SvmState} {v : UInt32} (hp : SpanValid p Dex.size)
    (hr : ro.toNat + 8 ≤ Dex.size.toNat) (hw : wo.toNat + 4 ≤ Dex.size.toNat)
    (hd : ro.toNat + 8 ≤ wo.toNat ∨ wo.toNat + 4 ≤ ro.toNat) :
    (s.writeU32 (p + wo) v).readU64 (p + ro) = s.readU64 (p + ro) := by svm_raw_read

example {p : Ptr} {s t : SvmState} (hp : SpanValid p Dex.size)
    (h : AccMemUnchanged s t p Dex.size) :
    Dex.read t p = Dex.read s p := by svm_field_eq

example {p : Ptr} {s t : SvmState} {v : UInt16}
    (h : Dex.set_count p v s = .ok () t) :
    t.readU16 (p + Dex.countOff) = v := by svm_raw_read

example {p : Ptr} {s t : SvmState} {v : Pubkey} (hp : SpanValid p Dex.size)
    (h : Dex.set_owner p v s = .ok () t) :
    Dex.read t p = { Dex.read s p with owner := v } := by svm_field_eq

example (s t : SvmState) (p q : Ptr)
    (_hp : SpanValid p Dex.size) (_hq : SpanValid q Mkt.size)
    (_h : MemStackOr s t (inSpan q Mkt.size)) (_val : UInt32) : True := by
  fail_if_success have : (s.writeU32 (p + 4) _val).readU64 p = s.readU64 p := by svm_field_eq
  fail_if_success have : t.readU64 p = s.readU64 p := by svm_field_eq
  trivial

example {n d q : Nat} (hd : 0 < d) (h : q * d ≤ n) : q ≤ n / d := by svm_nat_div

example {a b d : UInt64} (h : a.toNat ≤ b.toNat * d.toNat) :
    a / d ≤ b := by u64_div_bounds

example {a b d : Nat} (hd : 0 < d) (h : a ≤ b * d) :
    MathSpecs.ceilDiv a d ≤ b := by svm_nat_div

example {a b c d : Nat} (h : a ≤ b) : a * c / d ≤ b * c / d := by svm_nat_div

example {n d q : Nat} (hd : 0 < d) (h : q * d ≤ n) :
    q ≤ MathSpecs.ceilDiv n d := by svm_nat_div

example (a d : UInt64) : (a / d) * d ≤ a := by u64_div_bounds

example {a b d q : UInt64} (ha : a.toNat + b.toNat < 2 ^ 64)
    (h : a.toNat + b.toNat ≤ q.toNat * d.toNat) :
    (a + b) / d ≤ q := by u64_div_bounds

end SelfTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.StructFrameAuto."

end LeanSVM.Verify.StructFrameAuto

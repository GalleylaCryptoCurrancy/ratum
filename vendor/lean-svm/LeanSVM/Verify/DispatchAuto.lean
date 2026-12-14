import LeanSVM.Verify.TxEnv
import LeanSVM.Verify.CpiLoopSpecs

/-!
# Handler wiring

Exact successful-run elimination for serialized account prefixes and arbitrary CPI targets.
The account tactic retains guards and the CPI tactic retains both syscall result cases.
-/

namespace LeanSVM.Verify.DispatchAuto

open LeanSVM MathSpecs
open Lean Elab Tactic Meta

/-- Exact cursors for a serialized transaction. The instruction follows the entire account list,
including suffix slots the handler does not visit. -/
structure AccountCursorChain (s : SvmState) (input : Ptr) (specs : List SerializedAccSpec)
    (ixLen : UInt64) : Prop where
  parse : Input.parseIxOnly input s =
    .ok (UInt64.ofNat specs.length, accPtr input specs 0,
      ⟨afterAccsPtr input specs + 8, ixLen⟩, afterAccsPtr input specs + 8 + ixLen) s
  next : ∀ i, i < specs.length →
    AccountView.nextCursor (accPtr input specs i) s = .ok (accPtr input specs (i + 1)) s

theorem AccountCursorChain.of_valid {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {len : UInt64} (valid : ValidSerializedInput s input specs len) : AccountCursorChain s input specs len :=
  ⟨valid.parseIxOnly_valid, fun _ hi => valid.nextCursor_at hi⟩

private theorem bindKnown {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {r : β} {s t : SvmState}
    (step : m s = .ok a s) (run : (m >>= f) s = .ok r t) : f a s = .ok r t := by
  obtain ⟨v, u, hv, tail⟩ := (bind_ok_iff ..).mp run
  rw [step] at hv
  cases hv
  exact tail

private theorem bindNonDup {β : Type} {a : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    {s t : SvmState} {r : β} (run : (AccountView.requireNonDup a err >>= f) s = .ok r t) :
    s.mem a = ABI.nonDupMarker ∧ f () s = .ok r t := by
  obtain ⟨u, v, head, tail⟩ := (bind_ok_iff ..).mp run
  cases u
  obtain ⟨marker, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp head
  exact ⟨marker, tail⟩

private theorem countNat {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {len : UInt64}
    (valid : ValidSerializedInput s input specs len) : (UInt64.ofNat specs.length).toNat = specs.length :=
  UInt64.toNat_ofNat_of_lt valid.lenLt64

private partial def normalize (e : Expr) : MetaM Expr := withIncRecDepth do
  let e := (← instantiateMVars e).headBeta.consumeMData
  if let .letE _ _ val body _ := e then return ← normalize (body.instantiate1 val)
  if e.isAppOfArity ``letFun 4 then return ← normalize (e.appArg!.beta #[e.getArg! 2])
  if let some reduced ← reduceRecMatcher? e then return ← normalize reduced
  return e

private def runParts (run : Expr) : MetaM (Expr × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType run)
  let eq ← if ty.isAppOf ``CpiStep then whnf ty else pure ty
  let some (_, .app action s, out) := eq.eq? | throwError "expected a successful run equation"
  unless out.isAppOfArity ``SvmStep.ok 3 do throwError "expected a successful run equation"
  return (← normalize action, s, out)

private def bindParts? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``SolanaM.bind 4 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

private def note (name : Name) (proof : Expr) : TacticM Expr := withMainContext do
  let (id, g) ← (← getMainGoal).note ((← getLCtx).getUnusedName name) proof
  replaceMainGoal [g]
  return mkFVar id

private def replaceRun (id : Ident) (proof : Expr) : TacticM Unit := withMainContext do
  let old ← getFVarId id
  let (op, s, out) ← runParts proof
  let ty ← mkEq (mkApp op s) out
  let g ← (← getMainGoal).assert id.getId ty proof
  let (_, g) ← g.intro1P
  replaceMainGoal [← g.tryClear old]

private def slotName (tag : String) (i : Nat) : Name := Name.mkSimple (s!"{tag}_{i}")

private def recordSlot (input specs : Expr) (i : Nat) : TacticM Expr := withMainContext do
  let ptr := mkApp3 (mkConst ``accPtr) input specs (mkNatLit i)
  let g ← (← getMainGoal).define (slotName "a" i) (mkConst ``UInt64) ptr
  let (a, g) ← g.intro1P
  replaceMainGoal [g]
  withMainContext do
    let eq ← mkEq (mkFVar a) ptr
    let g ← (← getMainGoal).assert (slotName "h_acc" i) eq (← mkEqRefl ptr)
    let (_, g) ← g.intro1P
    replaceMainGoal [g]
  return ptr

private def validity (id : Ident) : TacticM Expr := withMainContext do
  let e := mkFVar (← getFVarId id)
  let ty ← whnfR (← inferType e)
  if ty.isAppOf ``ValidSerializedInput then return e
  let env ← if ty.isAppOf ``AgaveTxEnv then mkAppM ``AgaveTxEnv.toTxEnv #[e] else pure e
  unless ty.isAppOf ``TxEnv || ty.isAppOf ``AgaveTxEnv do
    throwError "expected a TxEnv, AgaveTxEnv, or ValidSerializedInput hypothesis"
  mkAppM ``TxEnv.hValid #[env]

private def findSlot (slots : Array Expr) (ptr : Expr) (project : Option Name := none) :
    MetaM (Option Nat) := do
  for i in [:slots.size] do
    let addr ← match project with
      | some fn => mkAppM fn #[slots[i]!]
      | none => pure slots[i]!
    if addr == ptr || (← withReducible (isDefEq addr ptr)) then return some i
  return none

private def indexBound (specs : Expr) (i : Nat) : TacticM Expr := withMainContext do
  let len ← mkAppM ``List.length #[specs]
  let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LT.lt #[mkNatLit i, len])
  let saved := ← getGoals
  setGoals [goal.mvarId!]
  try
    withoutRecover do
      evalTactic (← `(tactic| try rw [txAccSpecs_length]))
      evalTactic (← `(tactic| first | assumption | decide | omega))
      unless (← getUnsolvedGoals).isEmpty do throwError "unresolved slot bound"
  catch _ =>
    setGoals saved
    throwError "the account prefix needs a proof that slot {i} is within the meta list"
  setGoals saved
  instantiateMVars goal

private def stepRun (theoremName : Name) (run : Expr) : MetaM Expr :=
  mkAppM theoremName #[run]

private def splitGuard (rule : Name) (run : Expr) (tags : List String) (slot : Option Nat) :
    TacticM (Expr × Array Expr) := withMainContext do
  let both ← stepRun rule run
  let tail ← mkAppM ``And.right #[both]
  let mut facts := #[]
  let mut head ← mkAppM ``And.left #[both]
  for tag in tags do
    let one ← if tags.length == 1 || tag == tags.getLast! then pure head else do
      let fact ← mkAppM ``And.left #[head]
      head ← mkAppM ``And.right #[head]
      pure fact
    facts := facts.push (← note ((slot.map (slotName tag)).getD (Name.mkSimple tag)) one)
  return (tail, facts)

private def accountGuardRule (head : Name) : Option (Name × List String × Option Name) :=
  match head with
  | ``AccountView.requireNonDup | ``LeanSVM.requireNonDup => some (``bindNonDup, ["h_nd"], none)
  | ``checkSigner | ``AccountView.requireSigner | ``LeanSVM.requireSigner =>
    some (``PeelFrameAuto.bind_checkSigner_ok, ["h_sig"], none)
  | ``checkWritable | ``AccountView.requireWritable | ``LeanSVM.requireWritable =>
    some (``PeelFrameAuto.bind_checkWritable_ok, ["h_wr"], none)
  | ``checkOwned => some (``PeelFrameAuto.bind_checkOwned_ok, ["h_own", "h_len"], none)
  | ``checkOwnedMagic => some (``PeelFrameAuto.bind_checkOwnedMagic_ok, ["h_own", "h_len", "h_magic"], none)
  | ``checkMagic => some (``PeelFrameAuto.bind_checkMagic_ok, ["h_magic"], none)
  | ``ConstructiveAuto.requireDataLen => some (``TxEnv.step_requireDataLen, ["h_len"], none)
  | ``ConstructiveAuto.requireOwner => some (``PeelFrameAuto.bind_requireKeyEq_ok, ["h_own"], none)
  | ``LeanSVM.requireKeyEq => some (``PeelFrameAuto.bind_requireKeyEq_ok, ["h_own"], some ``AccountView.ownerPtr)
  | _ => none

private def checkedGuard (op : Expr) (slots : Array Expr) : MetaM (Option (Name × List String × Option Nat)) := do
  let some head := op.getAppFn.constName? | return none
  let some (rule, tags, project) := accountGuardRule head | return none
  let slot ← findSlot slots (op.getArg! 0) project
  let slot ← if slot.isNone && head == ``LeanSVM.requireKeyEq then
    findSlot slots (op.getArg! 1) project
    else pure slot
  let tags := if slot.isNone && head == ``LeanSVM.requireKeyEq then ["h_guard"] else tags
  return some (rule, tags, slot)

private theorem readDataU32_eq (a : AccountView) (off : UInt64) (s : SvmState) :
    AccountView.readDataU32 a off s = .ok (s.readU32 (a.dataPtr + off)) s := by
  unfold AccountView.readDataU32 AccountView.dataPtr
  rw [u64_add_assoc]
  rfl

private def accountReadRule (head : Name) : Option (Name × String × Option Name) :=
  match head with
  | ``AccountView.isSigner => some (``TxForward.fwd_isSigner, "h_sig", none)
  | ``AccountView.isWritable => some (``TxForward.fwd_isWritable, "h_wr", none)
  | ``AccountView.dataLen => some (``TxForward.fwd_dataLen, "h_len", none)
  | ``AccountView.readDataU32 => some (``readDataU32_eq, "h_magic", none)
  | ``loadU32 => some (``TxForward.fwd_loadU32, "h_magic", some ``AccountView.dataPtr)
  | ``pubkeyEq => some (``TxForward.fwd_pubkeyEq, "h_own", some ``AccountView.ownerPtr)
  | _ => none

private def accountReadStep (head rule : Name) (args : Array Expr) (s : Expr) : MetaM Expr := do
  let proof ← mkAppM rule (args.push s)
  if head == ``AccountView.readDataU32 then pure proof else mkAppM ``TxForward.TxExecState.run #[proof]

private def readRule (op s : Expr) (slots : Array Expr) : MetaM (Option (Expr × String × Option Nat)) := do
  let some head := op.getAppFn.constName? | return none
  let some (rule, tag, project) := accountReadRule head | return none
  let args := op.getAppArgs
  let slot ← findSlot slots args[0]! project
  let slot ← if slot.isNone && head == ``pubkeyEq then findSlot slots args[1]! project else pure slot
  return some (← accountReadStep head rule args s, tag, slot)

private def strictInfo (action : Expr) : Option (Nat × Name × Name) :=
  match action.getAppFn.constName? with
  | some ``Input.parseStrict3 => some (3, ``SymExec.step_parseStrict3, ``ValidSerializedInput.parseStrict3_ok)
  | some ``Input.parseStrict4 => some (4, ``SymExec.step_parseStrict4, ``ValidSerializedInput.parseStrict4_ok)
  | some ``Input.parseStrict5 => some (5, ``SymExec.step_parseStrict5, ``ValidSerializedInput.parseStrict5_ok)
  | some ``Input.parseStrict6 => some (6, ``SymExec.step_parseStrict6, ``ValidSerializedInput.parseStrict6_ok)
  | some ``Input.parseStrict7 => some (7, ``SymExec.step_parseStrict7, ``ValidSerializedInput.parseStrict7_ok)
  | some ``Input.parseStrict8 => some (8, ``SymExec.step_parseStrict8, ``ValidSerializedInput.parseStrict8_ok)
  | _ => none

private def peelStrict (run : Ident) (valid : Expr) (n : Nat) (step sound : Name) : TacticM Unit := withMainContext do
  let parse := mkIdent ((← getLCtx).getUnusedName `parse)
  let count := mkIdent ((← getLCtx).getUnusedName `h_count)
  let valid ← Term.exprToSyntax valid
  let values ← (List.range (n + 2)).mapM fun i =>
    `(rcasesPat| $(mkIdent (slotName "parsed" i)):ident)
  let state ← `(rcasesPat| _)
  let equ ← `(rcasesPat| $(mkIdent `rfl):ident)
  let bounds ← `(rcasesPat| $count:ident)
  let canon ← (List.range n).mapM fun i => `(rcasesPat| $(mkIdent (slotName "h_canonical" i)):ident)
  let output := #[state, bounds] ++ Array.replicate (n + 2) equ ++ canon.toArray
  let values := values.toArray
  evalTactic (← `(tactic| obtain ⟨⟨$values,*⟩, $parse:ident, $run:ident⟩ := $(mkIdent step):ident $run))
  evalTactic (← `(tactic| obtain ⟨$output,*⟩ := $(mkIdent sound):ident $valid $parse))
  evalTactic (← `(tactic| simp only [txAccSpecs_length] at $count:ident))
  evalTactic (← `(tactic| clear $parse))

private partial def peelAccountTail (runId : Ident) (chain input specs count : Expr)
    (slots : Array Expr) (read : Option (Expr × String × Option Nat) := none) : TacticM Unit := withMainContext do
  let run := mkFVar (← getFVarId runId)
  let (action, s, _) ← runParts run
  let some (op, _) := bindParts? action | do
    if action.isAppOf ``AccountView.nextCursor || action.isAppOf ``SolanaM.require ||
        (← checkedGuard action slots).isSome then
      replaceRun runId (← mkAppM ``SymExec.step_terminal #[run])
      return ← peelAccountTail runId chain input specs count slots read
    return
  let op ← normalize op
  if op.isAppOf ``AccountView.nextCursor then
    let some i ← findSlot slots op.appArg! | throwError "nextCursor is not based on a parsed slot"
    let hi ← indexBound specs i
    let step ← mkAppM ``AccountCursorChain.next #[chain, mkNatLit i, hi]
    replaceRun runId (← mkAppM ``bindKnown #[step, run])
    let slots ← if i + 1 == slots.size then pure (slots.push (← recordSlot input specs (i + 1))) else pure slots
    return ← peelAccountTail runId chain input specs count slots
  if let some (rule, tags, slot) ← checkedGuard op slots then
    let (tail, _) ← splitGuard rule run tags slot
    replaceRun runId tail
    return ← peelAccountTail runId chain input specs count slots
  if let some (step, tag, slot) ← readRule op s slots then
    let (_, _, out) ← runParts step
    replaceRun runId (← mkAppM ``bindKnown #[step, run])
    return ← peelAccountTail runId chain input specs count slots (some (out.getArg! 1, tag, slot))
  if op.isAppOf ``SolanaM.require then
    let guard := op.getArg! 0
    let tagOfRead := read.filter fun (value, _, _) => (guard.find? (· == value)).isSome
    let (_, tag, slot) := tagOfRead.getD (guard, "h_guard", none)
    let (tail, facts) ← splitGuard ``SymExec.step_require run [tag] slot
    let (fact, countTerm) ← withMainContext do
      pure (mkIdent (← facts[0]!.fvarId!.getUserName), mkIdent (← count.fvarId!.getUserName))
    evalTactic (← `(tactic| simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne, u64_add_0,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, $countTerm:ident]
      at $fact:ident <;> try rw [txAccSpecs_length] at $fact:ident))
    if (← getGoals).isEmpty then return
    replaceRun runId tail
    return ← peelAccountTail runId chain input specs count slots

private def peelAccounts (runId envId : Ident) : TacticM Unit := do
  let valid ← validity envId
  let (chain, input, specs) ← withMainContext do
    let ty ← inferType valid
    pure (← mkAppM ``AccountCursorChain.of_valid #[valid], ty.getArg! 1, ty.getArg! 2)
  let h ← withMainContext do pure (mkFVar (← getFVarId runId))
  let parser ← withMainContext do
    let (action, s, out) ← runParts h
    if let some (parser, _) := bindParts? action then return parser
    let some body ← unfoldDefinition? action | throwError "expected a bound instruction parser"
    let body ← normalize body
    let some (parser, _) := bindParts? body | throwError "expected a bound instruction parser"
    let g ← (← getMainGoal).replaceLocalDeclDefEq h.fvarId! (← mkEq (mkApp body s) out)
    replaceMainGoal [g]
    return parser
  let h ← withMainContext do pure (mkFVar (← getFVarId runId))
  let parseCount ← if parser.isAppOf ``Input.parseIxOnly then
    withMainContext do
      let parsed ← mkAppM ``AccountCursorChain.parse #[chain]
      replaceRun runId (← mkAppM ``bindKnown #[parsed, h])
      pure 1
    else if let some (n, step, sound) := strictInfo parser then
      peelStrict runId valid n step sound
      pure n
    else throwError "expected Input.parseIxOnly or Input.parseStrict3 through Input.parseStrict8"
  let count ← withMainContext do note `h_count_toNat (← mkAppM ``countNat #[valid])
  let slots ← (List.range parseCount).toArray.mapM (recordSlot input specs)
  peelAccountTail runId chain input specs count slots

/-- Peel the serialized parser and subsequent account reads/checks from a successful run. -/
elab "svm_peel_accounts " run:ident " with " env:ident : tactic => focus do
  withoutRecover (peelAccounts run env)

private theorem prefixCount {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {len k : UInt64}
    (valid : ValidSerializedInput s input specs len)
    (bound : k ≤ UInt64.ofNat specs.length) (n : Nat) (eq : k.toNat = n) : n ≤ specs.length :=
  eq ▸ countNat valid ▸ UInt64.le_iff_toNat_le.mp bound

private theorem prefixIndex {i k n : Nat} (lt : Nat.blt i k = true) (le : k ≤ n) : i < n :=
  Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true lt) le

private theorem bindPrefixCursor {β : Type} {s t : SvmState} {r : β} {input : Ptr}
    {specs : List SerializedAccSpec} {len : UInt64} {i : Nat} {f : Ptr → SolanaM β}
    (valid : ValidSerializedInput s input specs len) (bound : i < specs.length) (j : Nat) (next : i + 1 = j)
    (run : (AccountView.nextCursor (accPtr input specs i) >>= f) s = .ok r t) :
    f (accPtr input specs j) s = .ok r t :=
  next ▸ bindKnown (valid.nextCursor_at bound) run

private theorem prefixNeOfBne {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = true) : a ≠ b := bne_iff_ne.mp h

private theorem magicLoad_eq (p : Ptr) (s : SvmState) : loadU32 p 0 s = .ok (s.readU32 p) s := by
  simp only [loadU32, u64_add_0, rawLoadU32]

private theorem magicRead_eq (a : AccountView) (s : SvmState) :
    AccountView.readDataU32 a 0 s = .ok (s.readU32 a.dataPtr) s := by
  simpa only [u64_add_0] using readDataU32_eq a 0 s

-- Generate the fixed-arity eliminators once, using the parser's existing soundness theorems.
local syntax "strict_prefix_rule " ident ident ident ident num : command

local macro_rules
  | `(strict_prefix_rule $rule $parser $sound $valid $arity:num) => do
    let n := arity.getNat
    let parsed := (List.range (n + 2)).toArray.map fun i => mkIdent (slotName "parsed" i)
    let values ← parsed.mapM fun id => `(rcasesPat| $id:ident)
    let refl ← `(rcasesPat| $(mkIdent `rfl):ident)
    let eqs := parsed.map fun _ => refl
    let mut tuple ← `(term| (⟨afterAccsPtr input specs + 8, len⟩, afterAccsPtr input specs + 8 + len))
    let mut marks ← `(term| s.mem (accPtr input specs $(quote (n - 1))) = ABI.nonDupMarker)
    for i in (List.range n).reverse do
      tuple ← `(term| (accPtr input specs $(quote i), $tuple))
      if i + 1 < n then
        marks ← `(term| s.mem (accPtr input specs $(quote i)) = ABI.nonDupMarker ∧ $marks)
    `(private theorem $rule {β : Type} {s t : SvmState} {input : Ptr}
        {specs : List SerializedAccSpec} {len err : UInt64} {f} {r : β}
        (hv : ValidSerializedInput s input specs len)
        (run : ($parser input err >>= f) s = .ok r t) :
        ($arity ≤ specs.length ∧ $marks) ∧ f $tuple s = .ok r t := by
      obtain ⟨⟨$values,*⟩, u, hp, tail⟩ := (bind_ok_iff ..).mp run
      have checked := $sound input err s u $parsed* hp
      obtain ⟨$refl, count, $eqs,*, _⟩ := $valid hv hp
      exact ⟨⟨count, checked.2.2⟩, tail⟩)

strict_prefix_rule bindStrict3 Input.parseStrict3 Input.parseStrict3_sound ValidSerializedInput.parseStrict3_ok 3
strict_prefix_rule bindStrict4 Input.parseStrict4 Input.parseStrict4_sound ValidSerializedInput.parseStrict4_ok 4
strict_prefix_rule bindStrict5 Input.parseStrict5 Input.parseStrict5_sound ValidSerializedInput.parseStrict5_ok 5
strict_prefix_rule bindStrict6 Input.parseStrict6 Input.parseStrict6_sound ValidSerializedInput.parseStrict6_ok 6
strict_prefix_rule bindStrict7 Input.parseStrict7 Input.parseStrict7_sound ValidSerializedInput.parseStrict7_ok 7
strict_prefix_rule bindStrict8 Input.parseStrict8 Input.parseStrict8_sound ValidSerializedInput.parseStrict8_ok 8

private structure PrefixInput where
  valid : Expr
  input : Expr
  specs : Expr
  count : Expr

-- Associating binds can turn a tuple matcher into projections of the parsed tuple.
private partial def prefixProject (e : Expr) : Expr := Id.run do
  let e := e.headBeta.consumeMData
  let (i, pair) ← match e with
    | .proj ``Prod i pair => pure (i, pair)
    | _ =>
      if e.isAppOfArity ``Prod.fst 3 then pure (0, e.appArg!)
      else if e.isAppOfArity ``Prod.snd 3 then pure (1, e.appArg!)
      else return e
  let pair := prefixProject pair
  if pair.isAppOfArity ``Prod.mk 4 then return prefixProject (pair.getArg! (2 + i))
  return e

private def PrefixInput.slot (p : PrefixInput) (addr : Expr) : Option Nat := do
  let addr := prefixProject addr
  guard (addr.isAppOfArity ``accPtr 3 && addr.getArg! 0 == p.input && addr.getArg! 1 == p.specs)
  let i := addr.appArg!
  let .lit (.natVal i) := if i.isAppOfArity ``OfNat.ofNat 3 then i.getArg! 1 else i | none
  some i

private def PrefixInput.tag (p : PrefixInput) (name : String) (addr : Expr) : Name :=
  (p.slot addr).elim (Name.mkSimple name) (slotName name)

private def PrefixInput.projectedSlot (p : PrefixInput) (project : Name) (args : Array Expr) : Option Nat :=
  args.findSome? fun addr =>
    let addr := prefixProject addr
    if addr.isAppOfArity project 1 then p.slot addr.appArg! else none

private def andPart (proof : Expr) (right := false) : MetaM Expr := do
  let ty ← inferType proof
  unless ty.isAppOfArity ``And 2 do throwError "expected a conjunction in prefix proof"
  return mkAppN (mkConst (if right then ``And.right else ``And.left)) (ty.getAppArgs.push proof)

private def prefixFact (name : Name) (proof : Expr) : MetaM Hypothesis :=
  return { userName := name, type := ← inferType proof, value := proof }

private def prefixCheck (p : PrefixInput) (op : Expr) : Option (Name × List Name) := do
  let (rule, tags, project) ← op.getAppFn.constName?.bind accountGuardRule
  if let some project := project then
    let slot := p.projectedSlot project (op.getAppArgs.extract 0 2)
    return (rule, [slot.elim `h_guard (slotName "h_own")])
  return (rule, tags.map (p.tag · (op.getArg! 0)))

private def prefixRead (p : PrefixInput) (op s : Expr) : MetaM (Option (Expr × Name)) := do
  let some head := op.getAppFn.constName? | return none
  let some (rule, tag, project) := accountReadRule head | return none
  let args := op.getAppArgs
  let some slot := project.elim (p.slot args[0]!) (p.projectedSlot · args) | return none
  if head == ``loadU32 || head == ``AccountView.readDataU32 then
    if (← getUInt64Value? args[1]!) == some 0 then
      let rule := if head == ``loadU32 then ``magicLoad_eq else ``magicRead_eq
      return some (mkApp2 (mkConst rule) args[0]! s, slotName tag slot)
  return some (← accountReadStep head rule args s, slotName tag slot)

private def prefixCondition (cond proof : Expr) : MetaM Expr := do
  if cond.isAppOfArity ``decide 2 then return mkAppN (mkConst ``of_decide_eq_true) (cond.getAppArgs.push proof)
  if cond.isAppOf ``BEq.beq then return ← try mkAppM ``eq_of_beq #[proof] catch _ => pure proof
  if cond.isAppOf ``bne then return ← try mkAppM ``prefixNeOfBne #[proof] catch _ => pure proof
  return proof

private partial def peelPrefixTail (p : PrefixInput) (run : Expr) (facts : Array Hypothesis)
    (bound : Option (Nat × Expr)) (reads : ExprMap Name := {}) : MetaM (Expr × Array Hypothesis) :=
    withIncRecDepth do
  let (action, s, _) ← runParts run
  let some (op, _) := bindParts? action | do
    if action.isAppOf ``SolanaM.require || (prefixCheck p action).isSome then
      return ← peelPrefixTail p (← mkAppM ``SymExec.step_terminal #[run]) facts bound reads
    return (run, facts)
  let op ← normalize op
  if op.isAppOf ``AccountView.nextCursor then
    let some i := p.slot op.appArg! | throwError "nextCursor requires a canonical parsed slot"
    let some (k, count) := bound | throwError "svm_peel_prefix needs a literal account count guard before nextCursor"
    unless i < k do throwError "the account count guard does not cover cursor {i}"
    let len := mkApp2 (mkConst ``List.length [Level.zero]) (mkConst ``SerializedAccSpec) p.specs
    let index := mkAppN (mkConst ``prefixIndex)
      #[mkNatLit i, mkNatLit k, len, ← mkEqRefl (mkConst ``Bool.true), count]
    let next := mkNatLit (i + 1)
    let tail ← mkAppM ``bindPrefixCursor #[p.valid, index, next, ← mkEqRefl next, run]
    return ← peelPrefixTail p tail facts bound reads
  if let some (rule, tags) := prefixCheck p op then
    let both ← mkAppM rule #[run]
    let mut rest ← andPart both
    let mut facts := facts
    for tag in tags.dropLast do
      facts := facts.push (← prefixFact tag (← andPart rest))
      rest ← andPart rest true
    facts := facts.push (← prefixFact tags.getLast! rest)
    return ← peelPrefixTail p (← andPart both true) facts bound reads
  if let some (step, tag) ← prefixRead p op s then
    let (_, _, out) ← runParts step
    return ← peelPrefixTail p (← mkAppM ``bindKnown #[step, run]) facts bound (reads.insert (out.getArg! 1) tag)
  if op.isAppOf ``SolanaM.require then
    let cond := op.getArg! 0
    let both ← mkAppM ``SymExec.step_require #[run]
    let fact ← prefixCondition cond (← andPart both)
    let ty ← inferType fact
    let mut facts := facts
    let mut bound := bound
    if ty.isAppOfArity ``LE.le 4 || ty.isAppOfArity ``GE.ge 4 then
      let (lo, hi) := if ty.isAppOf ``LE.le then (ty.getArg! 2, ty.getArg! 3) else (ty.getArg! 3, ty.getArg! 2)
      if hi == p.count then
        if let some k ← getUInt64Value? lo then
          let n := mkNatLit k.toNat
          let count ← mkAppM ``prefixCount #[p.valid, fact, n, ← mkEqRefl n]
          facts := facts.push (← prefixFact `h_count count)
          if bound.all (·.1 < k.toNat) then bound := some (k.toNat, count)
          return ← peelPrefixTail p (← andPart both true) facts bound reads
    let name := (cond.find? (reads.contains ·)).bind (reads.get? ·) |>.getD `h_guard
    return ← peelPrefixTail p (← andPart both true) (facts.push (← prefixFact name fact)) bound reads
  return (run, facts)

private def peelPrefix (runId envId : Ident) : TacticM Unit := withMainContext do
  let source := mkFVar (← getFVarId envId)
  let ty ← whnfR (← inferType source)
  let valid ← if ty.isAppOf ``TxSlotBundle then mkAppM ``TxSlotBundle.validInput #[source] else validity envId
  let ty ← inferType valid
  let specs := ty.getArg! 2
  let len ← mkAppM ``List.length #[specs]
  let p : PrefixInput := ⟨valid, ty.getArg! 1, specs, mkApp (mkConst ``UInt64.ofNat) len⟩
  let old ← getFVarId runId
  let run := mkFVar old
  let (action, _, _) ← runParts run
  let action ← if (bindParts? action).isSome then pure action else normalize (← unfoldDefinition action)
  let some (parser, _) := bindParts? action | throwError "expected a bound instruction parser"
  let (tail, facts, bound) ← if parser.isAppOf ``Input.parseIxOnly then
    let chain ← mkAppM ``AccountCursorChain.of_valid #[valid]
    let step ← mkAppM ``AccountCursorChain.parse #[chain]
    pure (← mkAppM ``bindKnown #[step, run], #[], none)
  else
    let (n, rule) ← match parser.getAppFn.constName? with
      | some ``Input.parseStrict3 => pure (3, ``bindStrict3)
      | some ``Input.parseStrict4 => pure (4, ``bindStrict4)
      | some ``Input.parseStrict5 => pure (5, ``bindStrict5)
      | some ``Input.parseStrict6 => pure (6, ``bindStrict6)
      | some ``Input.parseStrict7 => pure (7, ``bindStrict7)
      | some ``Input.parseStrict8 => pure (8, ``bindStrict8)
      | _ => throwError "expected Input.parseIxOnly or Input.parseStrict3 through Input.parseStrict8"
    let both ← mkAppM rule #[valid, run]
    let parsed ← andPart both
    let count ← andPart parsed
    let mut facts := #[← prefixFact `h_count count]
    let mut markers ← andPart parsed true
    for i in [:n - 1] do
      facts := facts.push (← prefixFact (slotName "h_nd" i) (← andPart markers))
      markers ← andPart markers true
    facts := facts.push (← prefixFact (slotName "h_nd" (n - 1)) markers)
    pure (← andPart both true, facts, some (n, count))
  let (tail, facts) ← peelPrefixTail p tail facts bound
  let (action, s, out) ← runParts tail
  let mut used := (← getLCtx).foldl (fun (names : NameSet) decl => names.insert decl.userName) {}
  let mut suffixes : Std.HashMap Name Nat := {}
  let mut named := #[]
  for fact in facts do
    let mut suffix := suffixes.getD fact.userName 0
    let mut name := fact.userName
    if suffix != 0 then name := name.appendIndexAfter suffix
    while used.contains name do
      suffix := suffix + 1
      name := fact.userName.appendIndexAfter suffix
    used := used.insert name
    suffixes := suffixes.insert fact.userName (suffix + 1)
    named := named.push { fact with userName := name }
  let residual := { userName := runId.getId, type := ← mkEq (mkApp action s) out, value := tail }
  let (_, g) ← (← getMainGoal).assertHypotheses (named.push residual)
  replaceMainGoal [← g.tryClear old]

/-- Peel a straight-line account prefix from a successful run. Accepts a `ValidSerializedInput`,
`TxSlotBundle`, `TxEnv`, or `AgaveTxEnv`. Canonical cursors come from the full serialized input,
and non-duplicate facts come from the handler's checks. The run hypothesis becomes the residual execution. -/
elab "svm_peel_prefix " run:ident " with " env:ident : tactic => focus do
  withoutRecover (peelPrefix run env)

/-- The five words written by the C ABI instruction builder. -/
structure CpiInstructionHeader (s : SvmState) (ip pk mp nm dp dl : Ptr) : Prop where
  program : s.readU64 ip = pk
  metas : s.readU64 (ip + 8) = mp
  count : s.readU64 (ip + 16) = nm
  data : s.readU64 (ip + 24) = dp
  length : s.readU64 (ip + 32) = dl

@[svm_symexec_rule]
theorem step_writeInstruction {α : Type} {s t : SvmState} {r : α} {ip pk mp nm dp dl : Ptr}
    {f : Unit → SolanaM α} (bound : ip.toNat + 40 ≤ 2 ^ 64)
    (run : (CPI.writeInstruction ip pk mp nm dp dl >>= f) s = .ok r t) :
    ∃ u, CPI.writeInstruction ip pk mp nm dp dl s = .ok () u ∧
      CpiInstructionHeader u ip pk mp nm dp dl ∧ SymExec.SymFrame (inSpanNat ip 40) s u ∧
      f () u = .ok r t := by
  obtain ⟨⟨⟩, u, writing, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sp, _, _, _, program, metas, count, data, len, frame⟩ :=
    writeInstruction_ok_spec ip pk mp nm dp dl s u bound writing
  have slot : u.slot = s.slot := by
    unfold CPI.writeInstruction at writing
    cases writing
    rfl
  refine ⟨u, writing, ⟨program, metas, count, data, len⟩, ⟨?_, ?_, slot⟩, tail⟩
  · exact fun x hx => frame x fun h => hx (Or.inr h)
  · exact Nat.le_of_eq (congrArg UInt64.toNat sp)

/-- One key and its exact decoded C ABI privilege flags. The meta and info tables are separate. -/
structure CpiAccount where
  key : Pubkey
  writable : Bool
  signer : Bool

/-- The syscall transition, its runtime writeback filter, and its success/failure conditions. -/
structure CpiCallSpec (call : CpiCallArgs) (s t : SvmState) (rc : UInt64) : Prop where
  run : CpiStep call rc s t
  frame : MemStackOr s t (SymExec.cpiWriteback s call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen)
  privileges : rc = 0 → cpiPrivilegesValid s.mem (call.inv s) = true
  trace : rc = 0 → t.cpiTrace = s.cpiTrace ++ [call.inv s]
  failed : rc ≠ 0 → t = s

namespace CpiCallSpec

variable {call : CpiCallArgs} {s t : SvmState} {rc : UInt64}

/-- The target key is read from the pre-invocation memory, before callee writeback. -/
def programKey (call : CpiCallArgs) (s : SvmState) : Pubkey :=
  readPubkey s (call.inv s).progKeyPtr

def instructionData (call : CpiCallArgs) (s : SvmState) : List UInt8 :=
  let inv := call.inv s
  memReadBytes s.mem inv.dataPtr inv.dataLen.toNat

def metas (call : CpiCallArgs) (s : SvmState) : List CpiAccount :=
  let inv := call.inv s
  (decodeCpiMetas s.mem inv.metasPtr inv.metasLen.toNat).map fun m =>
    ⟨readPubkey s m.pubkeyPtr, m.isWritable, m.isSigner⟩

def infos (call : CpiCallArgs) (s : SvmState) : List CpiAccount :=
  (call.inv s).infos.map fun i => ⟨readPubkey s i.keyPtr, i.isWritable, i.isSigner⟩

private def seedSlices (s : SvmState) (base : Ptr) (count : Nat) : List (List UInt8) :=
  List.ofFn fun i : Fin count =>
    let slice := base + UInt64.ofNat (16 * i.val)
    memReadBytes s.mem (s.readU64 slice) (s.readU64 (slice + 8)).toNat

/-- Raw ABI seed slices in group and slice order, before the runtime's pointer and length checks. -/
def signerSeeds (call : CpiCallArgs) (s : SvmState) : List (List (List UInt8)) :=
  List.ofFn fun group : Fin call.seedsLen.toNat =>
    let entry := call.seedsPtr + UInt64.ofNat (16 * group.val)
    seedSlices s (s.readU64 entry) (s.readU64 (entry + 8)).toNat

private def decodeSeedGroup (s : SvmState) (entry : Ptr) : Option (List UInt8) :=
  let base := memReadU64 s.mem entry
  let count := memReadU64 s.mem (entry + 8)
  if count > MAX_PDA_SEEDS || (count != 0 && base == 0) || s.callerProgramId.length != 32 then none
  else decodeSignerSeedGroup s.mem base count.toNat

/-- The flattened byte strings considered by the PDA signer check. Rejected groups are skipped. -/
def decodedSignerSeeds (call : CpiCallArgs) (s : SvmState) : List (List UInt8) :=
  if call.seedsLen == 0 || call.seedsLen > MAX_CPI_SIGNERS || call.seedsPtr == 0 then []
  else (List.ofFn fun group : Fin call.seedsLen.toNat =>
    decodeSeedGroup s (call.seedsPtr + UInt64.ofNat (16 * group.val))).filterMap id

private theorem seedEntry_succ (base : Ptr) (i : Nat) :
    base + UInt64.ofNat (16 * (i + 1)) = (base + 16) + UInt64.ofNat (16 * i) := by
  rw [Nat.mul_succ, UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat (16 * i)), ← UInt64.add_assoc]
  rfl

private theorem ofNat_zero : UInt64.ofNat 0 = 0 := rfl

private theorem decodeSignerSeedGroup_eq_flatten (s : SvmState) (base : Ptr) (count : Nat)
    (valid : ∀ i : Nat, i < count →
      let slice := base + UInt64.ofNat (16 * i)
      s.readU64 (slice + 8) ≤ MAX_PDA_SEED_LEN ∧ (s.readU64 (slice + 8) ≠ 0 → s.readU64 slice ≠ 0)) :
    decodeSignerSeedGroup s.mem base count = some (seedSlices s base count).flatten := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
    have first := valid 0 (Nat.zero_lt_succ _)
    simp only [Nat.mul_zero, ofNat_zero, UInt64.add_zero] at first
    have checked :
        (s.readU64 (base + 8) > MAX_PDA_SEED_LEN ||
          (s.readU64 (base + 8) != 0 && s.readU64 base == 0)) = false := by
      by_cases h : s.readU64 (base + 8) = 0
      · simp [h]
      · simp [UInt64.not_lt.mpr first.1, bne_iff_ne.mpr h, beq_false_of_ne (first.2 h)]
    have rest := ih (base + 16) fun i hi => by
      simpa only [seedEntry_succ] using valid (i + 1) (Nat.succ_lt_succ hi)
    simp only [seedSlices, List.ofFn_succ, Fin.val_zero, Nat.mul_zero, ofNat_zero,
      UInt64.add_zero, Fin.val_succ, seedEntry_succ, List.flatten_cons]
    rw [decodeSignerSeedGroup, memReadU64_eq_readU64, memReadU64_eq_readU64, checked]
    simp only [Bool.false_eq_true, ↓reduceIte, rest]
    rfl

/-- With valid ABI pointers and bounds, each decoded group is exactly the concatenation of its raw slices.
Null pointers for empty seed arrays or empty slices follow the runtime's zero-length convention. -/
theorem cpi_decoded_seeds_eq_of_valid
    (groups : call.seedsLen ≤ MAX_CPI_SIGNERS) (ptr : call.seedsPtr ≠ 0)
    (caller : s.callerProgramId.length = 32)
    (valid : ∀ group : Fin call.seedsLen.toNat,
      let entry := call.seedsPtr + UInt64.ofNat (16 * group.val)
      let base := s.readU64 entry
      let count := s.readU64 (entry + 8)
      count ≤ MAX_PDA_SEEDS ∧ (count ≠ 0 → base ≠ 0) ∧
        ∀ i : Nat, i < count.toNat →
          let slice := base + UInt64.ofNat (16 * i)
          s.readU64 (slice + 8) ≤ MAX_PDA_SEED_LEN ∧ (s.readU64 (slice + 8) ≠ 0 → s.readU64 slice ≠ 0)) :
    decodedSignerSeeds call s = (signerSeeds call s).map List.flatten := by
  by_cases empty : call.seedsLen = 0
  · simp [decodedSignerSeeds, signerSeeds, empty]
  simp only [decodedSignerSeeds, beq_false_of_ne empty, UInt64.not_lt.mpr groups, decide_false,
    beq_false_of_ne ptr, Bool.or_self, Bool.false_eq_true, ↓reduceIte, signerSeeds]
  let raw (group : Fin call.seedsLen.toNat) :=
    let entry := call.seedsPtr + UInt64.ofNat (16 * group.val)
    (seedSlices s (s.readU64 entry) (s.readU64 (entry + 8)).toNat).flatten
  have each (group : Fin call.seedsLen.toNat) :
      decodeSeedGroup s (call.seedsPtr + UInt64.ofNat (16 * group.val)) = some (raw group) := by
    have bounds := valid group
    simp only [decodeSeedGroup, memReadU64_eq_readU64, caller, bne_self_eq_false, Bool.or_false]
    split
    · rename_i rejected
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at rejected
      exact (rejected.elim (fun h => UInt64.not_lt.mpr bounds.1 (of_decide_eq_true h))
        (fun h => bounds.2.1 h.1 h.2)).elim
    · exact decodeSignerSeedGroup_eq_flatten s _ _ bounds.2.2
  simp only [each, List.map_ofFn]
  change (List.ofFn (some ∘ raw)).filterMap id = List.ofFn raw
  rw [← List.map_ofFn, List.filterMap_map]
  simp [Function.comp_def]

private theorem signedBySeedsLoop_eq_any (s : SvmState) (key base : Ptr) (count : Nat) :
    cpiSignedBySeedsLoop s.mem s.callerProgramId key base count =
      ((List.ofFn fun i : Fin count => decodeSeedGroup s (base + UInt64.ofNat (16 * i.val))).filterMap
        id).any (fun bytes =>
          let digest := LeanSVM.Sha256.hash (bytes ++ s.callerProgramId ++ pdaMarkerBytes)
          digest == memReadBytes s.mem key 32 && LeanSVM.Ed25519.isOffCurveBytes digest) := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
    rw [List.ofFn_succ, cpiSignedBySeedsLoop, ih]
    simp only [Fin.val_zero, Nat.mul_zero, ofNat_zero, UInt64.add_zero, Fin.val_succ,
      seedEntry_succ, List.filterMap_cons, decodeSeedGroup]
    split
    · rfl
    · cases decodeSignerSeedGroup s.mem (memReadU64 s.mem base) (memReadU64 s.mem (base + 8)).toNat <;> rfl

/-- The syscall's PDA authorization checks these decoded bytes against the key and the off-curve test. -/
theorem signedBySeeds_eq_any_decoded (call : CpiCallArgs) (s : SvmState) (key : Ptr) :
    cpiSignedBySeeds s.mem (call.inv s).callerProgramId key (call.inv s).seedsPtr (call.inv s).seedsLen =
      (decodedSignerSeeds call s).any (fun bytes =>
        let digest := LeanSVM.Sha256.hash (bytes ++ s.callerProgramId ++ pdaMarkerBytes)
        digest == memReadBytes s.mem key 32 && LeanSVM.Ed25519.isOffCurveBytes digest) := by
  change cpiSignedBySeeds s.mem s.callerProgramId key call.seedsPtr call.seedsLen = _
  unfold cpiSignedBySeeds decodedSignerSeeds
  split
  · rfl
  · exact signedBySeedsLoop_eq_any s key call.seedsPtr call.seedsLen.toNat

theorem programKey_of_header {pk mp nm dp dl : Ptr}
    (header : CpiInstructionHeader s call.ixPtr pk mp nm dp dl) :
    programKey call s = readPubkey s pk := by
  change readPubkey s (memReadU64 s.mem call.ixPtr) = _
  rw [memReadU64_eq_readU64, header.program]

theorem instructionData_of_header {pk mp nm dp dl : Ptr}
    (header : CpiInstructionHeader s call.ixPtr pk mp nm dp dl) :
    instructionData call s = memReadBytes s.mem dp dl.toNat := by
  change memReadBytes s.mem (memReadU64 s.mem (call.ixPtr + 24))
    (memReadU64 s.mem (call.ixPtr + 32)).toNat = _
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, header.data, header.length]

theorem of_run (run : CpiStep call rc s t) : CpiCallSpec call s t rc :=
  ⟨run, AgaveAuto.CpiFrame.invoke run, fun eq => CpiStep.privileges_valid (eq ▸ run),
    run.cpiTrace_spec.1,
    (sysInvokeSignedC_preserves_non_writable call.ixPtr call.infosPtr call.infosLen
      call.seedsPtr call.seedsLen s t rc run).1⟩

theorem extract {ip ap al sp sl : Ptr}
    (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) : CpiCallSpec ⟨ip, ap, al, sp, sl⟩ s t rc :=
  of_run run

theorem step {α : Type} {r : α} {u : SvmState} {ip ap al sp sl : Ptr} {f : UInt64 → SolanaM α}
    (run : (sysInvokeSignedC ip ap al sp sl >>= f) s = .ok r u) :
    ∃ rc t, CpiCallSpec ⟨ip, ap, al, sp, sl⟩ s t rc ∧ f rc t = .ok r u := by
  obtain ⟨rc, t, invoke, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨rc, t, extract invoke, tail⟩

end CpiCallSpec

private def defaultCpiUnfolds : Array Name :=
  #[``CPI.writePdaSigner1, ``CPI.writePdaSigner2, ``CPI.writePdaSigner3,
    ``CPI.writePdaSigner4, ``CPI.writePdaSignerSeeds2, ``CPI.writePdaSignerSeeds3, ``CPI.writePdaSignerSeeds4]

/-- Prepare CPI buffers with the ordinary symbolic rules. Stop at the first syscall and retain its
return code, the exact input and output states, and the continuation. -/
private partial def peelCpi (run : Ident) (rules : Array Term) (required : Bool := true) :
    TacticM Unit := withMainContext do
  let h := mkFVar (← getFVarId run)
  let (action, _, _) ← runParts h
  let callee ← normalize ((bindParts? action).map Prod.fst |>.getD action)
  if !required && (callee.isAppOf ``Pure.pure || callee.isAppOf ``SolanaM.pure) &&
      (bindParts? action).isNone then return
  let prep := mkIdent `h_cpi_prep
  let stack := mkIdent `h_cpi_stack
  if callee.isAppOf ``sysInvokeSignedC then
    let spec := mkIdent ((← getLCtx).getUnusedName `h_cpi)
    let ret := mkIdent ((← getLCtx).getUnusedName `cpi_rc)
    let post := mkIdent ((← getLCtx).getUnusedName `cpi_post)
    if (bindParts? action).isSome then
      evalTactic (← `(tactic| obtain ⟨$ret:ident, $post:ident, $spec:ident, $run:ident⟩ := CpiCallSpec.step $run))
    else
      let _ ← note spec.getId (← mkAppM ``CpiCallSpec.extract #[h])
    withMainContext do
      let type ← instantiateMVars (← (← getFVarId spec).getType)
      unless type.isAppOfArity ``CpiCallSpec 4 do
        throwError "expected a CPI certificate, got{indentExpr type}"
      let callName := (← getLCtx).getUnusedName `cpi_call
      let stateName := (← getLCtx).getUnusedName `cpi_pre
      let g ← (← getMainGoal).define callName (mkConst ``CpiCallArgs) (type.getArg! 0)
      let (_, g) ← g.intro1P
      let g ← g.define stateName (mkConst ``SvmState) (type.getArg! 1)
      let (_, g) ← g.intro1P
      replaceMainGoal [g]
      let callName := mkIdent callName
      let stateName := mkIdent stateName
      for (id, defn) in [
        (`cpi_program, ``CpiCallSpec.programKey), (`cpi_data, ``CpiCallSpec.instructionData),
        (`cpi_metas, ``CpiCallSpec.metas), (`cpi_infos, ``CpiCallSpec.infos),
        (`cpi_seeds, ``CpiCallSpec.signerSeeds), (`cpi_decoded_seeds, ``CpiCallSpec.decodedSignerSeeds)] do
        let name := mkIdent (← withMainContext do pure ((← getLCtx).getUnusedName id))
        evalTactic (← `(tactic| let $name:ident := $(mkIdent defn):ident $callName $stateName))
    return
  SymExec.Engine.runSymexec { maxSteps := 1 } run rules (some prep) (some stack)
  withMainContext do
    let next ← getFVarId run
    unless next != h.fvarId! do
      throwError "svm_peel_cpi stopped before a syscall at{indentExpr callee}; pass a helper with 'using'"
  peelCpi run rules required

private def cpiRules (rules : Array Term) : Array Term :=
  rules ++ defaultCpiUnfolds.map (fun n => ⟨mkIdent n⟩)

/-- Expose the syscall arguments, pre-state, and transition. `cpi_seeds` preserves the raw ABI
slices, and `cpi_decoded_seeds` contains the checked, concatenated groups used for PDA authorization. -/
syntax "svm_peel_cpi " ident (" using " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| svm_peel_cpi $run:ident $[using [$rules,*]]?) => focus do
    withoutRecover (peelCpi run (cpiRules ((rules.map (·.getElems)).getD #[])))

/-- Peel the account prefix and CPI and lift the original entrypoint run to its Agave commit.
`using` takes symbolic execution rules or helper definitions for the CPI preparation.
`closing` can consume the extracted evidence to prove a stronger handler postcondition. -/
syntax "svm_wire_handler " ident " with " ident (" using " "[" term,* "]")?
  (" closing " tacticSeq)? : tactic

elab_rules : tactic
  | `(tactic| svm_wire_handler $run:ident with $env:ident $[using [$rules,*]]? $[closing $finish:tacticSeq]?) =>
    focus <| withoutRecover do
      let original ← withMainContext do
        let keep ← note `h_entry_run (mkFVar (← getFVarId run))
        withMainContext do pure (mkIdent (← keep.fvarId!.getUserName))
      evalTactic (← `(tactic| svm_tx_env $env))
      peelAccounts run env
      if (← getGoals).isEmpty then return
      peelCpi run (cpiRules ((rules.map (·.getElems)).getD #[])) false
      if (← getGoals).isEmpty then return
      if let some proof := finish then
        evalTactic proof
      else
        evalTactic (← `(tactic| first
          | exact ($env).target_step (by assumption) $original
          | svm_agave_close))

namespace SelfTest

private def prefixMetas : List TxAccMeta :=
  let key (i : UInt64) : Pubkey := ⟨i, 0, 0, 0⟩
  TxBuilderAuto.mkMetas
    [(key 1, false), (key 2, true), (key 3, true), (key 4, false),
     (key 5, true), (key 6, false), (key 7, false), (key 8, true),
     (key 1, false), (key 3, false), (key 4, false), (key 3, false)]

private def updateReserve (reserve : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  SolanaM.require (9 ≤ ix.len) Err.invalidInstructionData
  let amount ← loadU64 ix.ptr 1
  let _ ← addU64At (AccountView.dataPtr reserve) 8 amount

private def checkedPrefix (input : Ptr) : SolanaM Unit := do
  let (n, authority, ix, pid) ← Input.parseIxOnly input
  SolanaM.require (n >= 8) Err.notEnoughAccountKeys
  let market ← AccountView.nextCursor authority
  let position ← AccountView.nextCursor market
  let oracle ← AccountView.nextCursor position
  let fees ← AccountView.nextCursor oracle
  let config ← AccountView.nextCursor fees
  let matcher ← AccountView.nextCursor config
  let reserve ← AccountView.nextCursor matcher
  AccountView.requireNonDup authority
  AccountView.requireNonDup market
  AccountView.requireNonDup position
  AccountView.requireNonDup oracle
  AccountView.requireNonDup fees
  AccountView.requireNonDup config
  AccountView.requireNonDup matcher
  AccountView.requireNonDup reserve
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == 64) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr market)) == 0x4D41524B) Err.invalidAccountData
  checkWritable position
  checkOwnedMagic position pid 48 0x504F534E
  checkMagic oracle 0x4F52434C
  checkWritable fees
  checkOwnedMagic fees pid 24 0x46454553
  checkOwnedMagic config pid 32 0x434F4E46
  requireKeyEq (AccountView.ownerPtr matcher) pid Err.illegalOwner
  checkWritable reserve
  checkOwnedMagic reserve pid 32 0x52535645
  updateReserve reserve ix

local elab "check_prefix_budget " decl:command : command => do
  let start ← IO.getNumHeartbeats
  Command.withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) do
    Command.elabCommand decl
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 5000 * 1000 then
    throwError "12-account prefix theorem used {used / 1000} heartbeats (limit 5000)"
  logInfo m!"12-account prefix theorem with four duplicate suffix slots: {used / 1000} heartbeats"

check_prefix_budget
private theorem checkedPrefix_sound {c : Chain} {sg : List Pubkey} {len : UInt64} {s t : SvmState}
    (valid : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c prefixMetas sg) len)
    (run : checkedPrefix ACC_MEM_LO s = .ok () t) :
    let specs := txAccSpecs c prefixMetas sg
    let slot := accPtr ACC_MEM_LO specs
    let ixPtr := afterAccsPtr ACC_MEM_LO specs + 8
    updateReserve (slot 7) ⟨ixPtr, len⟩ s = .ok () t ∧ 8 ≤ specs.length ∧
    s.mem (slot 7) = ABI.nonDupMarker ∧ s.readU8 (slot 0 + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (slot 1 + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (AccountView.ownerPtr (slot 1)) = readPubkey s (ixPtr + len) ∧
    s.readU64 (slot 1 + ABI.accDataLenOffset) = 64 ∧
    s.readU32 (AccountView.dataPtr (slot 1)) = 0x4D41524B ∧
    s.readU32 (AccountView.dataPtr (slot 7)) = 0x52535645 := by
  svm_peel_prefix run with valid
  exact ⟨run, h_count, h_nd_7, h_sig_0, h_wr_1, h_own_1, h_len_1, h_magic_1, h_magic_7⟩

private theorem strictPrefix_sound {c : Chain} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (b : TxSlotBundle c prefixMetas sg ix pid 8) {t : SvmState} {last : Ptr}
    (run : (do
      let (_, _, _, _, _, _, _, reserve, _, _) ← Input.parseStrict8 ACC_MEM_LO
      checkWritable reserve
      pure reserve) b.sPre = .ok last t) :
    last = b.slotPtr 7 ∧ b.sPre.mem (b.slotPtr 7) = ABI.nonDupMarker ∧
      b.sPre.readU8 (b.slotPtr 7 + ABI.accIsWritableOffset) ≠ 0 := by
  svm_peel_prefix run with b
  exact ⟨((pure_ok_iff ..).mp run).1, h_nd_7, h_wr_7⟩

private def forwardInstruction (input : Ptr) : SolanaM Unit := do
  let (count, config, ix, pid) ← Input.parseIxOnly input
  SolanaM.require (6 ≤ count) Err.notEnoughAccountKeys
  let authority ← AccountView.nextCursor config
  let resource ← AccountView.nextCursor authority
  let oracle ← AccountView.nextCursor resource
  let seed ← AccountView.nextCursor oracle
  let target ← AccountView.nextCursor seed
  AccountView.requireNonDup config
  AccountView.requireNonDup authority
  AccountView.requireNonDup resource
  AccountView.requireNonDup oracle
  AccountView.requireNonDup seed
  AccountView.requireNonDup target
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable resource) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr resource) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen resource) == 24) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr config)) == 0x21474643) Err.invalidAccountData
  requireKeyEq (AccountView.keyPtr target) (AccountView.dataPtr oracle) Err.incorrectProgramId
  let buf ← stackAlloc 144
  CPI.writeMeta (buf + 40) resource 1 1
  CPI.writeAccountInfo (buf + 56) resource
  let signers ← CPI.writePdaSigner1 (buf + 112) (AccountView.keyPtr seed) 32
  CPI.writeInstruction buf (AccountView.keyPtr target) (buf + 40) 1 ix.ptr ix.len
  let rc ← sysInvokeSignedC buf (buf + 56) 1 signers 1
  SolanaM.require (rc == 0) rc

local elab "check_dispatch_budget " proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 15000 * 1000 then
    throwError "six-account dispatch used {used / 1000} heartbeats (limit 15000)"
  logInfo m!"six-account dispatch, signed CPI and commit readback: {used / 1000} heartbeats"

private theorem forwardInstruction_commit {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s t : SvmState} {curve : IsOffCurvePda}
    {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    (env : AgaveTxEnv c m sg ix pid s 145) (resource : Fin m.length) (index : resource.val = 2)
    (signed : ∀ key ∈ sg, allowed key ∧ ¬ curve key)
    (run : forwardInstruction ACC_MEM_LO s = .ok () t) :
    ProgramAgaveStep pid forwardInstruction curve pda allowed inbound guard c (commitTx c m sg t) sg ∧
    (commitTx c m sg t).accts (env.key resource) =
      some (readChainAcctFromSlot t (env.key resource) (env.slotPtr resource.val) (env.acct resource).executable) ∧
    ∃ call pre post, CpiCallSpec call pre post 0 ∧ call.infosLen = 1 ∧ call.seedsLen = 1 ∧
      CpiCallSpec.programKey call pre = readPubkey pre (env.keyPtr 5) ∧
      CpiCallSpec.instructionData call pre =
        memReadBytes pre.mem env.toTxEnv.ixSlice.ptr ix.size := by
  check_dispatch_budget
    svm_wire_handler run with env closing
      have rc : cpi_rc = 0 := (SymExec.step_require (SymExec.step_terminal run)).1 |> beq_iff_eq.mp
      have invoked := rc ▸ h_cpi
      have writable : env.isWritable resource.val = true := by
        rw [index]
        exact bne_iff_ne.mpr h_wr_2
      refine ⟨env.target_step signed h_entry_run, env.commit_writable resource t (env.writable_of_check writable),
        ⟨_, _, _, invoked, rfl, rfl, ?_, ?_⟩⟩
      · exact CpiCallSpec.programKey_of_header (by assumption)
      · rw [CpiCallSpec.instructionData_of_header (by assumption)]
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          have fits := env.hBounds.2.2
          omega)]

private theorem strict8_tail {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s t : SvmState} (env : TxEnv c m sg ix pid s 0) {last : AccountView}
    (run : (do
      let (_, _, _, _, _, _, _, a, _, _) ← Input.parseStrict8 ACC_MEM_LO
      pure a) s = .ok last t) :
    last = env.slotPtr 7 := by
  svm_peel_accounts run with env
  exact ((pure_ok_iff ..).mp run).1

private theorem forward_registered {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (env : TxEnv c m sg ix pid (serializeTxWithCpi c m sg ix pid cpi) 0 cpi) :
    Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c m sg ix pid cpi) =
      .ok (UInt64.ofNat m.length, env.slotPtr 0, env.ixSlice, env.progIdPtr)
        (serializeTxWithCpi c m sg ix pid cpi) := by
  svm_tx_env env
  svm_fwd_run

end SelfTest

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.DispatchAuto.")

end LeanSVM.Verify.DispatchAuto

import Lean
import LeanSVM.Runtime

namespace LeanSVM.Verify.TxForward.RuleRegistry

open Lean Meta

/-- Find the leading execution judgment without reducing the action itself. -/
partial def conclusion (ty : Expr) : MetaM Expr := do
  let ty := ty.headBeta.consumeMData
  if ty.isLet then return ← conclusion (← whnfCore ty)
  if ty.isAppOfArity ``Exists 2 then
    return ← lambdaTelescope ty.appArg! fun _ body => conclusion body
  if ty.isAppOfArity ``And 2 then return ← conclusion (ty.getArg! 0)
  return ty

partial def operation (ty : Expr) : MetaM (Expr × Expr) := do
  let ty := ty.headBeta.consumeMData
  if ty.isLet then return ← operation (← whnfCore ty)
  if ty.isAppOfArity ``Exists 2 then
    return ← lambdaTelescope ty.appArg! fun xs body => do
      let (op, state) ← operation body
      for x in xs do
        if op.containsFVar x.fvarId! || state.containsFVar x.fvarId! then
          throwError "forward rule inputs must be independent of its output witnesses"
      return (op, state)
  if ty.isAppOfArity ``And 2 then return ← operation (ty.getArg! 0)
  if ty.isAppOf `LeanSVM.Verify.TxForward.TxExecState || ty.isAppOf `LeanSVM.Verify.TxForward.TxExecution then
    return (ty.getArg! 2, ty.getArg! 3)
  if let some (_, lhs, rhs) := ty.eq? then
    if lhs.isApp && rhs.isAppOfArity ``LeanSVM.SvmStep.ok 3 then return (lhs.appFn!, lhs.appArg!)
  throwError "expected a forward certificate or `op … s = .ok r t`"

private initialize extension : SimpleScopedEnvExtension (Name × Name) (Std.HashMap Name (List Name)) ← do
  let ext ← registerSimpleScopedEnvExtension {
    initial := ({} : Std.HashMap Name (List Name))
    addEntry := fun rules (head, decl) => rules.insert head (decl :: rules.getD head [])
  }
  registerBuiltinAttribute {
    name := `svm_fwd_rule
    descr := "register a constructive execution theorem for an SDK action"
    add := fun decl _ kind => MetaM.run' do
      let .thmInfo info ← getConstInfo decl | throwError "`{decl}` must be a theorem"
      let head ← forallTelescope info.type fun _ ty => do
        let (op, _) ← operation ty
        let some head := op.getAppFn.constName? | throwError "`{decl}` has no constant action head"
        return head
      ext.add (head, decl) kind
  }
  return ext

def rulesFor (action : Expr) : CoreM (List Name) := do
  let rules := extension.getState (← getEnv)
  return (action.getAppFn.constName?.map (rules.getD · [])).getD []

end LeanSVM.Verify.TxForward.RuleRegistry

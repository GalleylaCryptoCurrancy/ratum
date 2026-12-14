import Lean
import LeanSVM.Runtime

namespace LeanSVM.Verify.SymExec.RuleRegistry

open Lean Meta

/-- A downstream step theorem, either over an action directly or over its bind with a continuation. -/
structure Rule where
  thm : Name
  bindForm : Bool
  deriving Inhabited

/-- Index a step theorem using its last explicit successful-run premise with a constant action head. -/
def ofTheorem (decl : Name) : MetaM (Name × Rule) := do
  let .thmInfo info ← getConstInfo decl | throwError "svm_symexec: `{decl}` must be a theorem"
  forallTelescopeReducing info.type fun xs _ => do
    for x in xs.reverse do
      unless (← x.fvarId!.getDecl).binderInfo == .default do continue
      let some (_, lhs, rhs) := (← inferType x).eq? | continue
      unless rhs.isAppOfArity ``LeanSVM.SvmStep.ok 3 do continue
      let .app fn _ := lhs.consumeMData | continue
      let bindForm := fn.isAppOfArity ``Bind.bind 6
      let op := if bindForm then fn.getArg! 4 else fn
      if let some head := op.getAppFn.constName? then
        return (head, { thm := decl, bindForm })
    throwError "svm_symexec: `{decl}` has no explicit premise `op .. s = .ok r s'`"

private initialize extension : SimpleScopedEnvExtension (Name × Rule) (Std.HashMap Name Rule) ← do
  let ext ← registerSimpleScopedEnvExtension {
    initial := ({} : Std.HashMap Name Rule)
    addEntry := fun rules (head, rule) => rules.insert head rule
  }
  registerBuiltinAttribute {
    name := `svm_symexec_rule
    descr := "register a direct or bind-form successful-run eliminator for svm_symexec"
    add := fun decl _ kind => MetaM.run' do ext.add (← ofTheorem decl) kind
  }
  return ext

/-- The active downstream rules, including imported, local and open scoped registrations. -/
def getRules (env : Environment) : Std.HashMap Name Rule := extension.getState env

end LeanSVM.Verify.SymExec.RuleRegistry

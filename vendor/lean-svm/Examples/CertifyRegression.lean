/-
  Examples.CertifyRegression
  `--certify` false-rejection regressions for the optimizer translation validator and its
  untrusted certificate producers. Every program below is optimized soundly by
  `optimizeFuncWithTrace`, but `validateOptProgram` used to REJECT the optimizer's own output:

  1. `factsRange` returned the FIRST matching `inRange` fact instead of intersecting all of them.
     `((d &&& 3) <<< 64) &&& 0xFFFFFFFF`: `forwardOpt` rewrites the shift to a copy of `d &&& 3`
     and drops the mask, but the validator only saw `inRange t top` (not `t ∈ [0, 3]` via the alias).
  2. `computeJumpThreadCert` seeded unreachable blocks with `[]`, so a dead block `forwardOpt` left
     for `cfgCleanup` wiped an earlier `constImm` at the live join it jumps into, rejecting a valid
     constant-threaded `jmp dispatch(v)` edge.
  3. `computeForwardFactCert` widened every still-growing loop range straight to `top`, so
     `v := x &&& 0xFFFFFFFF` (with loop-carried `x := v + 3`) lost `v ∈ u32` and the redundant
     second `&&& 0xFFFFFFFF` that `forwardOpt` removes after the loop failed validation.

  Each case is pinned twice: a Lean source entrypoint that must pass `compileEntrypointCertified`
  (`lean-svm build --certify`), plus kernel-checked `decide` theorems (case 1) or a hand-written
  SbfIR witness whose every `optimizeFuncWithTrace` step must pass `validateOptStep` (cases 2, 3).
-/
import LeanSVM

open LeanSVM

namespace Examples.CertifyRegression

/-! ## 1. `factsRange` intersects the register's and its alias root's `inRange` facts -/

/-- `((d &&& 3) <<< 64) &&& 0xFFFFFFFF` (`<<< 64` shifts by `64 % 64 = 0`). -/
def maskShiftAliasEntry (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, _) ← Input.parse1 input
  let d ← loadU64 ix.ptr 0
  AccountView.writeDataU64 outAcc 0 (((d &&& 3) <<< 64) &&& 0xFFFFFFFF)

open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs in
/-- Kernel-checked: the alias root's `[0, 3]` survives a later `inRange t top` fact on the alias. -/
theorem factsRange_meets_alias_root :
    (factsRange [.isAlias 1 2, .inRange 1 VRange.top, .inRange 2 ⟨0, 3⟩] 1).hi = 3 := by
  decide

open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs in
/-- Kernel-checked: `t := (d &&& 3) <<< 64` ↦ `t := d &&& 3`, `u := t &&& 0xFFFFFFFF` ↦ `u := d &&& 3`. -/
theorem maskShiftAlias_checkForwardStmts :
    (checkForwardStmts [] []
      [.load .b8 1 0 0, .constImm 2 3, .binOp .and64 3 1 2, .constImm 4 64, .binOp .lsh64 5 3 4,
       .constImm 6 0xFFFFFFFF, .binOp .and64 7 5 6]
      [.load .b8 1 0 0, .constImm 2 3, .binOp .and64 3 1 2, .constImm 4 64, .mov 5 3,
       .constImm 6 0xFFFFFFFF, .mov 7 3]).isSome = true := by
  decide

/-! ## 2. `computeJumpThreadCert` seeds unreachable blocks with single-definition constants -/

/-- `big := (x &&& 0xFF) > 300` folds to `const 0` before the `y > 400` join; the range-dead
    `then` arm still jumps into that join when `jumpThreadPass` threads `jmp flagJp(big)`. -/
def deadJoinThreadEntry (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, _) ← Input.parse1 input
  let x ← loadU64 ix.ptr 0
  let z ← loadU64 ix.ptr 8
  let y := x &&& 0xFF
  let big : Bool := y > 300
  AccountView.writeDataU64 outAcc 16 (if big then z else x)
  let w : UInt64 := if y > 400 then z * 3 else z + 1
  let flag : Bool := if w == 5 then big else z > 9
  AccountView.writeDataU64 outAcc 0 (if flag then 11 else 22)

open LeanSVM.Compiler in
/-- SbfIR witness: entry-block `v1 = const 0`; `forwardOpt` folds `v2 : u8 > 300` so `bb1` is
    dead (but still jumps into the live join `bb3`) when `jumpThreadPass` threads
    `bb4: jmp bb6(v1)` to `jmp bb7()` through the dispatch block `bb6(v10)`. -/
def deadJoinBefore : Func :=
  { name := "deadJoin"
    nextVReg := 13
    params := #[0]
    blocks := #[
      { id := 0, params := #[],
        stmts := #[.constImm 1 0, .load .b1 2 0 0, .load .b8 3 0 8, .constImm 4 300, .cmp .ugt 5 2 4],
        term := .br 5 1 #[] 2 #[] },
      { id := 1, params := #[], stmts := #[], term := .jmp 3 #[] },
      { id := 2, params := #[], stmts := #[], term := .jmp 3 #[] },
      { id := 3, params := #[], stmts := #[.constImm 6 5, .cmp .eq 7 3 6], term := .br 7 4 #[] 5 #[] },
      { id := 4, params := #[], stmts := #[], term := .jmp 6 #[1] },
      { id := 5, params := #[], stmts := #[.constImm 8 9, .cmp .ugt 9 3 8], term := .jmp 6 #[9] },
      { id := 6, params := #[10], stmts := #[], term := .brCmpImm .eq 10 0 7 #[] 8 #[] },
      { id := 7, params := #[], stmts := #[.constImm 11 11], term := .ret 11 },
      { id := 8, params := #[], stmts := #[.constImm 12 22], term := .ret 12 }
    ] }

open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs in
#guard (optimizeFuncWithTrace deadJoinBefore).2.any (·.kind == .jumpThread)

open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs in
#guard (optimizeFuncWithTrace deadJoinBefore).2.all validateOptStep

/-! ## 3. `computeForwardFactCert` widens loop ranges through `u8 → u16 → u32 → top` -/

/-- Loop `v := x &&& 0xFFFFFFFF; x := v + 3` (8 iterations), returning `v &&& 0xFFFFFFFF`. -/
def maskLoop (x i : UInt64) : UInt64 :=
  let v := x &&& 0xFFFFFFFF
  if i < 8 then maskLoop (v + 3) (i + 1) else v &&& 0xFFFFFFFF
termination_by 8 - i.toNat
decreasing_by
  have hlt : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp ‹_›
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have h1 : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `maskLoop 0 0` is lowered in place as a loop whose counter `x` starts at `const 0`. -/
def maskLoopEntry (input : Ptr) : SolanaM Unit := do
  let (outAcc, _, _) ← Input.parse1 input
  AccountView.writeDataU64 outAcc 0 (maskLoop 0 0)

open LeanSVM.Compiler in
/-- SbfIR witness: `x := 0; loop { v := x &&& 0xFFFFFFFF; if * then x := v + 3 }`, then
    `store (v &&& 0xFFFFFFFF)` (the mask `forwardOpt` drops needs `v ∈ u32` at `bb3`). -/
def maskLoopBefore : Func :=
  { name := "maskLoop"
    nextVReg := 12
    params := #[0]
    blocks := #[
      { id := 0, params := #[], stmts := #[.constImm 1 0], term := .jmp 1 #[1] },
      { id := 1, params := #[2],
        stmts := #[.constImm 3 0xFFFFFFFF, .binOp .and64 4 2 3, .load .b8 5 0 0, .constImm 6 7,
                   .cmp .ult 7 5 6],
        term := .br 7 2 #[] 3 #[] },
      { id := 2, params := #[], stmts := #[.constImm 8 3, .binOp .add64 9 4 8], term := .jmp 1 #[9] },
      { id := 3, params := #[], stmts := #[.binOp .and64 10 4 3, .store .b8 0 16 10, .constImm 11 0],
        term := .ret 11 }
    ] }

open LeanSVM.Compiler in
/-- Number of `and64` statements in `f` masking with a `constImm` register holding `0xFFFFFFFF`. -/
def countMask32 (f : Func) : Nat :=
  let stmts := f.blocks.toList.flatMap (·.stmts.toList)
  let maskRegs := stmts.filterMap fun s =>
    match s with
    | .constImm d v => if v == 0xFFFFFFFF then some d else none
    | _ => none
  (stmts.filter fun s =>
    match s with
    | .binOp .and64 _ l r => maskRegs.contains l || maskRegs.contains r
    | _ => false).length

open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs in
#guard countMask32 maskLoopBefore == 2 && countMask32 (optimizeFuncWithTrace maskLoopBefore).1 == 1

open LeanSVM.Compiler LeanSVM.Compiler.OptimizeProofs in
#guard (optimizeFuncWithTrace maskLoopBefore).2.all validateOptStep

/-! ## End-to-end `--certify` checks (`compileEntrypointCertified`) -/

section CertifyChecks
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, why) in [(``maskShiftAliasEntry, "factsRange alias-root intersection"),
      (``deadJoinThreadEntry, "computeJumpThreadCert dead-block seeding"),
      (``maskLoopEntry, "computeForwardFactCert u8/u16/u32 widening")] do
    match LeanSVM.Compiler.compileEntrypointCertified env n with
    | .error e => throwError s!"REGRESSION ({why}): {n} failed --certify: {e}"
    | .ok res =>
      unless res.lowerValid && res.optValid && res.refinementValid do
        throwError s!"REGRESSION ({why}): {n} did not satisfy lowerValid ∧ optValid ∧ refinementValid"
      -- Each program must still exercise the optimization whose validation used to be rejected.
      let rawMasks := countMask32 res.rawProg.entry
      let optMasks := countMask32 res.optProg.entry
      if n == ``maskShiftAliasEntry && !(rawMasks == 1 && optMasks == 0) then
        throwError s!"REGRESSION: {n} no longer drops its redundant 32-bit mask ({rawMasks} ↦ {optMasks})"
      if n == ``maskLoopEntry && !(rawMasks == 2 && optMasks == 1) then
        throwError s!"REGRESSION: {n} no longer drops its post-loop 32-bit mask ({rawMasks} ↦ {optMasks})"
      if n == ``deadJoinThreadEntry && !res.optCert.entryTrace.any (·.1.kind == .jumpThread) then
        throwError s!"REGRESSION: {n} no longer runs a jumpThread step"
end CertifyChecks

run_cmd Lean.Elab.Command.liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.CertifyRegression."

end Examples.CertifyRegression

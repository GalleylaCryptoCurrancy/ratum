/-
Examples.Issue46Regression

Build-time regression and soundness suite for lean-svm#46. The first witness
localizes a wide rematerialized constant to one branch. The second witness
localizes a genuine stack-backed second-operand reload to one block. Both
witnesses keep unrelated intervals in `r5`, proving that the old function-wide
exclusion is gone, while every interval that the translation validator regards
as live across an `r5` scratch point stays away from `r5`.
-/
import LeanSVM.Compiler.CodeGen
import LeanSVM.Compiler.ProgramRefinement
import LeanSVM.Compiler.Validate

open LeanSVM.Compiler
open LeanSVM.Compiler.ProgramRefinement
open LeanSVM.SBPF

namespace Examples.Issue46Regression

def wideMask : UInt64 := 0x00FF00FF00FF00FF

def rematFunc : Func :=
  { name := "i46_remat"
    labelPrefix := "i46remat"
    params := #[0, 1, 2, 3, 4]
    blocks :=
      #[
        { id := 0
          params := #[]
          stmts := #[]
          term := .br 0 1 #[] 2 #[] },
        { id := 1
          params := #[]
          stmts :=
            #[.constImm 10 wideMask,
              .binOp .and64 11 1 10]
          term := .ret 11 },
        { id := 2
          params := #[]
          stmts :=
            #[.binImm .add64 20 1 1,
              .binImm .add64 21 2 2,
              .binOp .add64 22 20 21,
              .binImm .add64 23 3 3,
              .binImm .add64 24 4 4,
              .binOp .add64 25 22 23,
              .binOp .add64 26 24 25]
          term := .ret 26 }
      ] }

def spillReloadFunc : Func :=
  { name := "i46_spill_reload"
    labelPrefix := "i46spill"
    params := #[0, 1, 2, 3, 4]
    blocks :=
      #[
        { id := 0
          params := #[]
          stmts :=
            #[.binImm .add64 10 0 100,
              .binImm .add64 11 1 101,
              .binImm .add64 12 2 102,
              .binImm .add64 13 3 103,
              .binImm .add64 14 4 104,
              .binImm .add64 15 0 105,
              .binImm .add64 16 1 106,
              .binImm .add64 17 2 107,
              .binImm .add64 18 3 108,
              .binImm .add64 19 4 109]
          term := .br 0 1 #[] 2
            #[10, 11, 12, 13, 14, 15, 16, 17, 18, 19] },
        { id := 1
          params := #[]
          stmts :=
            #[.constImm 50 wideMask,
              .binOp .and64 51 1 50]
          term := .ret 51 },
        { id := 2
          params := #[20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
          stmts :=
            #[.binImm .add64 30 20 1,
              .binImm .add64 31 21 2,
              .binImm .add64 34 22 3,
              .binImm .add64 35 23 4,
              .binImm .add64 36 24 5,
              .binImm .add64 37 25 6,
              .binImm .add64 38 26 7,
              .binImm .add64 39 27 8,
              .binImm .add64 70 28 9,
              .binOp .add64 32 20 29,
              .binImm .add64 33 21 3]
          term := .jmp 3 #[20, 21, 22, 23, 24, 25, 26, 27, 28] },
        { id := 3
          params := #[40, 41, 42, 43, 44, 45, 46, 47, 48]
          stmts := #[]
          term := .ret 48 }
      ] }

private def programOf (f : Func) : Program :=
  { entry := f, helpers := #[], rodata := ByteArray.empty }

private def locAt (alloc : AllocResult) (v : VReg) : Loc :=
  alloc.locs.getD v (Loc.reg Reg.r0)

private def usesR5 (alloc : AllocResult) (v : VReg) : Bool :=
  locAt alloc v == Loc.reg Reg.r5

private def anyUsesR5 (alloc : AllocResult) (vs : List VReg) : Bool :=
  vs.any (usesR5 alloc)

private def hasWideRematScratch (f : Func) (alloc : AllocResult) : Bool :=
  f.blocks.any fun blk =>
    blk.stmts.any fun stmt =>
      match stmt with
      | .binOp _ _ _ rhs =>
        match alloc.locs.get? rhs with
        | some (Loc.imm value) => value == wideMask
        | _ => false
      | _ => false

private def hasStackReload29 (f : Func) (alloc : AllocResult) : Bool :=
  f.blocks.any fun blk =>
    blk.stmts.any fun stmt =>
      match stmt with
      | .binOp _ _ _ rhs => rhs == 29 && isNonRegLoc alloc rhs
      | _ => false

private def reloadLiveValues : List VReg :=
  [20, 21, 22, 23, 24, 25, 26, 27, 28, 32]

private def reloadDeadValues : List VReg :=
  [30, 31, 34, 35, 36, 37, 38, 39, 70]

private def rematUnrelatedValues : List VReg :=
  [4, 20, 21, 22, 23, 24, 25, 26]

section Checks
open Lean Elab Command in
run_cmd do
  for f in [rematFunc, spillReloadFunc] do
    let cert := buildFuncCert f
    let alloc := cert.alloc
    let program := programOf f
    match validateProgramCFG program with
    | .error error => throwError s!"lean-svm#46: CFG validation failed for {f.name}: {error}"
    | .ok () => pure ()
    match validateFuncAlloc f alloc with
    | .error error => throwError s!"lean-svm#46: allocation validation failed for {f.name}: {error}"
    | .ok () => pure ()
    unless validateProgramRefinementAuto program do
      throwError s!"lean-svm#46: whole-program refinement failed for {f.name}"
    let insns := generateFuncCodeWithAlloc f alloc
    match validateSbpfProgram f.name insns 0 with
    | .error error => throwError s!"lean-svm#46: sBPF validation failed for {f.name}: {error}"
    | .ok () => pure ()
    unless alloc.usesScratch do
      throwError s!"lean-svm#46: {f.name} lost its intended scratch-register witness"

  let rematCert := buildFuncCert rematFunc
  let rematAlloc := rematCert.alloc
  unless rematAlloc.spillCount == 0 do
    throwError s!"lean-svm#46: wide rematerialization reintroduced spills"
  unless hasWideRematScratch rematFunc rematAlloc do
    throwError s!"lean-svm#46: wide immediate stopped using scratch-register reload"
  if usesR5 rematAlloc 1 || usesR5 rematAlloc 11 then
    throwError s!"lean-svm#46: rematerialization-live interval received r5"
  unless anyUsesR5 rematAlloc rematUnrelatedValues do
    throwError s!"lean-svm#46: unrelated intervals lost r5 after localized rematerialization"

  let spillCert := buildFuncCert spillReloadFunc
  let spillAlloc := spillCert.alloc
  unless hasStackReload29 spillReloadFunc spillAlloc do
    throwError s!"lean-svm#46: witness no longer contains a genuine stack-backed reload"
  if anyUsesR5 spillAlloc reloadLiveValues then
    throwError s!"lean-svm#46: interval live across stack reload received r5"
  unless anyUsesR5 spillAlloc reloadDeadValues do
    throwError s!"lean-svm#46: intervals disjoint from the reload lost r5 globally"
end Checks

end Examples.Issue46Regression

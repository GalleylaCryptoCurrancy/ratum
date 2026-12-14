/-
  Examples.ClusterCRegression
  Clean-room regressions for the stack-check false rejections in lean-svm#61, #65, and #53.
  Positive entries must `--certify`. Negative entries must still be rejected: a real stack escape,
  an out-of-bounds access, or a stale argument-pack slot must not be accepted.
-/
import LeanSVM
import LeanSVM.Verify
import Examples.CompilerRegression

open LeanSVM LeanSVM.Verify

namespace Examples.ClusterCRegression

/-! ## #61 A pure loop must not make an in-bounds `memset` look unbound -/

def entryMemset (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, _progId) ← Input.parse1 input
  let u0 ← loadU8 ix.ptr 24
  if u0.toUInt64 > 500 then
    CompilerRegression.unreachableHelper outAcc u0.toUInt64
  else
    let natSeed ← loadU64 ix.ptr 26
    let div64In ← loadU64 ix.ptr 34
    let div32In : UInt32 := div64In.toUInt32
    let q32 : UInt32 := (1000 : UInt32) / div32In
    let r32 : UInt32 := (1000 : UInt32) % div32In
    AccountView.writeDataU64 outAcc 48 ((q32 ^^^ r32).toUInt64)
    let cmpBufA ← stackAlloc 32
    memset cmpBufA 0xFF 32
    let loopRes := match CompilerRegression.sumOptLoop natSeed none with
      | none => 999
      | some s => s
    AccountView.writeDataU64 outAcc 240 loopRes

/-- Same shape as `entryMemset`, but 64 bytes into a 32-byte buffer. Must be rejected. -/
def entryMemsetOob (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, _progId) ← Input.parse1 input
  let u0 ← loadU8 ix.ptr 24
  if u0.toUInt64 > 500 then
    CompilerRegression.unreachableHelper outAcc u0.toUInt64
  else
    let natSeed ← loadU64 ix.ptr 26
    let div64In ← loadU64 ix.ptr 34
    let div32In : UInt32 := div64In.toUInt32
    let q32 : UInt32 := (1000 : UInt32) / div32In
    let r32 : UInt32 := (1000 : UInt32) % div32In
    AccountView.writeDataU64 outAcc 48 ((q32 ^^^ r32).toUInt64)
    let cmpBufA ← stackAlloc 32
    memset cmpBufA 0xFF 64
    let loopRes := match CompilerRegression.sumOptLoop natSeed none with
      | none => 999
      | some s => s
    AccountView.writeDataU64 outAcc 240 loopRes

/-- `y` is not provably inside the 8-byte buffer. Publishing it must stay rejected. -/
def entryRetUnbounded (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  let y ← loadU64 ix.ptr 0
  let retBuf ← stackAlloc 8
  storeU64 retBuf 0 1
  setReturnData retBuf y

/-! ## #65 Pack slots are per call, and the value actually stored is the one that counts -/

@[noinline] def fill7 (a b c d e f buf : UInt64) : SolanaM Unit :=
  storeU64 buf 0 (a + b + c + d + e + f)

@[noinline] def peek7 (a b c d e f p : UInt64) : SolanaM UInt64 := do
  return (← loadU64 p 0) + a + b + c + d + e + f

@[noinline] def fillFirst (buf a b c d e f : UInt64) : SolanaM Unit :=
  storeU64 buf 0 (a + b + c + d + e + f)

/-- `peek7`'s 7th argument is the input pointer. A previous pack store must not taint it. -/
@[noinline] def workBoth (input : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 8
  fill7 1 2 3 4 5 6 buf
  let x ← peek7 1 2 3 4 5 6 input
  return x + (← loadU64 buf 0)

@[noinline] def workPeekOnly (input : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 8
  storeU64 buf 0 21
  let x ← peek7 1 2 3 4 5 6 input
  return x + (← loadU64 buf 0)

@[noinline] def workBufFirst (input : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 8
  fillFirst buf 1 2 3 4 5 6
  let x ← peek7 1 2 3 4 5 6 input
  return x + (← loadU64 buf 0)

@[noinline] def ret7 (a b c d e f p : UInt64) : SolanaM UInt64 := do
  -- `a`..`f` stay live so `p` is still the packed 7th argument.
  if a + b + c + d + e + f == 0 then return p else return p

/-- After a stack buffer used the pack slot, returning the input pointer is not a stack escape. -/
@[noinline] def workRetInput (input : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 8
  fill7 1 2 3 4 5 6 buf
  ret7 1 2 3 4 5 6 input

/-- Returning the stack buffer that was just stored in the pack slot must be rejected. -/
@[noinline] def workRetBuf (_input : Ptr) : SolanaM UInt64 := do
  let buf ← stackAlloc 8
  storeU64 buf 0 4
  ret7 1 2 3 4 5 6 buf

@[noinline] def poke16 (a b c d e f buf : UInt64) : SolanaM Unit := do
  if a + b + c + d + e + f == 0 then storeU64 buf 16 7 else storeU64 buf 16 7

@[noinline] def poke0 (a b c d e f buf : UInt64) : SolanaM Unit := do
  if a + b + c + d + e + f == 0 then storeU64 buf 0 7 else storeU64 buf 0 7

/-- Offset is a parameter, so the callee cannot bound the store. Must be rejected. -/
@[noinline] def pokeDyn (a b c d e f buf off : UInt64) : SolanaM Unit := do
  if a + b + c + d + e + f == 0 then storeU64 buf off 1 else storeU64 buf off 1

def entryPack (input : Ptr) : SolanaM Unit := do
  let x ← workBoth input
  log64 x 0 0 0 0

def entryPackPeek (input : Ptr) : SolanaM Unit := do
  let x ← workPeekOnly input
  log64 x 0 0 0 0

def entryPackFirst (input : Ptr) : SolanaM Unit := do
  let x ← workBufFirst input
  log64 x 0 0 0 0

def entryRetInput (input : Ptr) : SolanaM Unit := do
  let x ← workRetInput input
  log64 x 0 0 0 0

def entryRetBuf (input : Ptr) : SolanaM Unit := do
  let p ← workRetBuf input
  log64 p 0 0 0 0

def entryPokeOob (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  poke16 1 2 3 4 5 6 buf

/-- The pack slot held the input pointer, then an 8-byte buffer that is stored at offset 16. -/
def entrySecondOob (input : Ptr) : SolanaM Unit := do
  let _ ← peek7 1 2 3 4 5 6 input
  let buf ← stackAlloc 8
  poke16 1 2 3 4 5 6 buf

def entryPokeDyn (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 8
  pokeDyn 1 2 3 4 5 6 buf 0

/-- In-bounds store through the pack slot after another call used that slot for the input. -/
def entrySecondOk (input : Ptr) : SolanaM Unit := do
  let x ← peek7 1 2 3 4 5 6 input
  let buf ← stackAlloc 8
  poke0 1 2 3 4 5 6 buf
  log64 (x + (← loadU64 buf 0)) 0 0 0 0

/-! ## #53 `sol_sha256` hash chain whose two buffers swap each round -/

def N : UInt64 := 5

def loopDirect (desc cur out i : UInt64) : SolanaM Unit := do
  if h : i < N then
    storeU64 desc 0 cur
    storeU64 desc 8 32
    let rc ← sha256 desc 1 out
    SolanaM.require (rc == 0) Err.invalidArgument
    loopDirect desc cur out (i + 1)
  else
    pure ()
termination_by N.toNat - i.toNat
decreasing_by
  have := u64_succ_toNat h
  have := UInt64.lt_iff_toNat_lt.mp h
  omega

def loopSwap (desc cur out i : UInt64) : SolanaM Unit := do
  if h : i < N then
    storeU64 desc 0 cur
    storeU64 desc 8 32
    let rc ← sha256 desc 1 out
    SolanaM.require (rc == 0) Err.invalidArgument
    loopSwap desc out cur (i + 1)
  else
    pure ()
termination_by N.toNat - i.toNat
decreasing_by
  have := u64_succ_toNat h
  have := UInt64.lt_iff_toNat_lt.mp h
  omega

def loopSel (desc sib cur out i : UInt64) : SolanaM Unit := do
  if h : i < N then
    storeU64 desc 0 (if i &&& 1 == 1 then sib else cur)
    storeU64 desc 8 32
    let rc ← sha256 desc 1 out
    SolanaM.require (rc == 0) Err.invalidArgument
    loopSel desc sib cur out (i + 1)
  else
    pure ()
termination_by N.toNat - i.toNat
decreasing_by
  have := u64_succ_toNat h
  have := UInt64.lt_iff_toNat_lt.mp h
  omega

def loopMerkle (desc sib cur out idx i : UInt64) : SolanaM Unit := do
  if h : i < N then
    let right := idx &&& 1 == 1
    storeU64 desc 0 (if right then sib else cur)
    storeU64 desc 8 32
    storeU64 desc 16 (if right then cur else sib)
    storeU64 desc 24 32
    let rc ← sha256 desc 2 out
    SolanaM.require (rc == 0) Err.invalidArgument
    loopMerkle desc sib out cur (idx >>> 1) (i + 1)
  else
    pure ()
termination_by N.toNat - i.toNat
decreasing_by
  have := u64_succ_toNat h
  have := UInt64.lt_iff_toNat_lt.mp h
  omega

@[inline] def fill (a : Ptr) : SolanaM Unit := do
  storeU64 a 0 1
  storeU64 a 8 2
  storeU64 a 16 3
  storeU64 a 24 4

def entryDirect (_input : Ptr) : SolanaM Unit := do
  let desc ← stackAlloc 16
  let a ← stackAlloc 32
  let b ← stackAlloc 32
  fill a
  loopDirect desc a b 0
  let v ← loadU64 b 0
  if v == 0 then SolanaM.fail 1 else pure ()

def entrySwap (_input : Ptr) : SolanaM Unit := do
  let desc ← stackAlloc 16
  let a ← stackAlloc 32
  let b ← stackAlloc 32
  fill a
  loopSwap desc a b 0
  let v ← loadU64 b 0
  if v == 0 then SolanaM.fail 1 else pure ()

def entrySel (input : Ptr) : SolanaM Unit := do
  let desc ← stackAlloc 16
  let a ← stackAlloc 32
  let b ← stackAlloc 32
  fill a
  loopSel desc input a b 0
  let v ← loadU64 b 0
  if v == 0 then SolanaM.fail 1 else pure ()

def entryMerkle (input : Ptr) : SolanaM Unit := do
  let desc ← stackAlloc 32
  let a ← stackAlloc 32
  let b ← stackAlloc 32
  fill a
  let idx ← loadU64 input 0
  loopMerkle desc input a b idx 0
  let v ← loadU64 b 0
  if v == 0 then SolanaM.fail 1 else pure ()

/-- Digest written into a 16-byte buffer. Must be rejected with or without a swap. -/
def entryDirectOob (_input : Ptr) : SolanaM Unit := do
  let desc ← stackAlloc 16
  let a ← stackAlloc 32
  let b ← stackAlloc 16
  fill a
  loopDirect desc a b 0

/-- The swap makes both buffers receive the 32-byte write. The 16-byte one must be rejected. -/
def entrySwapTight (_input : Ptr) : SolanaM Unit := do
  let desc ← stackAlloc 16
  let a ← stackAlloc 16
  let b ← stackAlloc 32
  storeU64 a 0 1
  loopSwap desc a b 0

section SoundnessChecks
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mentions (msg : String) : Bool := (msg.splitOn "stackAlloc-derived pointer").length > 1
  let accept (nm : Name) : CommandElabM Unit := do
    match LeanSVM.Compiler.compileEntrypointCertified env nm with
    | .error e => throwError s!"lean-svm stack REGRESSION: {nm} failed --certify: {e}"
    | .ok _ => pure ()
  let reject (nm : Name) : CommandElabM Unit := do
    match LeanSVM.Compiler.compileEntrypointCertified env nm with
    | .ok _ => throwError s!"lean-svm stack REGRESSION: {nm} passed --certify but must be rejected"
    | .error e =>
      if !mentions e then
        throwError s!"lean-svm stack REGRESSION: {nm} rejected unexpectedly: {e}"
  accept ``Examples.CompilerRegression.entrypoint
  accept ``entryMemset
  accept ``entryPack
  accept ``entryPackPeek
  accept ``entryPackFirst
  accept ``entryRetInput
  accept ``entrySecondOk
  accept ``entryDirect
  accept ``entrySwap
  accept ``entrySel
  accept ``entryMerkle
  reject ``entryMemsetOob
  reject ``entryRetUnbounded
  reject ``entryRetBuf
  reject ``entryPokeOob
  reject ``entrySecondOob
  reject ``entryPokeDyn
  reject ``entryDirectOob
  reject ``entrySwapTight
end SoundnessChecks

end Examples.ClusterCRegression

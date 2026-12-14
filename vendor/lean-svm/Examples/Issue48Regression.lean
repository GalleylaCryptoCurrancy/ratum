/-
  Examples.Issue48Regression
  Build-time regression suite for the `Lower.lean` soundness findings of lean-svm#48.

  Every witness below either compiles under `compileEntrypointCertified` with EXACT
  `SolanaM.runEntry`-matching semantics (checked against `evalIRProg` of the certified optimized
  program on a grid of inputs) or is rejected with a specific, clear compiler error. A silent
  `--certify` pass with mismatching sBPF fails the build.

  1. [HIGH] Tail-call hijack across inlined mutual recursion (`probeRecScalarHijack`,
     `probeGuardHijack`): a self tail call reached from a NON-tail inlined helper must not jump
     to the enclosing loop block (dropping the helper's continuation, e.g. a `SolanaM.fail`).
  2. [MEDIUM-HIGH] Stack-frame escape guard bypasses: (A) phi-merged stack pointer
     (`probeStackLeak`), (B) laundering through `sysMemcpy` (`probeAutoLeakMemcpy`),
     (C) writes through caller out-pointers from `SolanaM Unit` helpers (`probeUnitOutPtrLeak`),
     (D) mutually recursive `@[noinline]` helpers (`probeMutStackEscape`), and (E) laundering
     through neighbouring (contiguous) allocations (`probeAdjLeak`, `probeDynAdjLeak`,
     `probeCpyAdjLeak`, `probeAutoAdjLeak`), and (F, Grok R45 F1) a frame pointer stored at a
     dynamic offset that reaches the CALLER's frame (`probeCrossFrame`), also relayed through a
     nested helper's parameter (`probeCrossRelay`); exact or rejected when auto-outlined
     (`probeAutoCrossFrame`). (G, Grok R52 `Cx65`) ANY load/store/`storeImm`/syscall buffer
     through a stack pointer must stay provably inside its `stackAlloc` buffer, whatever the
     value (`probeCursorClobber`, `probeCursorReg`, `probeFrameClobber`, `probeFrameRead`,
     `probeScalarRelay`, `probeMemsetClobber`, `probeMemcpyRead`, `probeStaticAbove`,
     `probeUnboundedStackIdx`, a caller buffer accessed by a helper at an unbounded offset:
     `probeEntryBufPoke`, `probeHelperBufPoke`; at the entrypoint, provably out-of-buffer offsets:
     `probeBranchLayout`, `probeAcrossCall`); bounded-reach escape `probeReachLeak` (vs
     `ctrlReachSafe`) and inline retry under a caller guard (`ctrlGuardedFill`). (H) Uninitialized
     reads of a reused outlined frame see `SolanaM`'s fresh zeros (`probeReadUninit`,
     `probeUninitViaCallee`, `probeUninitBelow`, `probeUninitMemcpy`, `probeUninitHash`). (I, Grok
     R63) Descriptor slice pointers stored into frame buffers must stay inside their `stackAlloc`
     buffer (`probeDescHash`), entry `memcpy`/`memmove` checks full length (`probeFarHi`), and
     entry dynamic-offset `stackAlloc` accesses are rejected, with outlined calls or without
     (`probeDeadRead`, `probeDeadStore`, `probeDeadReadAutoInline`, `probeBranchDynEntry`, vs the
     guarded `ctrlDeadReadGuarded`). A compiler-known out-of-buffer offset is rejected outright
     (`probeDeadReadKnownOff`). (J, Grok
     R66 N1-N3) A `stackAlloc` pointer that is stored and loaded back, or that reaches an outlined
     helper as a parameter / through a context struct, is checked like the direct pointer: indexed
     accesses (`probeEntryReload`, `probeSplitReload`, `probeBoxLoad`, `probeBoxStore`, ...),
     `memcpy` (`probeEntryMemcpy`, `probeCpyBoxLen`) and hash / PDA descriptor slices, pointer and
     length (`probeParamHash`, `probeBoxHash`, `probeKeccakBox`, `probeBlakeBox`, `probeEntryHash`,
     `probeHashLenConst`, `probeHashLenDyn`, `probePdaParam`) and CPI meta / signer-seed pointers
     (`probeCpiMeta`, `probeCpiSeed`). In-bounds uses stay exact
     (`ctrlEntryReloadGuarded`, `ctrlReloadInBounds`, `ctrlCtxStruct`, `ctrlHashBox`). The
     unbounded `probeEntryReloadAuto` is rejected. (K, Qwen4
     Cluster C hunt) The same holds in an entrypoint that makes no outlined call, also when the
     reloaded pointer may be one of several buffers or has no exact fact at all (`reloadOob64`,
     `storeReloadAltOob`, `probeBranchStoreReload`, `probeSel9Reload`, `probeDynOffReload`,
     `probeSlotCopyReload`, `probeHalvesReload`, `probeLoopReload`, vs `ctrlAltReloadOk`). (L, Grok
     R106) A `stackAlloc` pointer stored in a `sol_invoke_signed_c` descriptor must fit its buffer
     together with its paired length or count, not just with its first byte: instruction
     `data_len` (`probeAssignLen`, the certified counterexample), `metas_len * 16` and the 32-byte
     meta keys (`probeMetasLen`, `probeMetaKey`), `infos_len * 56` and the account-info pointers
     (`probeInfosLen`, `probeInfoData`, `probeInfoOwner`), `seeds_len * 16`, the seed count of a
     group and each seed `len` (`probeSeedsLen`, `probeSeedArrLen`, `probeSeedLen`). A length the
     compiler has no bound for is rejected, however it got there (`probeLenDyn`,
     `probeLenBranch`, `probeLenNarrow`, `probeLenMemcpy`, `probeLenRetData`,
     `probeLenRetDataHelper`, `probeLenByHelper`, `probeDataByHelper`, `probeXorData`,
     `probeCpiWriteAlias`, `probeCpiWriteAliasHelper`, `probeSeedsTwoWay`), also when the
     descriptor is built by the caller and invoked by a helper (`probeLenViaHelper`,
     `probeLenVia2`, `probeLenBox`, `probeRootInexact`, `probeCpiWriteAlias2`) or built by a
     helper over the caller's buffer (`probeLenConstHelper`, `probeLenParam`, `probeLenPacked`,
     `probeLenComputed`). In-bounds descriptors stay exact and outlined (`ctrlAssignIn`,
     `ctrlAssignFit`, `ctrlMetasIn`, `ctrlSeedsIn`, `ctrlSeedsTwoWay`, `ctrlViaHelper`,
     `ctrlVia2`, `ctrlBox`, `ctrlLenParam`, `ctrlLenPacked`, `ctrlLenComputedInput`,
     `ctrlSeedBuilder`, `ctrlTokenCpi`).
  3. [LOW-MEDIUM] Silent deletion of `.err` recovery branches on trapping hardware syscalls
     (`probeSysShaCatch`, `probeSysGetClockCatch`, `probeSysMemcpyCatch`, `probeHelperCatch`,
     `probeArgCatch`), also behind an identity `SvmStep` wrapper (Grok R45 F2: `probeLaunder`,
     `probeLaunderInline`, `probeLaunderBox`, `probeLaunderDeep`) or inside an `.ok` payload
     (`probeOkPayloadBox`, `probeOkPayloadNested`).
  4. [MEDIUM] Statement hygiene v4 sees `False`/`True` through plain definitions (Grok R45 F3:
     `HygProbe.hiddenFalseAnte`, `HygProbe.hiddenProofEx`, `HygProbe.hiddenTrue`); v5 also sees
     compound and `@[irreducible]` stand-ins and `δ`-tautologies (Grok R52 F2-F4 & R63:
     `HygProbe.notTrueAnte`, `andFalseAnte`, `piFalseAnte`, `badEqAnte`, `truOrConcl`, `idPtoP`,
     `pToIdP`, `iffRefl`, `idIff`, `iffId`, `irrAnte`, `nestedFal`).

  Positive controls check that legitimate patterns still compile with exact semantics:
  tail-recursive loops calling non-recursive helpers, `@[noinline]` helpers building
  pointer-holding scratch structures in their own frame (CPI/`sol_sha256` descriptor style),
  scalar writes through caller out-pointers, and standard `do`-notation syscall error
  propagation (including the `SolanaM.runEntry` entrypoint shape), BOUNDED dynamic-index
  scalar stores into a helper's own stack array, a guard-bounded (`require (n ≤ 16)`) syscall
  length, an account-memory dynamic index, a callee that writes a buffer before the caller reads
  it, an identity `SvmStep` wrapper around a propagated syscall result, and user-level `.err`
  recovery downstream of a trapping syscall's scalar `.ok` result.
-/
import LeanSVM
import LeanSVM.Verify.Hygiene

open LeanSVM

namespace Examples.Issue48Regression

/-! ### 1. Tail-call hijack across inlined mutual recursion -/

mutual
partial def recScalarOuter (n m : UInt64) : UInt64 :=
  if n == 0 then m
  else if m == 0 then recScalarOuter (n - 1) m
  else recScalarInner n + 1

partial def recScalarInner (n : UInt64) : UInt64 :=
  recScalarOuter (n - 1) 0
end

def probeRecScalarHijack (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let m ← loadU64 input 8
  let res := recScalarOuter n m
  if res == 0 then SolanaM.fail 77 else pure ()

mutual
partial def guardOuter (n m : UInt64) : SolanaM Unit := do
  if n == 0 then
    if m == 0 then pure () else SolanaM.fail 77
  else if m == 0 then
    guardOuter (n - 1) m
  else
    guardInner n
    SolanaM.fail 99

partial def guardInner (n : UInt64) : SolanaM Unit :=
  guardOuter (n - 1) 0
end

def probeGuardHijack (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let m ← loadU64 input 8
  guardOuter n m

/-! ### 2. Stack-frame escape guard bypasses -/

/-- (A) Stack pointer merged through a CFG join (block parameter), stored and reloaded. -/
@[noinline]
def helperStackViaJp (c : UInt64) : SolanaM Ptr := do
  let slot ← stackAlloc 16
  let a ← stackAlloc 8
  storeU64 a 0 c
  let s : Ptr := if c == 0 then slot else slot + 8
  storeU64 s 0 a
  let q ← loadU64 s 0
  pure q

def probeStackLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let p1 ← helperStackViaJp x
  let p2 ← helperStackViaJp (x + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (B) Stack pointer laundered through `sysMemcpy` (no `@[noinline]`: auto-outline candidate). -/
def autoHelperLeakMemcpy (c : UInt64) : SolanaM UInt64 := do
  let slot ← stackAlloc 8
  let tmp ← stackAlloc 8
  let a ← stackAlloc 8
  storeU64 a 0 c
  storeU64 tmp 0 a
  memcpy slot tmp 8
  let q ← loadU64 slot 0
  let r1 := q + 1
  let r2 := r1 - 1
  if c == 999 then SolanaM.fail 5 else pure r2

def probeAutoLeakMemcpy (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let p1 ← autoHelperLeakMemcpy x
  let p2 ← autoHelperLeakMemcpy (x + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 77 else pure ()

/-- (C) `SolanaM Unit` helper writing its own stack pointer through a caller out-pointer. -/
def autoHelperUnitOutPtr (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 c
  let t1 := c + 1
  let t2 := t1 * 3
  let t3 := t2 ^^^ 7
  let t4 := t3 + 2
  let t5 := t4 - 1
  if t5 == 999999 then SolanaM.fail 55 else pure ()
  storeU64 outPtr 0 a

def probeUnitOutPtrLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out1 ← stackAlloc 8
  let out2 ← stackAlloc 8
  autoHelperUnitOutPtr out1 x
  autoHelperUnitOutPtr out2 (x + 1)
  let p1 ← loadU64 out1 0
  let p2 ← loadU64 out2 0
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 88 else pure ()

/-- (C') Same leak, but forced outlined via `@[noinline]`: must be rejected. -/
@[noinline]
def noinlineUnitOutPtr (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 c
  storeU64 outPtr 0 a

def probeNoinlineUnitOutPtrLeak (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out1 ← stackAlloc 8
  noinlineUnitOutPtr out1 x
  let p1 ← loadU64 out1 0
  let v1 ← loadU64 p1 0
  if v1 == x then pure () else SolanaM.fail 3

-- (D) Mutually recursive `@[noinline]` helpers passing a stack pointer into an in-progress one.
mutual
@[noinline] partial def mutEscA (p : Ptr) (n : UInt64) : SolanaM Ptr := do
  if n == 0 then pure p
  else mutEscB (n - 1)

@[noinline] partial def mutEscB (n : UInt64) : SolanaM Ptr := do
  let buf ← stackAlloc 32
  storeU64 buf 0 (n + 100)
  mutEscA buf n
end

def probeMutStackEscape (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let p1 ← mutEscA 0 n
  let p2 ← mutEscA 0 (n + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 88 else pure ()

/-- (E1) Laundering through a NEIGHBOURING allocation: stack allocations are contiguous, so
    `b + 8` is `a`. The pointer stored through `b + 8` is read back through `a`. -/
@[noinline] def adjLeak (c : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 8 x
  loadU64 a 0

def probeAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← adjLeak v
  let p2 ← adjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E2) Same, with a dynamic (input-controlled) offset from the neighbour. -/
@[noinline] def dynAdjLeak (c k : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 (b + k) 0 x
  loadU64 a 0

def probeDynAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let k ← loadU64 input 8
  let p1 ← dynAdjLeak v k
  let p2 ← dynAdjLeak (v + 1) k
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E3) `sysMemcpy` overrun: copying 16 bytes from an 8-byte buffer also copies the pointer
    stored in its neighbour. -/
@[noinline] def cpyAdjLeak (c : UInt64) : SolanaM UInt64 := do
  let holder ← stackAlloc 8
  let src ← stackAlloc 8
  let dst ← stackAlloc 16
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 holder 0 x
  storeU64 src 0 c
  memcpy dst src 16
  loadU64 dst 8

def probeCpyAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← cpyAdjLeak v
  let p2 ← cpyAdjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (E4) Non-`@[noinline]` neighbour laundering (auto-outline candidate): exact or rejected. -/
def autoAdjLeak (c : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  let b ← stackAlloc 8
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 8 x
  let q ← loadU64 a 0
  let r1 := q + 3
  let r2 := r1 - 3
  if c == 999 then SolanaM.fail 5 else pure r2

def probeAutoAdjLeak (input : Ptr) : SolanaM Unit := do
  let v ← loadU64 input 0
  let p1 ← autoAdjLeak v
  let p2 ← autoAdjLeak (v + 1)
  let v1 ← loadU64 p1 0
  let v2 ← loadU64 p2 0
  if v1 == v2 then SolanaM.fail 99 else pure ()

/-- (F1, Grok R45 F1) Frame pointer stored at `x - k` with `k = 4096` reloaded from memory (not
    a foldable constant): an outlined call frame sits at the caller's `r10 + 4096`, so in sBPF
    this hits the CALLER's first slot (`SolanaM`'s single descending cursor does not). -/
@[noinline] def leakAcrossFrame (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 42
  let tmp ← stackAlloc 8
  storeU64 tmp 0 4096
  storeU64 sink 0 1
  let k ← loadU64 tmp 0
  storeU64 (x - k) 0 x

def probeCrossFrame (_input : Ptr) : SolanaM Unit := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  leakAcrossFrame sink
  let p ← loadU64 slot 0
  if p == 0 then pure () else SolanaM.fail 77

/-- (F2) Relay: `relayOuter`'s frame pointer is written two frames down by `relayInner`. -/
@[noinline] def relayInner (p sink : Ptr) : SolanaM Unit := do
  let z ← stackAlloc 8
  storeU64 z 0 5
  let tmp ← stackAlloc 8
  storeU64 tmp 0 8192
  storeU64 sink 0 1
  let k ← loadU64 tmp 0
  storeU64 (z - k) 0 p

@[noinline] def relayOuter (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 42
  relayInner x sink
  let v ← loadU64 x 0
  storeU64 sink 0 v

def probeCrossRelay (_input : Ptr) : SolanaM Unit := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  relayOuter sink
  let p ← loadU64 slot 0
  if p == 0 then pure () else SolanaM.fail 77

/-- (F3) Same store in an auto-outline candidate (no `@[noinline]`): exact or rejected. -/
def autoLeakAcrossFrame (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 42
  let tmp ← stackAlloc 8
  storeU64 tmp 0 4096
  storeU64 sink 0 1
  let k ← loadU64 tmp 0
  storeU64 (x - k) 0 x
  storeU64 sink 8 2
  storeU64 sink 16 3

def probeAutoCrossFrame (_input : Ptr) : SolanaM Unit := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 24
  autoLeakAcrossFrame sink
  autoLeakAcrossFrame sink
  let p ← loadU64 slot 0
  if p == 0 then pure () else SolanaM.fail 77

/-! ### 3. `.err` recovery on trapping hardware syscalls -/

def probeSysShaCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match sysSha256 0 1 0 s with
  | .ok _ s' => .err 5 s'
  | .err _ s' => .ok () s'

def probeSysGetClockCatch (input : Ptr) : SolanaM Unit := fun s =>
  match sysGetClock input s with
  | .ok _ s' => .err 6 s'
  | .err _ s' => .ok () s'

def probeSysMemcpyCatch (input : Ptr) : SolanaM Unit := fun s =>
  match sysMemcpy input (input + 1) 8 s with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Standard propagation inside a helper, recovery in its caller (transitive case). -/
def hashBad : SolanaM UInt64 := do
  let rc ← sysSha256 0 1 0
  pure (rc + 1)

def probeHelperCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match hashBad s with
  | .ok _ s' => .err 5 s'
  | .err _ s' => .ok () s'

/-- Outlined helper recovering from `.err` of its `SvmStep` ARGUMENT: first outlined through a
    harmless call, then handed a trapping syscall result (must still be caught). -/
@[noinline] def recoverStep (r : SvmStep Unit) : SvmStep Unit :=
  match r with
  | .err _ s => .ok () s
  | ok => ok

def probeArgCatch (_input : Ptr) : SolanaM Unit := fun s =>
  match recoverStep (.ok () s) with
  | .err c s1 => .err c s1
  | .ok _ s1 => recoverStep (sysMemcpy 8 9 8 s1)

/-- (Grok R45 F2) Identity wrapper: its result carries the trapping `sysMemcpy` `.err`. -/
@[noinline] def launderStep (r : SvmStep Unit) : SvmStep Unit := r

def probeLaunder (_input : Ptr) : SolanaM Unit := fun s =>
  match launderStep (sysMemcpy 8 9 8 s) with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Inlined identity wrapper. -/
def launderInl (r : SvmStep Unit) : SvmStep Unit := r

def probeLaunderInline (_input : Ptr) : SolanaM Unit := fun s =>
  match launderInl (sysMemcpy 8 9 8 s) with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Wrapped in a structure by an outlined helper, then projected back out. -/
structure StepBox where
  step : SvmStep Unit
  tag : UInt64

@[noinline] def boxStep (r : SvmStep Unit) : StepBox := ⟨r, 1⟩

def probeLaunderBox (_input : Ptr) : SolanaM Unit := fun s =>
  match (boxStep (sysMemcpy 8 9 8 s)).step with
  | .ok _ s' => .err 7 s'
  | .err _ s' => .ok () s'

/-- Outlined helper recovering from a value DERIVED from its argument (via `launderStep`), first
    outlined through a harmless call. -/
@[noinline] def recoverDeep (r : SvmStep Unit) : SvmStep Unit :=
  let r2 := launderStep r
  match r2 with
  | .err _ s => .ok () s
  | ok => ok

def probeLaunderDeep (_input : Ptr) : SolanaM Unit := fun s =>
  match recoverDeep (.ok () s) with
  | .err c s1 => .err c s1
  | .ok _ s1 => recoverDeep (sysMemcpy 8 9 8 s1)

/-- The trapping step returned INSIDE an `.ok` payload (a structure), the outer `.err` propagated. -/
@[noinline] def okBoxStep (r : SvmStep Unit) : SolanaM StepBox := fun s => .ok ⟨r, 1⟩ s

def probeOkPayloadBox (_input : Ptr) : SolanaM Unit := fun s =>
  match okBoxStep (sysMemcpy 8 9 8 s) s with
  | .err e s1 => .err e s1
  | .ok b _ =>
    match b.step with
    | .ok _ s' => .err 7 s'
    | .err _ s' => .ok () s'

/-- Same with a nested `SolanaM (SvmStep Unit)` payload. -/
@[noinline] def okNestStep (r : SvmStep Unit) : SolanaM (SvmStep Unit) := fun s => .ok r s

def probeOkPayloadNested (_input : Ptr) : SolanaM Unit := fun s =>
  match okNestStep (sysMemcpy 8 9 8 s) s with
  | .err e s1 => .err e s1
  | .ok r _ =>
    match r with
    | .ok _ s' => .err 7 s'
    | .err _ s' => .ok () s'

/-! ### 2G. Frame accesses must stay inside their `stackAlloc` buffer (Grok R52 `Cx65`)

`SolanaM` lays every `stackAlloc` out on ONE descending cursor; sBPF gives every outlined call a
fresh frame at the caller's `r10 + 4096`. A dynamic offset `x ± k` therefore reaches a caller slot
for `k = 16` in `SolanaM` but for `k = 4096` in sBPF, whatever the stored or loaded value is. Each
probe reads `k` from the input, so the offset is not a foldable immediate. -/

@[noinline] def cursorClobber (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 (x + k) 0 42
  storeU64 sink 0 1

def probeCursorClobber (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  cursorClobber sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- Same address, register-valued store (`k + 7`), so it is not folded into `storeImm`. -/
@[noinline] def cursorReg (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  let w := k + 7
  storeU64 (x + k) 0 w
  storeU64 sink 0 1

def probeCursorReg (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  cursorReg sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

@[noinline] def frameClobber (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 (x - k) 0 42
  storeU64 sink 0 1

def probeFrameClobber (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  frameClobber sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- A LOAD through `x - k` observes the caller's slot. -/
@[noinline] def frameRead (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 sink 0 1
  let v ← loadU64 (x - k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

def probeFrameRead (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 99
  let sink ← stackAlloc 8
  frameRead sink k

/-- Two-level relay of a scalar store (`k = 8192`). -/
@[noinline] def relayScalarInner (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let z ← stackAlloc 8
  storeU64 (z - k) 0 42
  storeU64 sink 0 1

@[noinline] def relayScalarOuter (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let _x ← stackAlloc 8
  relayScalarInner sink k

def probeScalarRelay (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  relayScalarOuter sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- Syscall buffers count too: `sol_memset_` through `x - k`. -/
@[noinline] def memsetClobber (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  memset (x - k) 42 8
  storeU64 sink 0 1

def probeMemsetClobber (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  memsetClobber sink k
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- `sol_memcpy_` reading through `x - k`. -/
@[noinline] def memcpyRead (sink : Ptr) (k : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  memcpy sink (x - k) 8

def probeMemcpyRead (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 99
  let sink ← stackAlloc 8
  storeU64 sink 0 0
  memcpyRead sink k
  let v ← loadU64 sink 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- A constant offset past the buffer is out of bounds too (`x + 16` of an 8-byte buffer). -/
@[noinline] def staticAbove (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 16 42
  storeU64 sink 0 1

def probeStaticAbove (_input : Ptr) : SolanaM Unit := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let sink ← stackAlloc 8
  staticAbove sink
  let v ← loadU64 slot 0
  if v == 0 then pure () else SolanaM.fail 77

/-- Unbounded stack index: rejected (`n * 8` may leave `buf`). -/
@[noinline] def unboundedStackIdx (n : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 64
  storeU64 (buf + n * 8) 0 1
  loadU64 buf 0

def probeUnboundedStackIdx (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let v ← unboundedStackIdx n
  if v == 0 then pure () else SolanaM.fail 9

/-- Entrypoint: exclusive branches share stack slots, so `d + 8` is `a` in `SolanaM` (else-branch)
    but the branch's `b` in sBPF. Provably outside `d`'s 8 bytes: rejected even at the entry. -/
def probeBranchLayout (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0
  if c == 1 then
    let b ← stackAlloc 8
    storeU64 b 0 5
  else pure ()
  let d ← stackAlloc 8
  storeU64 d 8 42
  let v ← loadU64 a 0
  if v == 42 then SolanaM.fail 77 else pure ()

@[noinline] def touchSlot (sink : Ptr) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 7
  let y ← loadU64 x 0
  storeU64 sink 0 y

/-- Entrypoint: an outlined call between two allocations separates them in `SolanaM` only. -/
def probeAcrossCall (_input : Ptr) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 0
  touchSlot a
  let b ← stackAlloc 8
  storeU64 b 8 42
  let v ← loadU64 a 0
  if v == 42 then SolanaM.fail 77 else pure ()

/-- A caller's buffer accessed by a helper at an UNBOUNDED offset (`p + k`): rejected whether the
    caller is the entrypoint or an outlined helper. -/
@[noinline] def pokeAt (p : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let t ← stackAlloc 8
  storeU64 t 0 1
  storeU64 (p + k) 0 42
  loadU64 t 0

def probeEntryBufPoke (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let v ← pokeAt slot k
  if v == 42 then SolanaM.fail 77 else pure ()

@[noinline] def helperBufPoke (k : UInt64) : SolanaM UInt64 := do
  let slot ← stackAlloc 8
  storeU64 slot 0 0
  let _ ← pokeAt slot k
  loadU64 slot 0

def probeHelperBufPoke (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let v ← helperBufPoke k
  if v == 0 then pure () else SolanaM.fail 77

/-- Inline retry: the auto-outlined loop only knows `i < 16` (128 bytes), but the `@[noinline]`
    caller's guard keeps `i < n ≤ 4` inside its 32-byte buffer, so it is re-lowered with the loop
    inlined and certifies. -/
def fillGuarded (buf : Ptr) (i n : UInt64) : SolanaM Unit := do
  if _h : i < 16 then
    if i < n then
      storeU64 (buf + i * 8) 0 (i + 1)
      log64 i n 0 0 0
      fillGuarded buf (i + 1) n
termination_by (16 - i.toNat)
decreasing_by
  have hlt : i.toNat < 16 := UInt64.lt_iff_toNat_lt.mp _h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  omega

@[noinline] def guardedFill (n : UInt64) : SolanaM UInt64 := do
  SolanaM.require (n <= 4) 3
  let buf ← stackAlloc 32
  storeU64 buf 0 0
  fillGuarded buf 0 n
  fillGuarded buf 0 (n &&& 1)
  loadU64 buf 0

def ctrlGuardedFill (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let v ← guardedFill (n &&& 7)
  if v == 0 then pure () else SolanaM.fail 9

/-- Bounded reach: `pickWord` only reads `p[0, 16)`, so a frame pointer stored at `b + 8` reaches
    its result (an escape), but one stored at `b + 16` does not. -/
@[noinline] def pickWord (p : Ptr) (i : UInt64) : SolanaM UInt64 := loadU64 (p + (i &&& 1) * 8) 0

@[noinline] def reachLeak (c : UInt64) : SolanaM UInt64 := do
  let b ← stackAlloc 24
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 0 c
  storeU64 b 8 x
  storeU64 b 16 c
  pickWord b c

def probeReachLeak (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let p ← reachLeak c
  let v ← loadU64 p 0
  if v == c + 1 then SolanaM.fail 77 else pure ()

@[noinline] def reachSafe (c : UInt64) : SolanaM UInt64 := do
  let b ← stackAlloc 24
  let x ← stackAlloc 8
  storeU64 x 0 c
  storeU64 b 0 c
  storeU64 b 8 (c + 1)
  storeU64 b 16 x
  pickWord b c

def ctrlReachSafe (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let v ← reachSafe c
  if v == c || v == c + 1 then pure () else SolanaM.fail 9

/-! ### 2H. Fresh-stack zeros in reused outlined frames (Grok R52 follow-up)

`SolanaM` serves each `stackAlloc` from fresh (zero) stack memory; an sBPF frame is reused by every
call at its depth. The compiler zero-fills exactly the frame words an outlined helper may read
before writing them (`uninitZeroWords`), so each probe calls its helper twice and must be exact. -/

@[noinline] def readUninit (c : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 8
  let v ← loadU64 x 0
  storeU64 x 0 c
  pure v

def probeReadUninit (_input : Ptr) : SolanaM Unit := do
  let a ← readUninit 5
  let b ← readUninit 6
  if a + b == 0 then pure () else SolanaM.fail 77

@[noinline] def readThrough (p : Ptr) : SolanaM UInt64 := loadU64 p 0
@[noinline] def readBelow (p : Ptr) : SolanaM UInt64 := loadU64 (p - 8) 0
@[noinline] def writeThrough (p : Ptr) (c : UInt64) : SolanaM Unit := storeU64 p 0 c

/-- A callee reads the caller helper's uninitialized buffer. -/
@[noinline] def uninitViaCallee (c : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 8
  let v ← readThrough x
  storeU64 x 0 c
  pure v

def probeUninitViaCallee (_input : Ptr) : SolanaM Unit := do
  let a ← uninitViaCallee 5
  let b ← uninitViaCallee 6
  if a + b == 0 then pure () else SolanaM.fail 77

/-- A callee reads BELOW the passed pointer. -/
@[noinline] def uninitBelow (c : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 16
  let v ← readBelow (x + 8)
  storeU64 x 0 c
  storeU64 x 8 c
  pure v

def probeUninitBelow (_input : Ptr) : SolanaM Unit := do
  let a ← uninitBelow 5
  let b ← uninitBelow 6
  if a + b == 0 then pure () else SolanaM.fail 77

/-- `sol_memcpy_` out of an uninitialized buffer. -/
@[noinline] def uninitMemcpy (sink : Ptr) (c : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  memcpy sink x 8
  storeU64 x 0 c

def probeUninitMemcpy (_input : Ptr) : SolanaM Unit := do
  let sink ← stackAlloc 8
  uninitMemcpy sink 5
  uninitMemcpy sink 6
  let v ← loadU64 sink 0
  if v == 0 then pure () else SolanaM.fail 77

/-- `sol_sha256` over a descriptor whose slice is only written after hashing. -/
@[noinline] def uninitHash (c : UInt64) : SolanaM UInt64 := do
  let data ← stackAlloc 16
  let desc ← stackAlloc 16
  storeU64 desc 0 data
  storeU64 desc 8 16
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  storeU64 data 0 c
  storeU64 data 8 c
  loadU64 out 0

def probeUninitHash (_input : Ptr) : SolanaM Unit := do
  let a ← uninitHash 5
  let b ← uninitHash 6
  if a == b then pure () else SolanaM.fail 77

/-- A callee that writes the buffer first (`mustWrites`): exact, and no zero-fill is needed. -/
@[noinline] def writtenByCallee (c : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 8
  writeThrough x c
  loadU64 x 0

def ctrlWrittenByCallee (_input : Ptr) : SolanaM Unit := do
  let a ← writtenByCallee 5
  let b ← writtenByCallee 6
  if a + b == 11 then pure () else SolanaM.fail 77

/-- Guard-bounded length (`require (n ≤ 16)`): provably inside the buffer, stays outlined. -/
@[noinline] def guardedLen (n : UInt64) : SolanaM UInt64 := do
  SolanaM.require (n <= 16) 3
  let buf ← stackAlloc 128
  memset buf 7 (n * 8)
  loadU64 buf 0

def ctrlGuardedLen (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let v ← guardedLen (n &&& 31)
  if v == 0 then pure () else SolanaM.fail 9

/-- Account-memory dynamic index (not a stack pointer): stays outlined. -/
@[noinline] def accountIdx (p : Ptr) (n : UInt64) : SolanaM UInt64 := do
  loadU64 (p + n * 8) 0

def ctrlAccountIdx (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let v ← accountIdx input (n &&& 1)
  if v == 77 then SolanaM.fail 9 else pure ()

/-! ### 2I. Descriptor slice bounds, entry syscall length, & entry dynamic offset + calls (Grok R63) -/

/-- Outlined `sol_sha256` whose descriptor slice entry points outside its `stackAlloc` (`x - k`). -/
@[noinline] def hashCrossDyn (k : UInt64) : SolanaM UInt64 := do
  let x ← stackAlloc 8
  storeU64 x 0 1
  let desc ← stackAlloc 16
  storeU64 desc 0 (x - k)
  storeU64 desc 8 8
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  loadU64 out 0

def probeDescHash (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let slot ← stackAlloc 8
  storeU64 slot 0 0x1111222233334444
  let h ← hashCrossDyn k
  SolanaM.fail h

@[noinline] def touchWord : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 42

/-- Entrypoint dynamic load on its own `stackAlloc` while an outlined call runs: rejected. -/
def probeDeadRead (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let v ← loadU64 (b + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- Entrypoint dynamic store on its own `stackAlloc` while an outlined call runs: rejected. -/
def probeDeadStore (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 7
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  storeU64 (b + k) 0 99
  let v ← loadU64 a 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- Entrypoint `memcpy` with unbounded length on a `stackAlloc` buffer: rejected. -/
def probeFarHi (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let buf ← stackAlloc 8
  storeU64 buf 0 0
  let dst : UInt64 := 0x400000000
  memcpy dst buf n
  let v ← loadU64 dst 8
  if v == 99 then SolanaM.fail 77 else pure ()

/-- Auto-outlined helper alongside an entry dynamic-offset `stackAlloc` read. -/
def touchAutoDead (c : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 c
  log64 c 0 0 0 0
  let t1 := c + 1
  let t2 := t1 * 3
  let t3 := t2 ^^^ 7
  if t3 == 999999 then SolanaM.fail 5 else pure ()

/-- Inlining the callee does not make the unbounded offset safe (see `probeBranchDynEntry`):
    rejected. -/
def probeDeadReadAutoInline (input : Ptr) : SolanaM Unit := do
  let m ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchAutoDead 1
  touchAutoDead 2
  let b ← stackAlloc 8
  storeU64 b 0 0
  let v ← loadU64 (b + m) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- The same read behind a guard that keeps it inside `b`: exact. -/
def ctrlDeadReadGuarded (input : Ptr) : SolanaM Unit := do
  let m ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchAutoDead 1
  touchAutoDead 2
  let b ← stackAlloc 8
  storeU64 b 0 0x0706050403020100
  if m < 8 then
    let v ← loadU8 (b + m) 0
    if v.toUInt64 == m then SolanaM.fail 77 else pure ()
  else pure ()

/-- A call-free entrypoint is not laid out like `SolanaM` either: exclusive branches share their
    stack slots in sBPF, while the `SolanaM` cursor depends on the path taken. With `c = 0` and
    `m = 8` the model reads `a` (99) and the sBPF frame reads the unused half of the other
    branch's slot (0), so an offset the compiler cannot bound must be rejected here too. -/
def probeBranchDynEntry (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let m ← loadU64 input 8
  if c == 0 then
    let a ← stackAlloc 8
    storeU64 a 0 99
  else
    let a ← stackAlloc 16
    storeU64 a 0 55
    storeU64 a 8 66
  let b ← stackAlloc 8
  storeU64 b 0 0
  let v ← loadU64 (b + m) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- The offset is parked in a stack slot: the compiler still knows it is `0` or `24`, i.e.
    `[0, 32)` of the 8-byte `b`, a provably out-of-buffer access (rejected like `b + 24`). -/
def probeDeadReadKnownOff (input : Ptr) : SolanaM Unit := do
  let m ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchAutoDead 1
  touchAutoDead 2
  let b ← stackAlloc 8
  storeU64 b 0 0
  let tmp ← stackAlloc 8
  storeU64 tmp 0 (if m == 1 then 24 else 0)
  let off ← loadU64 tmp 0
  let v ← loadU64 (b + off) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- A pointer that is one of two `stackAlloc` buffers, read in bounds of both: each candidate is
    checked (lean-svm#53), so it is exact and the callee stays outlined. -/
def ctrlPhiRead (input : Ptr) : SolanaM Unit := do
  let m ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchAutoDead 1
  touchAutoDead 2
  let b ← stackAlloc 8
  storeU64 b 0 0
  let p := if m == 1 then a else b
  let v ← loadU64 p 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-! ### 2J. Reloaded / parameter-derived stack pointers and descriptor slices (Grok R66)

  A `stackAlloc` pointer that is stored and loaded back (frame slot, input memory, `memcpy`,
  return data, byte-wise, through a helper), or that reaches an outlined helper as a parameter or
  through a context struct, is still a pointer into that buffer: indexing it at an offset (or
  handing a syscall a descriptor slice whose pointer or length is) not provably inside the buffer
  must be rejected like the direct access (`probeDeadRead`), because the bytes next to the buffer
  differ between `SolanaM`'s single stack cursor and sBPF's per-call frames. -/

/-- Loads the pointer parked in `box` and indexes it. -/
@[noinline] def loadBox (box : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let p ← loadU64 box 0
  loadU64 (p + k) 0

/-- Stores through the pointer parked in `box`. -/
@[noinline] def pokeBox (box : Ptr) (k c : UInt64) : SolanaM Unit := do
  let p ← loadU64 box 0
  storeU64 (p + k) 0 c

@[noinline] def loadParam (p : Ptr) (k : UInt64) : SolanaM UInt64 := loadU64 (p + k) 0

/-- N1: the entry reloads its own `stackAlloc` pointer from a slot, then indexes it. -/
def probeEntryReload (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let p ← loadU64 box 0
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- N1: the reloaded pointer is rebuilt from two `u32` halves. -/
def probeSplitReload (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let lo ← loadU32 box 0
  let hi ← loadU32 box 4
  let p := lo.toNat.toUInt64 ||| (hi.toNat.toUInt64 <<< 32)
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- N1: byte-wise reassembly of the parked pointer. -/
def probeBytesReload (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let b0 ← loadU8 box 0
  let b1 ← loadU8 box 1
  let b2 ← loadU8 box 2
  let b3 ← loadU8 box 3
  let b4 ← loadU8 box 4
  let p := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32)
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- N1: an `@[noinline]` helper loads the parked pointer and indexes it. -/
def probeBoxLoad (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let v ← loadBox box k
  if v == 99 then SolanaM.fail 77 else pure ()

/-- N1: an `@[noinline]` helper stores through the parked pointer. -/
def probeBoxStore (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 7
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  pokeBox box k 99
  let v ← loadU64 a 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- The plain parameter form (already rejected before R66). -/
def probeParamLoad (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let v ← loadParam b k
  if v == 99 then SolanaM.fail 77 else pure ()

/-- N1 variants: the pointer is parked in INPUT memory (outside the frame). -/
def probeInputReload (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  storeU64 input 64 b
  let p ← loadU64 input 64
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- ... copied to a second slot with `memcpy`. -/
def probeMemcpyReload (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let box2 ← stackAlloc 8
  memcpy box2 box 8
  let p ← loadU64 box2 0
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- ... round-tripped through return data. -/
def probeRetDataReload (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  setReturnData box 8
  let box2 ← stackAlloc 8
  let pid ← stackAlloc 32
  let _ ← getReturnData box2 8 pid
  let p ← loadU64 box2 0
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

@[noinline] def putBox (box p : Ptr) : SolanaM Unit := storeU64 box 0 p
@[noinline] def getBox (box : Ptr) : SolanaM Ptr := loadU64 box 0

/-- ... parked by one helper and fetched by another. -/
def probeHelperReload (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  putBox box b
  let p ← getBox box
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- ... parked through a pointer that was itself loaded from memory. -/
def probeIndirectPark (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 0
  let bb ← stackAlloc 8
  storeU64 bb 0 box
  let q ← loadU64 bb 0
  storeU64 q 0 b
  let p ← loadU64 box 0
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- ... with one byte of the parked pointer overwritten (lands on the callee's slot on the
    `SolanaM` cursor, on `b` itself in the sBPF entry frame). -/
def probePartialOverwrite (_input : Ptr) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  storeU8 box 0 0xF0
  let p ← loadU64 box 0
  let v ← loadU64 p 0
  if v == 42 then SolanaM.fail 77 else pure ()

/-- The whole reload pattern inside an outlined helper's own frame. -/
@[noinline] def ownReload (k : UInt64) : SolanaM UInt64 := do
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let p ← loadU64 box 0
  loadU64 (p + k) 0

def probeOwnReload (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let v ← ownReload k
  if v == 99 then SolanaM.fail 77 else pure ()

@[noinline] def derefBox (box : Ptr) : SolanaM UInt64 := do
  let p ← loadU64 box 0
  loadU64 p 0

/-- A helper parks `p + k` (its parameter) in its own frame, and a nested helper dereferences it. -/
@[noinline] def relayCtx (p : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let ctx ← stackAlloc 8
  storeU64 ctx 0 (p + k)
  derefBox ctx

def probeRelayCtx (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let v ← relayCtx b k
  if v == 99 then SolanaM.fail 77 else pure ()

/-- N3: constant-length `memcpy` from the reloaded pointer. -/
def probeEntryMemcpy (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let p ← loadU64 box 0
  let dst : UInt64 := 0x400000000
  memcpy dst (p + k) 8
  let v ← loadU64 dst 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- N3 in a helper: the copy LENGTH leaves the reloaded pointer's buffer. -/
@[noinline] def cpyBoxLen (box : Ptr) : SolanaM UInt64 := do
  let p ← loadU64 box 0
  let t ← stackAlloc 24
  memcpy t p 24
  loadU64 t 16

def probeCpyBoxLen (_input : Ptr) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let v ← cpyBoxLen box
  if v == 99 then SolanaM.fail 77 else pure ()

/-- N2: `sol_sha256` descriptor slice built from the parameter itself. -/
@[noinline] def hashParam (p : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let desc ← stackAlloc 16
  storeU64 desc 0 (p + k)
  storeU64 desc 8 8
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  loadU64 out 0

def probeParamHash (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let h ← hashParam b k
  SolanaM.fail h

/-- N2: descriptor slices built from the pointer a helper loads from `box`. -/
@[noinline] def hashBox (box : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let p ← loadU64 box 0
  let desc ← stackAlloc 16
  storeU64 desc 0 (p + k)
  storeU64 desc 8 8
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  loadU64 out 0

@[noinline] def keccakBox (box : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let p ← loadU64 box 0
  let desc ← stackAlloc 16
  storeU64 desc 0 (p + k)
  storeU64 desc 8 8
  let out ← stackAlloc 32
  let _ ← keccak256 desc 1 out
  loadU64 out 0

@[noinline] def blakeBox (box : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let p ← loadU64 box 0
  let desc ← stackAlloc 16
  storeU64 desc 0 (p + k)
  storeU64 desc 8 8
  let out ← stackAlloc 32
  let _ ← blake3 desc 1 out
  loadU64 out 0

def probeBoxHash (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let box ← stackAlloc 8
  storeU64 box 0 b
  let h ← hashBox box k
  SolanaM.fail h

def probeKeccakBox (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let box ← stackAlloc 8
  storeU64 box 0 b
  let h ← keccakBox box k
  SolanaM.fail h

def probeBlakeBox (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let box ← stackAlloc 8
  storeU64 box 0 b
  let h ← blakeBox box k
  SolanaM.fail h

/-- N2: the entry builds the descriptor from its reloaded pointer. -/
def probeEntryHash (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let box ← stackAlloc 8
  storeU64 box 0 b
  let p ← loadU64 box 0
  let desc ← stackAlloc 16
  storeU64 desc 0 (p + k)
  storeU64 desc 8 8
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  let h ← loadU64 out 0
  SolanaM.fail h

/-- N2: the slice LENGTH (constant or dynamic) leaves the parameter's buffer. -/
@[noinline] def hashParam24 (p : Ptr) : SolanaM UInt64 := do
  let desc ← stackAlloc 16
  storeU64 desc 0 p
  storeU64 desc 8 24
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  loadU64 out 0

def probeHashLenConst (_input : Ptr) : SolanaM Unit := do
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let h ← hashParam24 b
  SolanaM.fail h

@[noinline] def hashParamLen (p : Ptr) (n : UInt64) : SolanaM UInt64 := do
  let desc ← stackAlloc 16
  storeU64 desc 0 p
  storeU64 desc 8 n
  let out ← stackAlloc 32
  let _ ← sha256 desc 1 out
  loadU64 out 0

def probeHashLenDyn (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let h ← hashParamLen b n
  SolanaM.fail h

/-- N2: PDA seed descriptor built from the parameter. -/
@[noinline] def pdaParam (p : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let desc ← stackAlloc 16
  storeU64 desc 0 (p + k)
  storeU64 desc 8 8
  let pid ← stackAlloc 32
  storeU64 pid 0 0
  storeU64 pid 8 0
  storeU64 pid 16 0
  storeU64 pid 24 0
  let out ← stackAlloc 32
  let _ ← createProgramAddress desc 1 pid out
  loadU64 out 0

def probePdaParam (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let h ← pdaParam b k
  SolanaM.fail h

/-- N2: CPI descriptors. `p + k` as an account-meta key pointer and as a signer-seed slice
    (buffers reached from the `sol_invoke_signed_c` arguments through stored pointers). -/
@[noinline] def cpiMetaParam (p : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let pid ← stackAlloc 32
  storeU64 pid 0 1
  storeU64 pid 8 0
  storeU64 pid 16 0
  storeU64 pid 24 0
  let mt ← stackAlloc 16
  storeU64 mt 0 (p + k)
  storeU64 mt 8 0
  let ix ← stackAlloc 40
  storeU64 ix 0 pid
  storeU64 ix 8 mt
  storeU64 ix 16 1
  storeU64 ix 24 0
  storeU64 ix 32 0
  sysInvokeSignedC ix 0 0 0 0

def probeCpiMeta (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let h ← cpiMetaParam b k
  SolanaM.fail h

@[noinline] def cpiSeedBox (box : Ptr) (k : UInt64) : SolanaM UInt64 := do
  let p ← loadU64 box 0
  let pid ← stackAlloc 32
  storeU64 pid 0 1
  storeU64 pid 8 0
  storeU64 pid 16 0
  storeU64 pid 24 0
  let ix ← stackAlloc 40
  storeU64 ix 0 pid
  storeU64 ix 8 0
  storeU64 ix 16 0
  storeU64 ix 24 0
  storeU64 ix 32 0
  let seed ← stackAlloc 16
  storeU64 seed 0 (p + k)
  storeU64 seed 8 8
  let signers ← stackAlloc 16
  storeU64 signers 0 seed
  storeU64 signers 8 1
  sysInvokeSignedC ix 0 0 signers 1

def probeCpiSeed (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 1
  let box ← stackAlloc 8
  storeU64 box 0 b
  let h ← cpiSeedBox box k
  SolanaM.fail h

/-- Auto-outlined callee next to an entry reload at an unbounded offset. -/
def touchAutoReload (c : UInt64) : SolanaM Unit := do
  let x ← stackAlloc 8
  storeU64 x 0 c
  log64 c 0 0 0 0
  let t1 := c + 1
  let t2 := t1 * 3
  let t3 := t2 ^^^ 7
  let t4 := t3 + c
  if t4 == 999999 then SolanaM.fail 5 else pure ()

/-- Inlining the callee does not make the reloaded pointer's unbounded offset safe: rejected. -/
def probeEntryReloadAuto (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchAutoReload 1
  touchAutoReload 2
  let b ← stackAlloc 8
  storeU64 b 0 0
  let box ← stackAlloc 8
  storeU64 box 0 b
  let p ← loadU64 box 0
  let v ← loadU64 (p + k) 0
  if v == 99 then SolanaM.fail 77 else pure ()

/-- The same reload behind a guard that keeps the access inside `b`: exact. -/
def ctrlEntryReloadGuarded (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchAutoReload 1
  touchAutoReload 2
  let b ← stackAlloc 8
  storeU64 b 0 0x0706050403020100
  let box ← stackAlloc 8
  storeU64 box 0 b
  let p ← loadU64 box 0
  if k < 8 then
    let v ← loadU8 (p + k) 0
    if v.toUInt64 == k then SolanaM.fail 77 else pure ()
  else pure ()

/-- In-bounds use of a reloaded pointer next to an outlined call stays outlined and exact. -/
def ctrlReloadInBounds (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 99
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 (k + 5)
  let box ← stackAlloc 8
  storeU64 box 0 b
  let p ← loadU64 box 0
  let v ← loadU64 p 0
  if v == 5 then SolanaM.fail 33 else pure ()

/-- Context struct of buffer pointers read at in-bounds offsets by an outlined helper. -/
@[noinline] def readCtx (ctx : Ptr) : SolanaM UInt64 := do
  let p ← loadU64 ctx 0
  let q ← loadU64 ctx 8
  let x ← loadU64 p 8
  let y ← loadU64 q 0
  storeU64 p 0 (x + y)
  loadU64 p 0

def ctrlCtxStruct (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let b1 ← stackAlloc 16
  storeU64 b1 0 1
  storeU64 b1 8 k
  touchWord
  let b2 ← stackAlloc 8
  storeU64 b2 0 7
  let ctx ← stackAlloc 16
  storeU64 ctx 0 b1
  storeU64 ctx 8 b2
  let v ← readCtx ctx
  if v == 7 then pure () else SolanaM.fail v

/-- In-bounds descriptor slices from a reloaded pointer and from parameters. -/
@[noinline] def hashBoxOk (box q : Ptr) : SolanaM UInt64 := do
  let p ← loadU64 box 0
  let desc ← stackAlloc 32
  storeU64 desc 0 q
  storeU64 desc 8 8
  storeU64 desc 16 p
  storeU64 desc 24 8
  let out ← stackAlloc 32
  let _ ← sha256 desc 2 out
  loadU64 out 0

def ctrlHashBox (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let a ← stackAlloc 8
  storeU64 a 0 0x1111222233334444
  touchWord
  let b ← stackAlloc 8
  storeU64 b 0 k
  let box ← stackAlloc 8
  storeU64 box 0 b
  let h ← hashBoxOk box a
  SolanaM.fail h

/-! ### Positive controls -/

/-- Non-recursive helper inlined in NON-tail position inside a tail-recursive loop. -/
def mixStep (x : UInt64) : UInt64 := (x * x) ^^^ (x + 7)

partial def mixLoop (n acc : UInt64) : UInt64 :=
  if n == 0 then acc else mixLoop (n - 1) (acc + mixStep n)

def ctrlLoopNonTailHelper (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let r := mixLoop (n &&& 15) 1
  if r % 2 == 0 then SolanaM.fail 8 else pure ()

/-- `@[noinline]` helper building a pointer-holding scratch structure in ITS OWN frame
    (`sol_sha256` slice descriptor pointing at another local buffer, CPI-builder style) and
    returning only scalar data: must stay outlined and certified. -/
@[noinline]
def frameLocalDescriptorHash (seed : UInt64) : SolanaM UInt64 := do
  let data ← stackAlloc 16
  storeU64 data 0 seed
  storeU64 data 8 (seed + 1)
  let desc ← stackAlloc 16
  storeU64 desc 0 data
  storeU64 desc 8 16
  let out ← stackAlloc 32
  let rc ← sha256 desc 1 out
  SolanaM.require (rc == 0) Err.invalidArgument
  loadU64 out 0

def ctrlFrameLocalDescriptor (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let h1 ← frameLocalDescriptorHash x
  let h2 ← frameLocalDescriptorHash x
  if h1 == h2 then pure () else SolanaM.fail 9

/-- `@[noinline]` `SolanaM Unit` helper writing SCALARS through a caller out-pointer. -/
@[noinline]
def writeScalarOut (outPtr : Ptr) (c : UInt64) : SolanaM Unit := do
  let tmp ← stackAlloc 8
  storeU64 tmp 0 (c * 3)
  let v ← loadU64 tmp 0
  storeU64 outPtr 0 (v + 1)

def ctrlScalarOutPtr (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out ← stackAlloc 8
  writeScalarOut out x
  let v ← loadU64 out 0
  if v == x * 3 + 1 then pure () else SolanaM.fail 10

/-- Standard `do`-notation syscall error propagation (`let rc ← sysGetClock buf`). -/
def ctrlStdSysBind (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidArgument
  let slot ← loadU64 buf 0
  if slot == 12345678 then SolanaM.fail 11 else pure ()

def ctrlInner (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let out ← stackAlloc 32
  let desc ← stackAlloc 16
  storeU64 desc 0 input
  storeU64 desc 8 8
  let rc ← sha256 desc 1 out
  SolanaM.require (rc == 0) Err.invalidArgument
  if x == 0 then SolanaM.fail 12 else pure ()

/-- `SolanaM.runEntry` entrypoint shape (`.err code st ↦ (code, st)` at the entry exit). -/
def ctrlRunEntry (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (ctrlInner input) s

/-- `@[noinline]` helper storing SCALARS at a dynamic but BOUNDED index into its own stack array:
    `(n &&& 1) * 8 ∈ [0, 8]`, so the interval analysis proves every access inside `buf` (Grok R52);
    must stay outlined and exact. An unbounded index is rejected (`unboundedStackIdx`). -/
@[noinline] def dynIndexArray (n : UInt64) : SolanaM UInt64 := do
  let buf ← stackAlloc 64
  storeU64 buf 0 0
  storeU64 buf 8 0
  storeU64 (buf + (n &&& 1) * 8) 0 (n + 3)
  let a ← loadU64 buf 0
  let b ← loadU64 buf 8
  pure (a + b)

def ctrlDynIndexArray (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let r1 ← dynIndexArray n
  let r2 ← dynIndexArray (n + 1)
  if r1 + r2 == 2 * n + 7 then pure () else SolanaM.fail 13

/-- Identity `SvmStep` wrapper around a (non-overlapping) `sysMemcpy` with STANDARD propagation. -/
def ctrlLaunderPropagate (_input : Ptr) : SolanaM Unit := fun s =>
  match (stackAlloc 16 : SolanaM Ptr) s with
  | .err e s0 => .err e s0
  | .ok buf s0 =>
    match launderStep (sysMemcpy buf (buf + 8) 8 s0) with
    | .ok _ s' => .ok () s'
    | .err e s' => .err e s'

/-- User-level check whose `.err` the caller legitimately recovers from. -/
def userCheck (v : UInt64) : SolanaM UInt64 := fun s => if v == 7 then .ok v s else .err 3 s

/-- A trapping syscall's SCALAR `.ok` result must not taint later user-level `.err` recovery. -/
def ctrlRecoverAfterSys (_input : Ptr) : SolanaM Unit := fun s =>
  match (stackAlloc 40 : SolanaM Ptr) s with
  | .err e s0 => .err e s0
  | .ok buf s0 =>
    match sysGetClock buf s0 with
    | .err e s1 => .err e s1
    | .ok rc s1 =>
      match userCheck rc s1 with
      | .ok _ s2 => .err 9 s2
      | .err _ s2 => .ok () s2

/-! ### (K) Stack-reloaded pointers in a call-free entrypoint (Qwen4 Cluster C hunt)

A `stackAlloc` pointer stored into a stack slot and loaded back must be checked like the direct
pointer, also when it may be one of several buffers and when the entrypoint makes no outlined
call. The first two are the certified-ELF counterexamples of the hunt. The rest are variants of
the same class where the compiler has no exact fact for the pointer at all. -/

/-- A 16-byte buffer pointer, stored and reloaded, then a 64-byte `memset`. -/
def reloadOob64 (input : Ptr) : SolanaM Unit := do
  let (_o, _ix, _p) ← Input.parse1 input
  let buf ← stackAlloc 16
  storeU64 buf 0 1
  let slot ← stackAlloc 8
  storeU64 slot 0 buf
  let q ← loadU64 slot 0
  memset q 0xFF 64
  log64 q 0 0 0 0

/-- A pointer that is a 32-byte or a 16-byte buffer, stored and reloaded, then a 32-byte `memset`. -/
def storeReloadAltOob (input : Ptr) : SolanaM Unit := do
  let (_, ix, _) ← Input.parse1 input
  let c ← loadU64 ix.ptr 0
  let big ← stackAlloc 32
  let small ← stackAlloc 16
  storeU64 small 0 1
  storeU64 big 0 2
  let p : Ptr := if c == 0 then small else big
  let slot ← stackAlloc 8
  storeU64 slot 0 p
  let q ← loadU64 slot 0
  memset q 0xFF 32
  log64 q 0 0 0 0

/-- The two buffers reach the slot on different branches. -/
def probeBranchStoreReload (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let big ← stackAlloc 32
  let small ← stackAlloc 16
  let slot ← stackAlloc 8
  if c == 0 then storeU64 slot 0 small else storeU64 slot 0 big
  let q ← loadU64 slot 0
  memset q 0xFF 32
  log64 q 0 0 0 0

/-- More candidate buffers than the compiler tracks: the pointer has no exact fact. -/
def probeSel9Reload (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let b0 ← stackAlloc 32
  let b1 ← stackAlloc 32
  let b2 ← stackAlloc 32
  let b3 ← stackAlloc 32
  let b4 ← stackAlloc 32
  let b5 ← stackAlloc 32
  let b6 ← stackAlloc 32
  let b7 ← stackAlloc 32
  let b8 ← stackAlloc 16
  let p : Ptr :=
    if c == 0 then b0 else if c == 1 then b1 else if c == 2 then b2 else if c == 3 then b3
    else if c == 4 then b4 else if c == 5 then b5 else if c == 6 then b6 else if c == 7 then b7
    else b8
  let slot ← stackAlloc 8
  storeU64 slot 0 p
  let q ← loadU64 slot 0
  memset q 0xFF 32
  log64 q 0 0 0 0

/-- The stored pointer already carries an input-chosen offset. -/
def probeDynOffReload (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let buf ← stackAlloc 16
  let slot ← stackAlloc 8
  storeU64 slot 0 (buf + c)
  let q ← loadU64 slot 0
  memset q 0xFF 8
  log64 (← loadU64 buf 0) 0 0 0 0

/-- The slot is copied with `memcpy` before the reload. -/
def probeSlotCopyReload (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 16
  let s1 ← stackAlloc 8
  let s2 ← stackAlloc 8
  storeU64 s1 0 buf
  memcpy s2 s1 8
  let q ← loadU64 s2 0
  memset q 0xFF 64
  log64 q 0 0 0 0

/-- The pointer is reloaded as two 32-bit halves and reassembled. -/
def probeHalvesReload (_input : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 16
  let s1 ← stackAlloc 16
  storeU64 s1 0 buf
  let lo ← loadU32 s1 0
  let hi ← loadU32 s1 4
  let q : UInt64 := lo.toUInt64 ||| (hi.toUInt64 <<< 32)
  memset q 0xFF 64
  log64 q 0 0 0 0

/-- The slot is advanced in a loop, so the reloaded pointer walks out of its buffer. -/
def probeLoopReload (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let buf ← stackAlloc 16
  let slot ← stackAlloc 8
  storeU64 slot 0 buf
  let mut i : UInt64 := 0
  for _ in [0:4] do
    let q ← loadU64 slot 0
    storeU64 slot 0 (q + 8)
    i := i + n
  let q ← loadU64 slot 0
  memset q 0xFF 8
  log64 i 0 0 0 0

/-- In-bounds for BOTH candidate buffers: must compile with exact semantics. -/
def ctrlAltReloadOk (input : Ptr) : SolanaM Unit := do
  let c ← loadU64 input 0
  let big ← stackAlloc 32
  let small ← stackAlloc 16
  storeU64 small 8 1
  storeU64 big 8 2
  let p : Ptr := if c == 0 then small else big
  let slot ← stackAlloc 8
  storeU64 slot 0 p
  let q ← loadU64 slot 0
  memset q 0xFF 8
  let a ← loadU64 q 0
  let b ← loadU64 q 8
  if a == 0xFFFFFFFFFFFFFFFF && b == (if c == 0 then 1 else 2) then pure () else SolanaM.fail 21

/-! ### Grok R106: `sol_invoke_signed_c` descriptor LENGTHS

A `stackAlloc` pointer stored in a CPI descriptor was only checked for its first byte. The
syscall reads `data_len` bytes of instruction data, `metas_len * 16` bytes of metas (and 32
bytes per meta key), 32 / 16 / `data_len` / 32 bytes behind each account info pointer,
`seeds_len * 16` bytes per signer group and `len` bytes per seed. With an outlined call
between two buffers, the bytes past the end of a buffer are not the same in both layouts. -/

/-- System `Assign` skeleton: a 32-byte `owner` (`0x11`), an outlined call, then `data`
    (`dataSz` bytes), the program id, one account info and the instruction with
    `data_len = dataLen`. Returns `(ix, info, data)`. -/
@[inline] def assignSetup (dataSz dataLen : UInt64) : SolanaM (Ptr × Ptr × Ptr) := do
  let owner ← stackAlloc 32
  memset owner 0x11 32
  touchWord
  let data ← stackAlloc dataSz
  storeU32 data 0 1
  storeU32 data 4 0x11111111
  let pid ← stackAlloc 32
  memset pid 0 32
  let info ← stackAlloc 56
  memset info 0 56
  storeU64 info 32 owner
  let ix ← stackAlloc 40
  memset ix 0 40
  storeU64 ix 0 pid
  storeU64 ix 24 data
  storeU64 ix 32 dataLen
  return (ix, info, data)

def cpiFinish (rc : UInt64) : SolanaM Unit :=
  if rc == 0 then SolanaM.fail 77 else SolanaM.fail 88

/-- The R106 witness (`Cx106.probeAssignLen`): `data_len = 36` over an 8-byte buffer. `SolanaM`
    returned 88, the certified IR 77. -/
def probeAssignLen (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 36
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

def ctrlAssignIn (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- Exact-fit 36-byte data: the `Assign` compare runs, on the same bytes in both models. -/
def ctrlAssignFit (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, data) ← assignSetup 36 36
  memset (data + 4) 0x11 32
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- `metas_len = 3` over a one-meta (16-byte) buffer. -/
def probeMetasLen (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let key ← stackAlloc 32
  memset key 0 32
  let metas ← stackAlloc 16
  storeU64 metas 0 key
  storeU64 metas 8 0
  storeU64 ix 8 metas
  storeU64 ix 16 3
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

def ctrlMetasIn (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let key ← stackAlloc 32
  memset key 0 32
  let metas ← stackAlloc 16
  storeU64 metas 0 key
  storeU64 metas 8 0
  storeU64 ix 8 metas
  storeU64 ix 16 1
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- A meta key pointer with 8 of its 32 bytes inside the buffer. -/
def probeMetaKey (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let key ← stackAlloc 8
  storeU64 key 0 0
  let metas ← stackAlloc 16
  storeU64 metas 0 key
  storeU64 metas 8 0
  storeU64 ix 8 metas
  storeU64 ix 16 1
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- `infos_len = 2` over a one-info (56-byte) buffer. -/
def probeInfosLen (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  cpiFinish (← sysInvokeSignedC ix info 2 0 0)

/-- Account-info `data` on the stack (the callee may also grow it). -/
def probeInfoData (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let d ← stackAlloc 8
  storeU64 d 0 0
  storeU64 info 24 d
  storeU64 info 16 36
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- An account-info `owner` pointer with 8 of its 32 bytes inside the buffer. -/
def probeInfoOwner (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let o ← stackAlloc 8
  storeU64 o 0 0
  storeU64 info 32 o
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- One seed `sd`, one group `signers -> arr -> sd`, with the three lengths as given. -/
@[inline] def seedSetup (seedLen arrCnt : UInt64) : SolanaM Ptr := do
  let sd ← stackAlloc 8
  storeU64 sd 0 7
  let arr ← stackAlloc 16
  storeU64 arr 0 sd
  storeU64 arr 8 seedLen
  let signers ← stackAlloc 16
  storeU64 signers 0 arr
  storeU64 signers 8 arrCnt
  return signers

/-- `seeds_len = 2` over a one-group (16-byte) signer array. -/
def probeSeedsLen (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let signers ← seedSetup 8 1
  cpiFinish (← sysInvokeSignedC ix info 1 signers 2)

/-- A signer group of 3 seeds over a one-seed (16-byte) array. -/
def probeSeedArrLen (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let signers ← seedSetup 8 3
  cpiFinish (← sysInvokeSignedC ix info 1 signers 1)

/-- A 32-byte seed over an 8-byte buffer. -/
def probeSeedLen (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let signers ← seedSetup 32 1
  cpiFinish (← sysInvokeSignedC ix info 1 signers 1)

def ctrlSeedsIn (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let sd ← stackAlloc 8
  storeU64 sd 0 7
  let arr ← stackAlloc 32
  storeU64 arr 0 sd
  storeU64 arr 8 8
  storeU64 arr 16 (sd + 4)
  storeU64 arr 24 4
  let signers ← stackAlloc 16
  storeU64 signers 0 arr
  storeU64 signers 8 2
  cpiFinish (← sysInvokeSignedC ix info 1 signers 1)

/-- `data_len` read from the input. -/
def probeLenDyn (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  storeU64 ix 32 n
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- `data_len` is 36 on one path and 8 on the other. -/
def probeLenBranch (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  if n == 0 then storeU64 ix 32 36 else storeU64 ix 32 8
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- `data_len` patched by a one-byte store. -/
def probeLenNarrow (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  storeU8 ix 32 36
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- `data_len` copied in by `memcpy`. -/
def probeLenMemcpy (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let rd ← stackAlloc 8
  storeU64 rd 0 36
  memcpy (ix + 32) rd 8
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- `data_len` overwritten by `sol_get_return_data` (a write on success only). -/
def probeLenRetData (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let rd ← stackAlloc 8
  storeU64 rd 0 36
  let _ ← sysSetReturnData rd 8
  let pk ← stackAlloc 32
  let _ ← sysGetReturnData (ix + 32) 8 pk
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

@[noinline] def patchLenRetData (p : Ptr) : SolanaM Unit := do
  let pk ← stackAlloc 32
  let _ ← sysGetReturnData p 8 pk

/-- The same overwrite made by an outlined helper. -/
def probeLenRetDataHelper (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let rd ← stackAlloc 8
  storeU64 rd 0 36
  let _ ← sysSetReturnData rd 8
  patchLenRetData (ix + 32)
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

@[noinline] def setIxLen (ix : Ptr) (n : UInt64) : SolanaM Unit := do
  storeU64 ix 32 n

/-- `data_len` written by an outlined helper. -/
def probeLenByHelper (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  setIxLen ix 36
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

@[noinline] def setIxData (ix p : Ptr) : SolanaM Unit := do
  storeU64 ix 24 p

/-- The data pointer stored by an outlined helper. -/
def probeDataByHelper (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, data) ← assignSetup 8 36
  storeU64 ix 24 0
  setIxData ix data
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- The data pointer laundered through two xors. -/
def probeXorData (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, data) ← assignSetup 8 36
  storeU64 ix 24 ((data ^^^ 0x5555) ^^^ 0x5555)
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

@[noinline] def invokeIx (ix info : Ptr) : SolanaM UInt64 := do
  sysInvokeSignedC ix info 1 0 0

/-- Entry-built descriptor, `sol_invoke_signed_c` in an outlined helper: the entry (the owner
    of the buffers) walks it. -/
def probeLenViaHelper (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 36
  cpiFinish (← invokeIx ix info)

def ctrlViaHelper (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  cpiFinish (← invokeIx ix info)

/-- `owner`, an outlined call, an 8-byte `data`, program id and account info: `(data, info, pid)`
    for a helper that builds the instruction itself. -/
@[inline] def dataSetup : SolanaM (Ptr × Ptr × Ptr) := do
  let owner ← stackAlloc 32
  memset owner 0x11 32
  touchWord
  let data ← stackAlloc 8
  storeU32 data 0 1
  storeU32 data 4 0x11111111
  let pid ← stackAlloc 32
  memset pid 0 32
  let info ← stackAlloc 56
  memset info 0 56
  storeU64 info 32 owner
  return (data, info, pid)

@[noinline] def invokeData36 (data info pid : Ptr) : SolanaM UInt64 := do
  let ix ← stackAlloc 40
  memset ix 0 40
  storeU64 ix 0 pid
  storeU64 ix 24 data
  storeU64 ix 32 36
  sysInvokeSignedC ix info 1 0 0

/-- Callee-built descriptor with a constant 36-byte length over the entry's 8-byte buffer. -/
def probeLenConstHelper (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (data, info, pid) ← dataSetup
  cpiFinish (← invokeData36 data info pid)

@[noinline] def invokeData (data info pid : Ptr) (n : UInt64) : SolanaM UInt64 := do
  let ix ← stackAlloc 40
  memset ix 0 40
  storeU64 ix 0 pid
  storeU64 ix 24 data
  storeU64 ix 32 n
  sysInvokeSignedC ix info 1 0 0

/-- Callee-built descriptor, the length a parameter: the caller bounds it. -/
def probeLenParam (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (data, info, pid) ← dataSetup
  cpiFinish (← invokeData data info pid 36)

def ctrlLenParam (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (data, info, pid) ← dataSetup
  cpiFinish (← invokeData data info pid 8)

@[noinline] def invokePacked (data info pid : Ptr) (packed : UInt64) : SolanaM UInt64 := do
  let ix ← stackAlloc 40
  memset ix 0 40
  storeU64 ix 0 pid
  storeU64 ix 24 data
  storeU64 ix 32 (packed >>> 8)
  sysInvokeSignedC ix info 1 0 0

/-- The length packed into the high bits of a parameter (`(len <<< 8) ||| n`). -/
def probeLenPacked (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (data, info, pid) ← dataSetup
  cpiFinish (← invokePacked data info pid 9217)

def ctrlLenPacked (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (data, info, pid) ← dataSetup
  cpiFinish (← invokePacked data info pid 2049)

@[noinline] def invokeMul (data info pid : Ptr) (n : UInt64) : SolanaM UInt64 := do
  let ix ← stackAlloc 40
  memset ix 0 40
  storeU64 ix 0 pid
  storeU64 ix 24 data
  storeU64 ix 32 (n * 4)
  sysInvokeSignedC ix info 1 0 0

/-- A callee-computed length the caller cannot bound: an unbounded access of its buffer. -/
def probeLenComputed (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (data, info, pid) ← dataSetup
  cpiFinish (← invokeMul data info pid 9)

/-- The same helper over the input region stays accepted. -/
def ctrlLenComputedInput (input : Ptr) : SolanaM Unit := do
  let n ← loadU64 input 0
  let (_, info, pid) ← dataSetup
  cpiFinish (← invokeMul (input + 8) info pid n)

/-- The first CPI may write through `lamports`, which points into the instruction of the
    second: nothing is known about that instruction afterwards. -/
def probeCpiWriteAlias (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let info2 ← stackAlloc 56
  memset info2 0 56
  storeU64 info2 8 (ix + 24)
  let _ ← sysInvokeSignedC ix info2 1 0 0
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

/-- The same, the first CPI made by an outlined helper. -/
def probeCpiWriteAliasHelper (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let info2 ← stackAlloc 56
  memset info2 0 56
  storeU64 info2 8 (ix + 24)
  let _ ← invokeIx ix info2
  cpiFinish (← sysInvokeSignedC ix info 1 0 0)

@[noinline] def forwardIx (ix info : Ptr) : SolanaM UInt64 := do
  let r ← invokeIx ix info
  return r + 0

/-- Three levels: the entry, a forwarding helper, the invoking helper. -/
def probeLenVia2 (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 36
  cpiFinish (← forwardIx ix info)

def ctrlVia2 (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  cpiFinish (← forwardIx ix info)

@[noinline] def invokeBox (box : Ptr) : SolanaM UInt64 := do
  let ix ← loadU64 box 0
  let info ← loadU64 box 8
  sysInvokeSignedC ix info 1 0 0

/-- The helper loads the descriptor pointers from a caller-owned box. -/
def probeLenBox (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 36
  let box ← stackAlloc 16
  storeU64 box 0 ix
  storeU64 box 8 info
  cpiFinish (← invokeBox box)

def ctrlBox (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let box ← stackAlloc 16
  storeU64 box 0 ix
  storeU64 box 8 info
  cpiFinish (← invokeBox box)

@[noinline] def invokeAt (ix info : Ptr) (k : UInt64) : SolanaM UInt64 := do
  sysInvokeSignedC (ix + (k &&& 8)) info 1 0 0

/-- The helper invokes at `ix` or at `ix + 8`: there is no exact place in the entry's memory to
    walk, although the 40 bytes fit the 48-byte buffer either way. -/
def probeRootInexact (input : Ptr) : SolanaM Unit := do
  let k ← loadU64 input 0
  let (data, info, pid) ← dataSetup
  let ix ← stackAlloc 48
  memset ix 0 48
  storeU64 ix 0 pid
  storeU64 ix 24 data
  storeU64 ix 32 36
  cpiFinish (← invokeAt ix info k)

@[noinline] def invokeTwice (ix info2 info : Ptr) : SolanaM UInt64 := do
  let _ ← sysInvokeSignedC ix info2 1 0 0
  sysInvokeSignedC ix info 1 0 0

/-- Both CPIs in one helper: the first may write through `lamports` into the instruction the
    second reads. -/
def probeCpiWriteAlias2 (input : Ptr) : SolanaM Unit := do
  let _ ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let info2 ← stackAlloc 56
  memset info2 0 56
  storeU64 info2 8 (ix + 24)
  cpiFinish (← invokeTwice ix info2 info)

/-- Two-layout signer seeds (a 4-seed / 5-seed dispatcher): `sbuf` holds the tag at 0, the
    signer group at 80 and the seeds at 16 or at 96. `tagLen` is the tag seed length of the
    second layout. After the branch the seed words have no flow-sensitive fact. -/
@[inline] def seedsTwoWay (sbuf : Ptr) (sel tagLen : UInt64) : SolanaM Unit := do
  storeU64 sbuf 0 0x4142434445464748
  storeU64 sbuf 8 7
  if sel == 0 then
    let arr := sbuf + 16
    storeU64 arr 0 sbuf
    storeU64 arr 8 8
    storeU64 arr 16 (sbuf + 8)
    storeU64 arr 24 1
    storeU64 (sbuf + 80) 0 arr
    storeU64 (sbuf + 80) 8 2
  else
    let arr := sbuf + 96
    storeU64 arr 0 sbuf
    storeU64 arr 8 tagLen
    storeU64 arr 16 (sbuf + 8)
    storeU64 arr 24 8
    storeU64 arr 32 (sbuf + 8)
    storeU64 arr 40 1
    storeU64 (sbuf + 80) 0 arr
    storeU64 (sbuf + 80) 8 3

def ctrlSeedsTwoWay (input : Ptr) : SolanaM Unit := do
  let sel ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let sbuf ← stackAlloc 144
  seedsTwoWay sbuf sel 8
  cpiFinish (← sysInvokeSignedC ix info 1 (sbuf + 80) 1)

/-- One of the two layouts has a 200-byte seed over the 144-byte buffer. -/
def probeSeedsTwoWay (input : Ptr) : SolanaM Unit := do
  let sel ← loadU64 input 0
  let (ix, info, _) ← assignSetup 8 8
  let sbuf ← stackAlloc 144
  seedsTwoWay sbuf sel 200
  cpiFinish (← sysInvokeSignedC ix info 1 (sbuf + 80) 1)

/-- A seed builder shared by two outlined CPI helpers: auto-outlined first, then inlined into
    both on the retry, where its stores and lengths are visible. Its constant status word
    leaves a dead error arm in the caller that must not count as a returned stack pointer. -/
def writeSeeds3 (sbuf : Ptr) (keyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 0x41414141
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf
  storeU64 seedsArr 8  4
  storeU64 seedsArr 16 keyPtr
  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4)
  storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

@[noinline] def burnSigned (tokenProg account mint : AccountView) (amount : UInt64)
    (keyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 272
  storeU8  data 0 8
  storeU64 data 1 amount
  CPI.writeMeta metas        account 1 0
  CPI.writeMeta (metas + 16) mint    1 0
  CPI.writeAccountInfo infos        account
  CPI.writeAccountInfo (infos + 56) mint
  CPI.writeInstruction buf (AccountView.keyPtr tokenProg) metas 2 data 9
  let signersArr ← writeSeeds3 sbuf keyPtr bump
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

@[noinline] def mintSigned (tokenProg account mint : AccountView) (amount : UInt64)
    (keyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 272
  storeU8  data 0 7
  storeU64 data 1 amount
  CPI.writeMeta metas        mint    1 0
  CPI.writeMeta (metas + 16) account 1 0
  CPI.writeAccountInfo infos        mint
  CPI.writeAccountInfo (infos + 56) account
  CPI.writeInstruction buf (AccountView.keyPtr tokenProg) metas 2 data 9
  let signersArr ← writeSeeds3 sbuf keyPtr bump
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

def ctrlSeedBuilder (input : Ptr) : SolanaM Unit := do
  let amt ← loadU64 input 0
  let a := input + 16
  let b := input + 10400
  let c := input + 20800
  if amt == 0 then burnSigned c a b amt (AccountView.keyPtr a) 254
  else mintSigned c a b amt (AccountView.keyPtr a) 253

/-- The in-tree CPI helpers stay outlined and exact: signer seeds built in the caller and
    handed to the shared `cpiExecTransferChecked` are walked by the caller. -/
def ctrlTokenCpi (input : Ptr) : SolanaM Unit := do
  let amt ← loadU64 input 0
  let a := input + 16
  let b := input + 10400
  let c := input + 20800
  let d := input + 31200
  let e := input + 41600
  if amt == 0 then CPI.tokenTransferChecked e a b c d 5 6
  else CPI.tokenTransferCheckedSigned e a b c d 5 6 0x41424344 (AccountView.keyPtr a) 254

/-! ### 4. Statement hygiene: `False` / `True` behind plain definitions (Grok R45 F3)

These theorems are deliberately vacuous; the check below requires `auditNamespace` to reject
EACH of them (they live outside every audited production namespace). -/

namespace HygProbe

def Fal : Prop := False
def Tru : Prop := True

theorem hiddenFalseAnte : Fal → (1 : Nat) = 2 := fun h => False.elim h

theorem hiddenProofEx : ∃ _h : Tru, (1 : Nat) = 1 := ⟨trivial, rfl⟩

theorem hiddenTrue (n : Nat) (_h : n = 0) : Tru := trivial

/-! Grok R52 F2-F4: compound shapes, `@[irreducible]` definitions, and tautologies up to `δ`. -/

def Fal2 : Prop := Fal
def FalNot : Prop := ¬ True
def FalAnd : Prop := False ∧ False
def FalAndL : Prop := False ∧ (1 : Nat) = 1
def FalAndR : Prop := (2 : Nat) = 2 ∧ False
def FalPi : Prop := ∀ _ : Unit, False
def BadEq : Prop := (1 : Nat) = 0
def TruOr : Prop := True ∨ False
def IdP (p : Prop) : Prop := p
@[irreducible] def FalIrr : Prop := False

theorem nestedFal : Fal2 → (1 : Nat) = 2 := fun h => False.elim h
theorem notTrueAnte : FalNot → (1 : Nat) = 2 := fun h => False.elim (h trivial)
theorem andFalseAnte : FalAnd → (1 : Nat) = 2 := fun h => False.elim h.1
theorem andFalseLAnte : FalAndL → (1 : Nat) = 2 := fun h => False.elim h.1
theorem andFalseRAnte : FalAndR → (1 : Nat) = 2 := fun h => False.elim h.2
theorem piFalseAnte : FalPi → (1 : Nat) = 2 := fun h => False.elim (h ())
theorem badEqAnte : BadEq → (2 : Nat) = 3 := by
  intro h
  unfold BadEq at h
  exact absurd h (by decide)
theorem truOrConcl (n : Nat) (_h : n = 0) : TruOr := Or.inl trivial
theorem idPtoP (p : Prop) : IdP p → p := fun h => h
theorem pToIdP (p : Prop) : p → IdP p := fun h => h
theorem iffRefl (p : Prop) : p ↔ p := Iff.rfl
theorem idIff (p : Prop) : IdP p ↔ p := Iff.rfl
theorem iffId (p : Prop) : p ↔ IdP p := Iff.rfl
theorem irrAnte : FalIrr → (1 : Nat) = 2 := by
  intro h
  unfold FalIrr at h
  exact False.elim h

end HygProbe

namespace HygCtrl

/-- A negation phrased through a `def` (`… → Fal`) is NOT vacuous. -/
theorem negViaDef : (1 : Nat) = 0 → HygProbe.Fal := fun h => absurd h (by decide)

/-- A genuine open precondition. -/
theorem realPin (n : Nat) (h : n = 0) : n + 1 = 1 := by omega

/-- A negated OPEN hypothesis is a real precondition (`∀ _, False`-style only when closed). -/
theorem negHyp (n : Nat) (h : ¬ n = 0) : n ≥ 1 := by omega

/-- Base-case lemma of a predicate at a degenerate argument (only CLOSED parts are unfolded). -/
def Avoids (n : Nat) (W : Nat → Prop) : Prop := ∀ i, i < n → W i → False

theorem avoidsNone (n : Nat) : Avoids n (fun _ => False) := fun _ _ h => h

/-- Definitional elimination lemma (`P → P` up to `δ` is only flagged for a bare variable). -/
def Wrapped (n : Nat) : Prop := n = 0 ∨ n = 1

theorem wrapped_elim (n : Nat) (h : Wrapped n) : n = 0 ∨ n = 1 := h

end HygCtrl

/-! ### Build-time checks -/

section Checks
open Lean Elab Command LeanSVM.Compiler LeanSVM.Compiler.ProgramRefinement
  LeanSVM.Compiler.CompileProofs

private def inputBase : UInt64 := 0x400000000

private def inputMem (inBuf : ByteArray) : UInt64 → UInt8 := fun a =>
  if inputBase ≤ a && a.toNat < inputBase.toNat + inBuf.size then
    inBuf.get! (a.toNat - inputBase.toNat)
  else 0

private def u64le (x : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (x >>> (8 * i).toUInt64).toUInt8

private def mkInput (a b : UInt64) : ByteArray := ByteArray.mk (u64le a ++ u64le b).toArray

private def leanRc (fn : Ptr → SolanaM Unit) (inBuf : ByteArray) : UInt64 :=
  (SolanaM.runEntry (fn inputBase) { SvmState.empty with mem := inputMem inBuf }).1

private def irRc (res : CertifiedCompileResult) (inBuf : ByteArray) : Option UInt64 :=
  let s0 : SvmState := { SvmState.empty with mem := inputMem inBuf }
  match evalIRProg res.optProg solanaSyscallSem 100000 inputBase (inputMem inBuf) 0x200001000 0 s0.toMeta with
  | .halted rv _ _ => some rv
  | .stuck => none

private def grid : List ByteArray :=
  [mkInput 0 0, mkInput 1 0, mkInput 0 5, mkInput 1 5, mkInput 2 1, mkInput 3 3, mkInput 7 2,
   mkInput 42 0, mkInput 998 1, mkInput 999 0]

private def mentions (msg frag : String) : Bool := (msg.splitOn frag).length > 1

/-- The entrypoint must be rejected with an error mentioning `frag`. -/
private def expectReject (env : Environment) (nm : Name) (frag : String) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .ok _ => throwError s!"lean-svm#48 REGRESSION: `{nm}` passed --certify but must be rejected ({frag})"
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#48 REGRESSION: `{nm}` rejected for an unexpected reason (want `{frag}`): {e}"

/-- The entrypoint must certify and agree with `SolanaM.runEntry` on every grid input. -/
private def expectExact (env : Environment) (nm : Name) (fn : Ptr → SolanaM Unit)
    (grid : List ByteArray := grid) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .error e => throwError s!"lean-svm#48 REGRESSION: `{nm}` must compile, got: {e}"
  | .ok res =>
    for inBuf in grid do
      let want := leanRc fn inBuf
      match irRc res inBuf with
      | some got =>
        unless got == want do
          throwError s!"lean-svm#48 REGRESSION: `{nm}` sBPF IR returned {got} but SolanaM.runEntry returned {want}"
      | none => throwError s!"lean-svm#48 REGRESSION: `{nm}` sBPF IR got stuck (SolanaM.runEntry returned {want})"

/-- Either rejected with `frag` OR exact (fail-closed or correct, never silently wrong). -/
private def expectExactOrReject (env : Environment) (nm : Name) (fn : Ptr → SolanaM Unit)
    (frag : String) : CommandElabM Unit := do
  match compileEntrypointCertified env nm with
  | .error e =>
    unless mentions e frag do
      throwError s!"lean-svm#48 REGRESSION: `{nm}` rejected for an unexpected reason (want `{frag}`): {e}"
  | .ok _ => expectExact env nm fn

run_cmd do
  let env ← getEnv
  -- 1. Tail-call hijack: exact semantics or a clean recursion rejection.
  expectExactOrReject env ``probeRecScalarHijack probeRecScalarHijack "recursive call to"
  expectExactOrReject env ``probeGuardHijack probeGuardHijack "recursive call to"
  -- 2. Stack-frame escape guard (A)-(D).
  expectReject env ``probeStackLeak "stackAlloc-derived pointer"
  expectExactOrReject env ``probeAutoLeakMemcpy probeAutoLeakMemcpy "stackAlloc-derived pointer"
  expectExactOrReject env ``probeUnitOutPtrLeak probeUnitOutPtrLeak "stackAlloc-derived pointer"
  expectReject env ``probeNoinlineUnitOutPtrLeak "stackAlloc-derived pointer"
  expectReject env ``probeMutStackEscape "stackAlloc-derived pointer"
  -- (E) Neighbour-allocation laundering (contiguous stack allocations).
  expectReject env ``probeAdjLeak "stackAlloc-derived pointer"
  expectReject env ``probeDynAdjLeak "stackAlloc-derived pointer"
  expectReject env ``probeCpyAdjLeak "stackAlloc-derived pointer"
  expectExactOrReject env ``probeAutoAdjLeak probeAutoAdjLeak "stackAlloc-derived pointer"
  -- 3. Trapping-syscall `.err` recovery must fail closed (directly and through a helper).
  expectReject env ``probeSysShaCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeSysGetClockCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeSysMemcpyCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeHelperCatch "unsupported recovery from a hardware syscall error"
  expectReject env ``probeArgCatch "unsupported recovery from a hardware syscall error"
  -- Grok R45 F1: dynamic-offset cross-frame store of a frame pointer (direct and relayed).
  expectReject env ``probeCrossFrame "stackAlloc-derived pointer"
  expectReject env ``probeCrossRelay "stackAlloc-derived pointer"
  expectExactOrReject env ``probeAutoCrossFrame probeAutoCrossFrame "stackAlloc-derived pointer"
  -- Grok R45 F2: `.err` laundered through identity / wrapping helpers.
  expectReject env ``probeLaunder "unsupported recovery from a hardware syscall error"
  expectReject env ``probeLaunderInline "unsupported recovery from a hardware syscall error"
  expectReject env ``probeLaunderBox "unsupported recovery from a hardware syscall error"
  expectReject env ``probeLaunderDeep "unsupported recovery from a hardware syscall error"
  expectReject env ``probeOkPayloadBox "unsupported recovery from a hardware syscall error"
  expectReject env ``probeOkPayloadNested "unsupported recovery from a hardware syscall error"
  -- Grok R52 `Cx65`: scalar loads/stores/`storeImm`/syscall buffers at dynamic or out-of-buffer
  -- stack offsets (direct and relayed), and an unbounded stack index.
  for nm in [``probeCursorClobber, ``probeCursorReg, ``probeFrameClobber, ``probeFrameRead,
      ``probeScalarRelay, ``probeMemsetClobber, ``probeMemcpyRead, ``probeStaticAbove,
      ``probeUnboundedStackIdx, ``probeBranchLayout, ``probeAcrossCall, ``probeEntryBufPoke,
      ``probeHelperBufPoke, ``probeReachLeak, ``probeDescHash, ``probeDeadRead,
      ``probeDeadStore, ``probeFarHi] do
    expectReject env nm "stackAlloc-derived pointer"
  expectExactOrReject env ``probeDeadReadKnownOff probeDeadReadKnownOff "stackAlloc-derived pointer"
  let gridOff := [mkInput 8 0, mkInput 16 0, mkInput 24 0, mkInput 16 1, mkInput 24 1, mkInput 4096 0]
  let gridR66 := grid ++ gridOff
  -- An unbounded entry offset is rejected with or without outlined calls: branch-shared slots
  -- make a call-free frame differ from `SolanaM` too (`probeBranchDynEntry`).
  for nm in [``probeDeadReadAutoInline, ``probeBranchDynEntry] do
    expectReject env nm "not provably inside its stackAlloc buffer"
  expectExact env ``ctrlDeadReadGuarded ctrlDeadReadGuarded gridR66
  -- Grok R66 N1-N3: reloaded / parameter-derived stack pointers and descriptor slices.
  for nm in [``probeEntryReload, ``probeSplitReload, ``probeBytesReload, ``probeBoxLoad,
      ``probeBoxStore, ``probeParamLoad, ``probeInputReload, ``probeMemcpyReload,
      ``probeRetDataReload, ``probeHelperReload, ``probeIndirectPark, ``probePartialOverwrite,
      ``probeOwnReload, ``probeRelayCtx, ``probeEntryMemcpy, ``probeCpyBoxLen, ``probeParamHash,
      ``probeBoxHash, ``probeKeccakBox, ``probeBlakeBox, ``probeEntryHash, ``probeHashLenConst,
      ``probeHashLenDyn, ``probePdaParam, ``probeCpiMeta, ``probeCpiSeed] do
    expectReject env nm "stackAlloc-derived pointer"
  expectReject env ``probeEntryReloadAuto "not provably inside its stackAlloc buffer"
  expectExact env ``ctrlPhiRead ctrlPhiRead
  expectExact env ``ctrlEntryReloadGuarded ctrlEntryReloadGuarded gridR66
  match compileEntrypointCertified env ``ctrlPhiRead with
  | .ok res =>
    unless res.helperCount ≥ 1 do
      throwError "lean-svm#53 REGRESSION: the callee of `ctrlPhiRead` was not outlined"
  | .error e => throwError s!"lean-svm#53 REGRESSION: `ctrlPhiRead`: {e}"
  expectExact env ``ctrlReloadInBounds ctrlReloadInBounds gridR66
  expectExact env ``ctrlCtxStruct ctrlCtxStruct gridR66
  expectExact env ``ctrlHashBox ctrlHashBox gridR66
  for nm in [``ctrlReloadInBounds, ``ctrlCtxStruct, ``ctrlHashBox] do
    match compileEntrypointCertified env nm with
    | .ok res =>
      unless res.helperCount ≥ 1 do throwError s!"Grok R66 REGRESSION: `{nm}`'s helper was not outlined"
    | .error e => throwError s!"Grok R66 REGRESSION: `{nm}`: {e}"
  -- Fresh-stack zeros: uninitialized reads in reused outlined frames are exact.
  expectExact env ``probeReadUninit probeReadUninit
  expectExact env ``probeUninitViaCallee probeUninitViaCallee
  expectExact env ``probeUninitBelow probeUninitBelow
  expectExact env ``probeUninitMemcpy probeUninitMemcpy
  expectExact env ``probeUninitHash probeUninitHash
  expectExact env ``ctrlWrittenByCallee ctrlWrittenByCallee
  expectExact env ``ctrlGuardedLen ctrlGuardedLen
  expectExact env ``ctrlAccountIdx ctrlAccountIdx
  expectExact env ``ctrlGuardedFill ctrlGuardedFill
  expectExact env ``ctrlReachSafe ctrlReachSafe
  for nm in [``ctrlGuardedLen, ``ctrlAccountIdx, ``probeReadUninit, ``ctrlGuardedFill, ``ctrlReachSafe] do
    match compileEntrypointCertified env nm with
    | .ok res =>
      unless res.helperCount ≥ 1 do throwError s!"Grok R52 REGRESSION: `{nm}`'s helper was not outlined"
    | .error e => throwError s!"Grok R52 REGRESSION: `{nm}`: {e}"
  -- Positive controls.
  expectExact env ``ctrlLoopNonTailHelper ctrlLoopNonTailHelper
  expectExact env ``ctrlFrameLocalDescriptor ctrlFrameLocalDescriptor
  expectExact env ``ctrlScalarOutPtr ctrlScalarOutPtr
  expectExact env ``ctrlStdSysBind ctrlStdSysBind
  expectExact env ``ctrlDynIndexArray ctrlDynIndexArray
  expectExact env ``ctrlLaunderPropagate ctrlLaunderPropagate
  expectExact env ``ctrlRecoverAfterSys ctrlRecoverAfterSys
  match compileEntrypointCertified env ``ctrlRunEntry with
  | .error e => throwError s!"lean-svm#48 REGRESSION: `ctrlRunEntry` must compile, got: {e}"
  | .ok res =>
    for inBuf in grid do
      let want := (ctrlRunEntry inputBase { SvmState.empty with mem := inputMem inBuf }).1
      unless irRc res inBuf == some want do
        throwError s!"lean-svm#48 REGRESSION: `ctrlRunEntry` IR result {irRc res inBuf} ≠ runEntry {want}"
  -- The `@[noinline]` frame-local descriptor helper must actually stay outlined.
  match compileEntrypointCertified env ``ctrlFrameLocalDescriptor with
  | .ok res =>
    unless res.helperCount ≥ 1 do
      throwError "lean-svm#48 REGRESSION: `frameLocalDescriptorHash` (@[noinline]) was not outlined"
  | .error e => throwError s!"lean-svm#48 REGRESSION: `ctrlFrameLocalDescriptor`: {e}"
  match compileEntrypointCertified env ``ctrlDynIndexArray with
  | .ok res =>
    unless res.helperCount ≥ 1 do
      throwError "Grok R45 F1 REGRESSION: `dynIndexArray` (@[noinline]) was not outlined"
  | .error e => throwError s!"Grok R45 F1 REGRESSION: `ctrlDynIndexArray`: {e}"
  -- (K) Stack-reloaded pointers in a call-free entrypoint (Qwen4 Cluster C hunt): mandatory rejects.
  for nm in [``reloadOob64, ``storeReloadAltOob, ``probeBranchStoreReload, ``probeSel9Reload,
      ``probeDynOffReload, ``probeSlotCopyReload, ``probeHalvesReload, ``probeLoopReload] do
    expectReject env nm "not provably inside its stackAlloc buffer"
  expectExact env ``ctrlAltReloadOk ctrlAltReloadOk
  -- (L) Grok R106: `sol_invoke_signed_c` descriptor lengths. Mandatory rejects, by the walk...
  for nm in [``probeAssignLen, ``probeMetasLen, ``probeMetaKey, ``probeInfoData, ``probeInfoOwner,
      ``probeSeedArrLen, ``probeSeedLen, ``probeLenDyn, ``probeLenBranch, ``probeLenNarrow,
      ``probeLenMemcpy, ``probeLenRetData, ``probeLenRetDataHelper, ``probeLenByHelper,
      ``probeDataByHelper, ``probeLenViaHelper, ``probeCpiWriteAlias, ``probeCpiWriteAliasHelper,
      ``probeSeedsTwoWay, ``probeLenVia2, ``probeLenBox, ``probeCpiWriteAlias2] do
    expectReject env nm "inside a `sol_invoke_signed_c` descriptor"
  -- ... by the top-level buffer check, by the callee's access relayed to the entry, and by the
  -- lost fact of the laundered pointer.
  for nm in [``probeInfosLen, ``probeSeedsLen] do
    expectReject env nm "stackAlloc-derived pointer to `sol_invoke_signed_c`"
  for nm in [``probeLenConstHelper, ``probeLenParam, ``probeLenPacked, ``probeLenComputed,
      ``probeRootInexact] do
    expectReject env nm "may access memory outside its stackAlloc buffer"
  expectReject env ``probeXorData "not provably inside its stackAlloc buffer"
  -- In-bounds descriptors certify, agree with `SolanaM`, and keep their helpers outlined.
  for (nm, fn, minHelpers) in
      [(``ctrlAssignIn, ctrlAssignIn, 1), (``ctrlAssignFit, ctrlAssignFit, 1),
       (``ctrlMetasIn, ctrlMetasIn, 1), (``ctrlSeedsIn, ctrlSeedsIn, 1),
       (``ctrlSeedsTwoWay, ctrlSeedsTwoWay, 1), (``ctrlViaHelper, ctrlViaHelper, 2),
       (``ctrlLenParam, ctrlLenParam, 2), (``ctrlLenPacked, ctrlLenPacked, 2),
       (``ctrlLenComputedInput, ctrlLenComputedInput, 2), (``ctrlSeedBuilder, ctrlSeedBuilder, 3),
       (``ctrlTokenCpi, ctrlTokenCpi, 2), (``ctrlVia2, ctrlVia2, 3), (``ctrlBox, ctrlBox, 2)] do
    expectExact env nm fn
    match compileEntrypointCertified env nm with
    | .ok res =>
      unless res.helperCount ≥ minHelpers do
        throwError s!"Grok R106 REGRESSION: `{nm}` has {res.helperCount} helpers, want {minHelpers}"
    | .error e => throwError s!"Grok R106 REGRESSION: `{nm}`: {e}"

-- Grok R45 F3 / R52 F2-F4: the audit must reject EVERY `HygProbe` theorem (for the expected
-- reason) and accept the `HygCtrl` theorems.
run_cmd liftTermElabM do
  let msg ← try
      LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue48Regression.HygProbe."
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  let some msg := msg
    | throwError "Grok R45 F3 REGRESSION: Hygiene accepted the `HygProbe` vacuous theorems"
  for (thm, why) in [("hiddenFalseAnte", "`False` antecedent"), ("hiddenProofEx", "UNUSED existential"),
      ("hiddenTrue", "conclusion is `True`"), ("nestedFal", "`False` antecedent"),
      ("notTrueAnte", "is trivially false"), ("andFalseAnte", "is trivially false"),
      ("andFalseLAnte", "is trivially false"), ("andFalseRAnte", "is trivially false"),
      ("piFalseAnte", "is trivially false"), ("badEqAnte", "is trivially false"),
      ("truOrConcl", "is trivially true"), ("idPtoP", "`P → P`"), ("pToIdP", "`P → P`"),
      ("idIff", "is trivially true"), ("iffId", "is trivially true"),
      ("iffRefl", "is trivially true"), ("irrAnte", "`False` antecedent")] do
    unless (msg.splitOn "\n").any (fun l => mentions l s!"HygProbe.{thm}: " && mentions l why) do
      throwError s!"Grok R45 F3 REGRESSION: Hygiene did not flag `HygProbe.{thm}` ({why}):\n{msg}"
  LeanSVM.Verify.Hygiene.auditNamespace "Examples.Issue48Regression.HygCtrl."

end Checks

end Examples.Issue48Regression

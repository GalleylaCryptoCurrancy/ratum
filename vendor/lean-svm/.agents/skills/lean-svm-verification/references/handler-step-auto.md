## §36. Branching handler proofs with HandlerStepAuto

Unfold the handler at its successful execution hypothesis. Choose how far to follow it.

| Tactic | What it consumes |
|---|---|
| `svm_step_one run` | One recognized action. |
| `svm_peel_body run` | Straight-line actions, including guards with a failing arm. |
| `svm_peel_branches run` | The straight-line prefix and every surviving arm of a conditional or pattern match. |
| `svm_peel_loop run` | The same branches, plus the wire parser, header check and bounded array scans. |

All four accept `using room` and `with writes`, in that order. A boundary leaves the residual
execution under the name `run`. At a return, `hpost` identifies the final state and `hret`
identifies the returned value when informative. A word return also gives `hretNat` with the
natural-number result of the checked operations along this arm.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify HandlerStepAuto MathSpecs AccountFrameAuto

example (p delta result : UInt64) (s post : SvmState) (room : StackRoom s 32)
    (run : (do
      let old ← loadU64 p 0
      SolanaM.require (delta != 0) Err.invalidArgument
      let total ← checkedAdd64 old delta
      storeU64 p 0 total
      pure total) s = .ok result post) :
    delta ≠ 0 ∧ result.toNat = (s.readU64 (p + 0)).toNat + delta.toNat ∧
    StackRoom post 32 ∧ MemStackOr s post (SymExec.WSpan (p + 0) 8) := by
  svm_peel_body run using room with writes
  exact ⟨hreq, hretNat, hroom, hmem⟩
```

### Branches

An `if` or dependent `if` gives each surviving goal its own `hbranch`. A `match` uses
Lean's pattern splitter, including literal and catch-all `UInt8` arms and payloads of `Option.some`.
A branch can itself be the action bound by `←`. Each arm continues through the common suffix.
Successful execution rules out a failing arm. An opaque action or CPI leaves its execution available.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify HandlerStepAuto MathSpecs

example {credit : Bool} {a b r : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (run : (do
      let v ← if credit then checkedAdd64Err a b else checkedSub64Err a b
      checkedMul64 v b) s = .ok r t) :
    r.toNat = (if credit then a.toNat + b.toNat else a.toNat - b.toNat) * b.toNat ∧ StackRoom t 8 := by
  svm_peel_branches run using room
  all_goals
    exact ⟨by simpa only [hbranch, Bool.false_eq_true, ↓reduceIte] using hretNat, hroom⟩
```

### Bounded array scans

`svm_peel_loop` applies one success theorem per scan. The layout capacity can be symbolic.
For the default rules, instance search proves `SvmPeel.PureOp` for the callback at every argument.
Generated field getters, guards, loads and binds have these instances. The scan preserves the
whole state and the current stack budget.

| Operation | Evidence |
|---|---|
| `arrayForAll` | `hall i hi` is the successful callback on element `i` in the input state. |
| `arrayFindFirst` | `hfind` bounds the index, `hfind_1` gives the hit in range, `hfind_2` gives every skipped miss. |
| `arrayFold` | The continuation receives `natFold` of the callback's `foldValue` on the input state. |

A first index equal to capacity therefore gives misses at every element. A zero-capacity fold returns its initial value.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify HandlerStepAuto TypedArrayAuto MathSpecs

example {L : ArrayLayout} {p idx : UInt64} {s t : SvmState}
    (pred : UInt64 → Ptr → SolanaM Bool) [∀ i ptr, SvmPeel.PureOp (pred i ptr)]
    (room : StackRoom s 8)
    (run : (do
      let i ← arrayFindFirst L p pred
      if i.toNat = L.cap then SolanaM.fail Err.invalidArgument
      storeU64 p 0 i
      pure i) s = .ok idx t) :
    idx.toNat < L.cap ∧ pred idx (L.elemPtr p idx.toNat) s = .ok true s ∧
    t = s.writeU64 (p + 0) idx ∧ StackRoom t 8 := by
  svm_peel_loop run using room
  rw [hret]
  have hit : _ < L.cap := Nat.lt_of_le_of_ne hfind hguard
  exact ⟨hit, hfind_1 hit, hpost.trans hst, hroom⟩
```

For callbacks that write or allocate scratch space, specialize `step_arrayFold_framed`
with an invariant and a per-element `StepFrame`. The fold yields the final invariant and
charges at most `L.cap * cost`. For a `StructArrayLens`, `step_arrayForAll_lens` transports each
checked record predicate to the original array using layout validity and the callback's stack-only frame.
Register the specialization on the handler's helper with `@[svm_step_spec]` to use it during peeling.

A wire prefix of `HandlerWireAuto.parseAccounts T ACC_MEM_LO` at `tx.pre` uses `tx.Bounds`
and exposes `hparsed : HandlerWireAuto.Parsed tx T views tx.pre`. The loop peeler also consumes
`ConstructiveChainAuto.checkHeader` and keeps the owner, length, magic, writable and signer facts.
`HandlerStepAuto.SelfTest.scanUpdate_spec` checks the whole parser, header, scan, branching
arithmetic and store proof against a 1,500-heartbeat build gate. It used 429 heartbeats on the pinned toolchain.

### Facts and frames

| Action in this SDK | Evidence after peeling |
|---|---|
| `SolanaM.require` on a Boolean, `UInt8` or `UInt64` equality, or a decided proposition | `hreq` gives the guard. |
| `requireKeyEq`, typed pubkey guards | `hkey` gives the checked key equality or inequality. |
| `unless p do fail e`, one-armed `if p then fail e` | `hguard` gives `p` or `¬p`. |
| `loadU8/U16/U32/U64`, `ConstructiveAuto.loadI64`, `loadPubkeyAt` | The continuation receives the exact read. |
| `AccountView.lamports`, `AccountView.dataLen` | The continuation receives the corresponding header word. |
| `loadPubkeyAt a ABI.accKeyOffset` and `loadPubkeyAt a ABI.accOwnerOffset` | Reads the account key or owner. |
| `S.get_f` | Substitutes `(S.read s base).f`. |
| Scalar stores, `StructUpdateAuto.storeI64`, `storePubkeyAt` | Exact state equation and wrap-aware byte footprint. |
| `S.set_f` | Also produces `hupdate` with the record update when `SpanValid base S.size` is available. |
| `checkedAdd64`, `checkedSub64`, `checkedMul64` and typed error wrappers | Bound, natural result, machine value. |
| `HandlerStepAuto.checkedDiv64` | Nonzero divisor and exact natural quotient. |
| `mulDivFloor64`, `mulDivCeil64`, underlying `Math` operations | Positive divisor, quotient and 8-byte stack budget. |
| `satAdd64`, `satSub64` in consumed expressions | `hsat` gives capped addition or truncated subtraction. |
| `memset`, `memcpy`, `sysMemset`, `sysMemcpy` | `hbytes` gives `ByteEffect`, including conditional byte readback. |
| `stackAlloc`, `getClockSlot` | Aligned allocation or current slot, intermediate state and stack cost. |

The checked add, subtract, multiply, divide and floor/ceiling rules live in the
`svm_step_spec` index. Each keeps its original machine-word fact and its exact natural
equation. Composed expressions additionally get `hnat` when a previous operation rewrites an operand.
The exact natural result has a bound below `2 ^ 64`, available as the operation's own bound
or as `hbound`. Saturating addition and subtraction are pure word expressions. Their equations apply
to arguments of consumed actions and to returned values, including values introduced by a `let`.

`svm_step_one run` consumes one action. Use `with writes` on successive calls to extend
the same `AccountFrameAuto.StepFrame`. A supplied accumulator must end at the current state.
The default accumulator is `hframe`. Reads and guards carry the state forward at zero cost.
Stores contribute `SymExec.WSpan`, which accounts for address wraparound. The frame
for a prefix ends immediately before the residual action.

The tactic finds a local `StackRoom` or accepts `using room`. For budget `n` and step cost
`k`, the next state has room `n - k`. With room at the start of the frame, `hmem` gives
the corresponding `MemStackOr`. Stack-sensitive primitives need a lower bound on the current
pointer. For example, the floor and ceiling rules need 8 bytes, and the clock rule needs
a pointer of at least 41 for its 40-byte scratch buffer. An unproved bound becomes a side goal.

### Register a project helper

Attach `@[svm_step_spec]` to a theorem whose last premise is a successful bind.
Use an arbitrary continuation and end the conclusion with its execution at the original result
and final state. Intermediate witnesses go in leading existentials and facts in right-associated
conjunctions. For a state change, include a `StepFrame` from the input to the continuation state.
Lean's local and scoped attributes can restrict a rule to a section or namespace.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify HandlerStepAuto

namespace Checks

def checkLimit (amount limit : UInt64) : SolanaM Unit :=
  SolanaM.require (amount ≤ limit) Err.invalidArgument

@[svm_step_spec] theorem step_checkLimit {amount limit : UInt64} {s t : SvmState}
    {α : Type} {r : α} {k : Unit → SolanaM α}
    (run : (checkLimit amount limit >>= k) s = .ok r t) :
    amount ≤ limit ∧ k () s = .ok r t := by
  obtain ⟨ok, next⟩ := SymExec.step_require run
  exact ⟨of_decide_eq_true ok, next⟩

example {amount limit : UInt64} {s t : SvmState} {tail : SolanaM Unit}
    (run : (do
      checkLimit amount limit
      tail) s = .ok () t) :
    amount ≤ limit ∧ tail s = .ok () t := by
  svm_step_one run
  exact ⟨hstep, run⟩

end Checks

#check @HandlerStepAuto.step_guard
#check @HandlerStepAuto.step_get
#check @HandlerStepAuto.step_checkedDiv64
#check @HandlerStepAuto.step_memcpy
#check @HandlerStepAuto.remainingRoom
#check @AccountFrameAuto.StepFrame.to_memStackOr
#check @HandlerStepAuto.step_arrayFold_framed
#check @HandlerStepAuto.step_arrayForAll_lens
#check @HandlerStepAuto.SelfTest.scanUpdate_spec
```

The existing 15-action benchmark used 247 heartbeats for the arithmetic result, both record updates,
remaining stack room and the two-field footprint. Its 2,500-heartbeat gate covers the entire proof script.

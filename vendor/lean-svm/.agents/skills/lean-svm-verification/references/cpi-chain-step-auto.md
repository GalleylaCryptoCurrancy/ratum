# §40. Commit a signed CPI and preserve a joint Chain invariant

Use `compose_caller_callee_step` when a caller updates its own accounts around a signed invocation of another
program. It follows the real pre-step, CPI and continuation through one outer transaction commit. Its readback
covers every canonical writable slot, including accounts owned by the callee. Each code block compiles on its own.

## Specify the callee once

A `CalleeContract` names the program key, the authority key, the signer meta index, and the dirty meta indices.
For example, a market may be transaction slot 4, forwarded info 2, and instruction meta 0. Put **0** in
`dirtyMetas`. The bridge uses `cpiMetaInfo` to resolve that meta by key. A `SlotBinding` relates the resolved
info's key pointer and original length to canonical transaction slot 4. Extra or reordered infos are supported.

`Admitted` pins the caller and callee program IDs and checks the resolved authority. The meta must request a
signature. Its caller info has the signer bit clear, so successful privilege validation supplies a checked PDA
derivation under the caller's program ID. No global seed uniqueness assumption is needed.

`Post` describes the handler's **proposal**. `Effect` also confines accepted, changed bytes above the stack
to the declared dirty slots, including headers and realloc space. An existing proposal contract can use
`of_write_windows` when all writable windows lie in those slots. A verified callee can also establish a
smaller footprint by proving that it preserves bytes in an otherwise writable account.

`ChainInterpretation` supplies the persistent and wire observations and a transition on those values. For a
published market level, the output pair can be the requested level and the level in the proposal. The persistent
pair reads the caller's journal and the callee's market. The callee proof relates the two wire values.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiChainStepAuto

#check CalleeContract.of_write_windows
#check CalleeContract.EntrySpec
#check contract_of_entry
#check CalleeChainLaw.ofEntry
#check CalleeFaithfulWitness.exercise

example {C : CalleeContract} {caller : Pubkey} {entry : SolanaM UInt64}
    (view : ChainInterpretation C Nat Nat) (spec : C.EntrySpec caller entry)
    (fb : VerifyCpiHandler) (w : CalleeFaithfulWitness C caller entry) :
    let next := commitCpiCalleeWritable w.mem w.inv w.finish
    calleeLinkedCpiHandler C.programId entry fb w.mem w.inv = (0, next) ∧
      view.transition (view.input w.mem w.inv) (view.output w.mem next w.inv) := by
  obtain ⟨ok, _, step⟩ := w.exercise (CalleeChainLaw.ofEntry view spec fb)
  exact ⟨ok, step⟩
```

Prove `EntrySpec` for all admitted, successfully marshaled runs of the concrete entry. The proof receives its
actual execution and `ValidSerializedInput`. A `CalleeFaithfulWitness` exercises the law on one admitted input
with successful key and privilege checks, marshaling, entry return code zero, and a passing illegal-debit check.
The linked-handler adapter uses `calleeLinkedCpiHandler`, the SDK's memory-only model. The composition theorem
also accepts a contract proved for a handler that supplies transaction sysvars.

## Compose the transaction

1. Factor the caller through `callerEntry pre request post`. The result of `pre` can carry parsed views,
   seed buffers and instruction fields into both later phases. Use `callerEntry_ok_iff` on a successful run.
2. Supply the caller's two `StepFrame` proofs in canonical transaction indices, plus the call's stack layout.
   `SignedInvoke.Bindings` identifies the forwarded views, their keys and privileges, the target, and the signer.
   Derive the payload precondition from the marshaled wire. Use `CpiInvokeSpec.lookup` for reordered infos.
3. Supply the dirty-meta to slot mapping and cover every absent writable key. `commitTx` materializes these
   accounts even if the caller writes no bytes. With `CoversNew`, every clean key has exact database equality,
   including absence. Dirty lists can overlap across phases. Their concatenation represents the union.
4. Relate the initial persistent observation to the wire input. Relate the committed observation to the wire
   output using the successful syscall's bytewise `writeback`, the caller's continuation and `CommittedAccounts`.
   A proposal byte reaches the caller through the runtime write filter. After a realloc, bound a byte read by the
   final serialized length. Prove invariant closure from the resulting relation and account observations.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiChainStepAuto

#check callerEntry_ok_iff
#check SignedInvoke.admitted
#check compose_caller_callee_step
#check ComposedTxStep.memStackOr
#check ComposedTxStep.wire
#check ComposedTxStep.executeDefault

example {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    {b : TxSlotBundle c ms sg ix pid n} {h : VerifyCpiHandler} {entry : SvmProgram} {dirty : List Nat}
    {budget : Nat} {s : SvmState} {rel : Chain → Chain → Prop} {inv : Chain → Prop}
    (step : ComposedTxStep b h entry dirty budget s c' rel inv) (j m : Fin n)
    (journal : TxCommitFrame.WritableSlot b j) (market : TxCommitFrame.WritableSlot b m)
    (pk : Pubkey) (clean : TxCommitAuto.CleanKey b dirty pk) (start : inv c) :
    c'.accts (b.key j) = some (readChainAcctFromSlot s (b.key j) (b.slotPtr j.val) (b.acct j).executable) ∧
    c'.accts (b.key m) = some (readChainAcctFromSlot s (b.key m) (b.slotPtr m.val) (b.acct m).executable) ∧
    c'.accts pk = c.accts pk ∧ inv c' :=
  ⟨step.accounts.readback j journal, step.accounts.readback m market, step.accounts.unchanged pk clean,
    step.invariant start⟩
```

`step.executed` identifies the result of `executeChainTxnWithCpi`. For the default handler, `executeDefault`
identifies the result of `executeChainTxn`. `step.wire` produces a `TxCommitAuto.ChainWireEnv` for the
handler-installed entry. The full-slot readback uses the post-state owner, lamports and length, and the original
executable flag. `step.accounts.byte` specializes it to a data byte.

This application keeps an existing invariant on a pair of clean accounts while a CPI acts on another market.
The entry equations, frames, and representation lemmas are the facts a handler proof supplies. The final four
lines derive the invariant at the actual transaction result.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiChainStepAuto LeanSVM.Verify.AccountFrameAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.TxCommitAuto

section
variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
  {b : TxSlotBundle c ms sg ix pid n} {C : CalleeContract} {h : VerifyCpiHandler} {α β γ : Type}
  {pre : Ptr → SolanaM γ} {req : γ → SignedInvoke} {post : γ → SolanaM Unit} {a : γ}
  {s t f : SvmState} {left middle right : List Nat} {k l : Nat}

example (law : CalleeChainLaw C pid h α β)
    (before : pre ACC_MEM_LO (b.sPreCpi h) = .ok a s) (call : (req a).run s = .ok () t)
    (after : post a t = .ok () f) (first : StepFrame (b.inDirtySlots left) k (b.sPreCpi h) s)
    (last : StepFrame (b.inDirtySlots right) l t f) (installed : s.cpiHandler = h)
    (layout : (req a).Layout s) (site : (req a).Bindings C b s)
    (slots : ∀ u, (req a).Wire s u → SlotBinding b C middle u.mem (((req a).call s).inv u))
    (covers : CoversNew b (left ++ middle ++ right))
    (input : ∀ u, (req a).Wire s u → law.before c = law.input u.mem (((req a).call s).inv u))
    (output : ∀ u, (req a).Wire s u → SignedCpiCallSpec ((req a).call s) u t →
      C.Post u.mem (proposal ((req a).call s) u) (((req a).call s).inv u) →
      CommittedAccounts b (left ++ middle ++ right) f (commitTx c ms sg f) →
      law.after (commitTx c ms sg f) = law.output u.mem (proposal ((req a).call s) u) (((req a).call s).inv u))
    (p q : Pubkey) (hp : CleanKey b (left ++ middle ++ right) p) (hq : CleanKey b (left ++ middle ++ right) q)
    (pair : Option ChainAcct → Option ChainAcct → Prop) (start : pair (c.accts p) (c.accts q)) :
    let final := executeChainTxnWithCpi c pid (callerEntry pre req post) ms sg ix h
    pair (final.accts p) (final.accts q) := by
  have step := compose_caller_callee_step (JointInv := fun x => pair (x.accts p) (x.accts q))
    law before call after first last installed layout site slots covers input output
    (fun y _ reads prior => by rwa [reads.unchanged p hp, reads.unchanged q hq])
  exact step.executed ▸ step.invariant start
end
```

## Interleave programs

Index the direct and via-CPI relations by the programs or transactions in the application. A caller step can
enter the trace with `step.executed`. Slot advances use the SDK's monotone slot update. The following invariant
compares a caller acknowledgement with a callee level across arbitrary interleavings.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiChainStepAuto

#check MultiProgTrace.directCalleeStep
#check MultiProgTrace.callerViaCpiStep
#check MultiProgTrace.advanceSlot
#check MultiProgTrace.refines

example {ι κ : Type} {direct : ι → Chain → Chain → Prop} {via : κ → Chain → Chain → Prop}
    {c c' : Chain} (journal market : Pubkey) (obs : ChainAcct → Nat) (tr : MultiProgTrace direct via c c')
    (crank : ∀ i x y, direct i x y → x.acctOrEmpty journal = y.acctOrEmpty journal ∧
      obs (x.acctOrEmpty market) ≤ obs (y.acctOrEmpty market))
    (publish : ∀ i x y, via i x y → obs (y.acctOrEmpty journal) = obs (y.acctOrEmpty market))
    (start : obs (c.acctOrEmpty journal) ≤ obs (c.acctOrEmpty market)) :
    obs (c'.acctOrEmpty journal) ≤ obs (c'.acctOrEmpty market) := by
  apply tr.preserves (JointInv := fun x => obs (x.acctOrEmpty journal) ≤ obs (x.acctOrEmpty market)) _ _ _ start
  · intro i x y step prior
    obtain ⟨same, grows⟩ := crank i x y step
    rw [← same]
    exact Nat.le_trans prior grows
  · exact fun i x y step _ => Nat.le_of_eq (publish i x y step)
  · exact fun _ _ _ prior => prior
```

Use `MultiProgTrace.refines` to project the same interleaving into a reflexive, transitive protocol relation.
Each per-program simulation can use the invariant established by the preceding steps.

## Benchmark

The module proves the linked market entry's contract on padded caller infos. Its measured client proof uses
the 168-byte signed call, a disjoint caller journal store, both committed accounts, and a direct-crank then
caller-CPI trace. It checks the joint bound and exact lookup equality for clean keys. The build enforces a
2,500-heartbeat limit on elaborating that proof. The verified build measured 1,000,373 raw heartbeats.
A separate executable check runs the opposite ordering from journal 3 and market 4, publishes 7 to both,
cranks the market to 8, and checks rollback for an invalid seed.

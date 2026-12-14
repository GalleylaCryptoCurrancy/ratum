## §28. ConstructiveAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.ConstructiveAuto`. Use `svm_fwd_run` to
construct a successful execution from input facts. It executes binds and selected
branches, supplies state and result witnesses, and tries the memory, Agave and
typed-record readback tactics on postconditions. Protocol-specific obligations
remain available as goals.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify
open ConstructiveAuto MathSpecs TxForward

#check @TxExecState
#check @TxExecution
#check @loadI64_exec
#check @storeI64_exec
#check @zeroBytes_exec
#check @requireOwner_exec
#check @requireDataLen_exec
#check @mulDiv64Ceil_exec

example (p : Ptr) (s : SvmState) (fit : (p + 0).toNat + 8 ≤ 2 ^ 64) :
    ∃ t, (do storeU64 p 0 42; loadU64 p 0) s = .ok 42 t ∧ t.readU64 p = 42 := by
  svm_fwd_run

example (p : Ptr) (s : SvmState)
    (fits : (s.readU64 (p + 0)).toNat + (1 : UInt64).toNat < 2 ^ 64)
    (span : (p + 0).toNat + 8 ≤ 2 ^ 64) :
    ∃ t, (do let _ ← addU64At p 0 1; loadU64 p 0) s = .ok (s.readU64 (p + 0) + 1) t := by
  svm_fwd_run
```

### Program rules and scope

A rule concludes with `action s = .ok result t`, an existential around that
equation with optional postconditions, or a `TxExecState` or `TxExecution`
certificate. Put the run equation first when using conjunctions. Use
`TxExecution` for rules that should carry memory frames, stack usage, and clock
facts through a whole transaction. Rule premises describe input facts.

`@[svm_fwd_rule]` registers a global rule. Use `attribute [local svm_fwd_rule]`
inside a section or `attribute [scoped svm_fwd_rule]` in a namespace opened
with `open scoped`. An explicit `using [rule, …]` list takes precedence. When
several rules share a head, the latest active registration is tried first.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify

@[irreducible] def writeMarker (p : Ptr) : SolanaM Unit := storeU8 p 0 42

theorem writeMarker_rule (p : Ptr) (s : SvmState) :
    ∃ t, writeMarker p s = .ok () t ∧ t.readU8 p = 42 := by
  refine ⟨s.writeU8 p 42, ?_, readU8_writeU8_same ..⟩
  unfold writeMarker
  simpa only [u64_add_0] using (TxForward.fwd_storeU8 p 0 42 s).run

#check @writeMarker_rule

section
attribute [local svm_fwd_rule] writeMarker_rule

example (p : Ptr) (s : SvmState) :
    ∃ t, (do writeMarker p; pure ()) s = .ok () t ∧ t.readU8 p = 42 := by
  svm_fwd_run
end

namespace MarkerRules
attribute [scoped svm_fwd_rule] writeMarker_rule
end MarkerRules

example (p : Ptr) (s : SvmState) :
    ∃ t, writeMarker p s = .ok () t ∧ t.readU8 p = 42 := by
  fail_if_success solve | svm_fwd_run
  open scoped MarkerRules in
    svm_fwd_run

example (p : Ptr) (s : SvmState) :
    ∃ t, writeMarker p s = .ok () t ∧ t.readU8 p = 42 := by
  fail_if_success solve | svm_fwd_run
  svm_fwd_run using [writeMarker_rule]
```

### Classic SPL Token transfers

`TransferInputs` collects the serialized spans, owners, classic SPL account
sizes, mint fields, writable bits, authority binding, and debit and credit bounds.
The canonical-view condition lets one account serve multiple roles while keeping
runtime key resolution unambiguous. For PDA signing, supply the seed span, caller
program ID length, PDA derivation, and off-curve fact. The signed and unsigned
rules require at least 449 and 377 bytes of stack room respectively so the
allocated invocation pointer is nonzero.

The theorems cover distinct-account, non-native, owner-authorized classic SPL
Token transfers using `defaultCpiHandler`. `TransferPost.unchanged` gives
byte-for-byte preservation of a valid span that avoids the two balance words.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify
open ConstructiveAuto MathSpecs

#check @TransferInputs
#check @TransferPost.sourceBalance
#check @TransferPost.destBalance
#check @TransferPost.memory
#check @TransferPost.unchanged
#check @tokenTransferCheckedSigned_succeeds
#check @tokenTransferChecked_succeeds
#check @tokenTransferCheckedSigned_exec_ok
#check @tokenTransferChecked_exec_ok

example {s : SvmState} {token src mint dst auth : AccountView} {amount : UInt64} {dec : UInt8}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 377)
    (signer : s.mem (auth + ABI.accIsSignerOffset) ≠ 0) :
    ∃ t, CPI.tokenTransferChecked token src mint dst auth amount dec s = .ok () t ∧
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount := by
  svm_fwd_run
```

### Commit and trace

`agaveStep_of_exec` lifts successful execution of a serialized transaction
with valid Agave bounds and permitted signers. `agaveTrace_snoc_of_exec`
appends the same commitment to an existing trace.

When executing straight from a bundle, `svm_constructive_tx b dirty [slot, …]`
uses the declared writable slots and coverage proof to derive `commitTx`
readback and preservation. The tactic can infer the dirty slot list from a local
`CommitCoverage` proof. Use `using [rule, …]` for program rules.
`svm_constructive_tx [step₁, step₂, …]` composes already certified steps.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify
open ConstructiveAuto FrameAuto MathSpecs TxCommitFrame WireAuto

#check @agaveStep_of_exec
#check @agaveTrace_snoc_of_exec

abbrev DemoStep (pid : Pubkey) (prog : SvmProgram) :=
  ProgramAgaveStep pid prog (fun _ => False) (fun _ => False) (fun _ => True)
    (fun _ => False) (fun _ => True)

abbrev DemoTrace (pid : Pubkey) (prog : SvmProgram) :=
  ProgramAgaveTrace pid prog (fun _ => False) (fun _ => False) (fun _ => True)
    (fun _ => False) (fun _ => True)

example {pid : Pubkey} {prog : SvmProgram} {c₀ c₁ c₂ : Chain} {sg₁ sg₂ : List Pubkey}
    (first : DemoStep pid prog c₀ c₁ sg₁) (next : DemoStep pid prog c₁ c₂ sg₂) :
    DemoTrace pid prog c₀ c₂ := by
  svm_constructive_tx [first, next]

example {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {prog : SvmProgram}
    {signers : List Pubkey} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (signed : ∀ k ∈ signers, (fun _ : Pubkey => True) k ∧ ¬ (fun _ : Pubkey => False) k)
    (run : prog ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t) :
    DemoTrace pid prog c (commitTx c metas signers t) := by
  svm_constructive_tx from bounds, signed, run

example {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas [] ix pid n) (slot : Fin n) (other : Pubkey)
    (cover : CommitCoverage b [slot]) (writable : ∀ i ∈ [slot], WritableSlot b i)
    (size : 1 ≤ (b.acct slot).data.size) (clean : other ∉ dirtyKeys b [slot]) :
    ∃ c', DemoStep pid (fun _ => rawStoreU8 (b.dataPtr slot.val) 42) c c' [] ∧
      byteArrayRead (c'.acctOrEmpty (b.key slot)).data 0 = 42 ∧ c'.accts other = c.accts other := by
  svm_constructive_tx b dirty [slot]

example {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey} {n : Nat}
    {token mint auth : AccountView} {amount : UInt64} {dec : UInt8}
    (b : TxSlotBundle c metas [] ix pid n) (src dst : Fin n) (other : Pubkey)
    (cover : CommitCoverage b [src, dst]) (wr : ∀ i ∈ [src, dst], WritableSlot b i)
    (sSize : 72 ≤ (b.acct src).data.size) (dSize : 72 ≤ (b.acct dst).data.size)
    (clean : other ∉ dirtyKeys b [src, dst])
    (input : TransferInputs b.sPre token (b.slotPtr src.val) mint (b.slotPtr dst.val) auth amount dec)
    (room : StackRoom b.sPre 377) (signer : b.sPre.mem (auth + ABI.accIsSignerOffset) ≠ 0) :
    ∃ c', DemoStep pid (fun _ => CPI.tokenTransferChecked token (b.slotPtr src.val) mint
          (b.slotPtr dst.val) auth amount dec) c c' [] ∧
      byteArrayReadU64 (c'.acctOrEmpty (b.key src)).data 64 = splBalance b.sPre (b.slotPtr src.val) - amount ∧
      byteArrayReadU64 (c'.acctOrEmpty (b.key dst)).data 64 = splBalance b.sPre (b.slotPtr dst.val) + amount ∧
      c'.accts other = c.accts other := by
  svm_constructive_tx b
```

# §35. Signed CPI calls and PDA account initialization

Use `invokeSigned_spec` to recover what a callee actually received, apply its contract, and frame the caller.
Use `createAccount_pda_spec` for a System CreateAccount request with one PDA signer group.
The witnesses are the syscall input state and the proposal returned by the installed handler.

```lean
import LeanSVM.Verify
import Examples.TypedTransferHook
open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.MathSpecs
```

## Building a call

`MetaEntry` is a caller view with its requested writable and signer bytes, in that order.
`svm_invoke_signed` emits scalar instructions for literal lists of metas and caller infos. The two lists
can have different lengths, orders, and duplicates. Each operand can depend on runtime inputs.
The macro reserves exactly `40 + 16 * metas.length + 56 * infos.length` bytes. Its expansion is
definitionally equal to the list-based `invokeSigned`, so the same proof covers the shipped call.

```lean
example (program market padding : AccountView) (ix : LeanSVM.ByteSlice) (groups : Ptr) :
    (svm_invoke_signed program ix metas [(market, 1, 1)] infos [padding, market] seeds groups 1) =
      invokeSigned 168 program ix [(market, 1, 1)] [padding, market] groups 1 := rfl

#check MetaEntry
#check callArgs
#check marshal
#check invokeSigned
#check invokeSigned_spec
#check CpiInvokeSpec
#check AccountHeader
```

`callArgs` locates the two arrays in the reserved frame. `marshal` writes the caller infos, requested metas,
and instruction header. `invokeSigned_spec` takes an aligned reservation, a proof that both arrays fit,
`StackRoom`, and valid 88-byte caller headers. It returns the actual successful `marshal` equation,
a `CpiInvokeSpec`, a `SignedCpiCallSpec`, and a `StepFrame` from before allocation through writeback.
For compact code at a fixed call site, use the macro. The list form also supports symbolic arities in proofs.

`CpiInvokeSpec.programPtr`, `dataPtr`, and `dataLen` identify the read addresses and length in the decoded
instruction. `metas` and `infos` give the full decoded arrays. `infosEnd` bounds the end of the info array.
`above` preserves preparatory input bytes at or above the caller's original stack pointer.
`handler`, `caller`, and `trace` preserve the handler, caller program ID, and pre-invocation trace.
`wire.programKey` recovers the callee's pubkey from the caller's original program account.

## Resolving keys and reading payloads

`cpiMetaInfo mem inv i` reads meta `i` and searches the caller infos in order for the first equal 32-byte key.
`wire.metaInfo i` rewrites this search to the expected view list. `wire.lookup` moves the comparison to original
caller memory using the account-header bounds. Duplicate keys retain first-match semantics.

`resolveMeta` uses successful runtime privilege checks and an in-bounds meta lookup to produce its resolved
info and a `CpiMetaSpec`. The fields `resolved`, `member`, and `key` identify the lookup, list membership,
and equality of the pubkeys. `writable` proves the resolved info grants requested writability.
`signer` gives caller signer privilege or successful PDA authorization. `CpiMetaSpec.pda` recovers a byte string
from the runtime's validated signer groups and proves its digest and off-curve check for a caller non-signer.
`writeAllowed` and `signAllowed` turn requested privileges into the runtime's effective key-based checks.

`IxField ix off width` checks both that the entire field fits and that the caller slice ends without wrap.
The five read lemmas take the field bounds and a live slice address. They relate the callee's actual payload
to the bytes in the caller's memory, including unaligned scalar fields and zero-length byte slices.

```lean
#check cpiMetaInfo
#check CpiMetaSpec
#check CpiMetaSpec.writeAllowed
#check CpiMetaSpec.signAllowed
#check resolveMeta
#check CpiMetaSpec.pda
#check CpiInvokeSpec.metaInfo
#check CpiInvokeSpec.programKey
#check CpiInvokeSpec.lookup
#check IxField
#check CpiInvokeSpec.readU8
#check CpiInvokeSpec.readU32
#check CpiInvokeSpec.readU64
#check CpiInvokeSpec.readPubkey
#check CpiInvokeSpec.readBytes
```

## Applying a contract and preserving caller accounts

`CpiContract handler Pre Post` quantifies over calls to that handler. Supply the callee proof once.
At each call, establish `Pre` from its wire data. `SignedCpiCallSpec.lift` gives the exact `Post` on the
handler's proposal. `CpiInvokeSpec.lift` uses the original caller's handler contract across marshaling.

`proposal` names the handler's returned memory. `writableByte` is the syscall's exact writeback filter.
`SignedCpiCallSpec` records the syscall `run`, handler `success`, checked `privileges`, appended `trace`,
zero-stack `frame`, and bytewise `writeback`. The latter selects proposed bytes inside the filter and original
bytes elsewhere. This distinction matters for foreign-owned accounts, lamport credits, and reallocations.

```lean
#check CpiContract
#check proposal
#check writableByte
#check SignedCpiCallSpec
#check SignedCpiCallSpec.lift
#check CpiInvokeSpec.lift
#check signedCall_of_run
#check signedCall_of_checked
#check signedCall_of_guard

example {call : CpiCallArgs} {s t : SvmState} {Pre Post}
    (run : CpiStep call 0 s t) (contract : CpiContract s.cpiHandler Pre Post)
    (pre : Pre s.mem (call.inv s)) :
    Post s.mem (proposal call s) (call.inv s) ∧ StepFrame (writableByte call s) 0 s t :=
  let ok := signedCall_of_run run
  ⟨ok.lift contract pre, ok.frame⟩
```

Use `signedCall_of_checked` for a syscall followed by a return-code guard. In a handwritten handler,
`svm_peel_cpi run` exposes the actual syscall. `signedCall_of_guard h_cpi run` consumes its terminal guard.
`metaCons` and `infoCons` reconstruct an array from the individual ABI writer runs and later disjoint scratch writes.
For the SDK's existing `callExternalSigned` and its one-, two-, and three-account wrappers,
`typedExternal_spec` proves both arrays, the successful handler equation, and the full 256-byte frame.
`typedEntries` represents exactly the slots selected by its arity. This SDK wrapper passes zero signer groups.

```lean
#check metaCons
#check infoCons
#check typedEntries
#check typedExternal_spec
#check CpiInvokeSpec.preserve
#check CpiInvokeSpec.frameSlots
#check StepFrame.to_memStackOr
#check TxSlotBundle.slot_unchanged_of_memStackOr
#check TxSlotBundle.commitTx_untouched_of_memStackOr
#check TxCommitAuto.ChainWireEnv.committed
```

`wire.preserve` gives byte-for-byte preservation on a live range disjoint from each decoded write window.
For a serialized transaction, `wire.frameSlots ok b hi cover` gives `MemStackOr s t (b.inDirtySlots dirty)`.
The caller supplies the slot index and serialized data length for each view granted write access.
The engine discharges the account pointers and stack info range and combines preparation with the syscall.
Use the resulting full-slot frame for owner, length, lamport, and data writes. On a `ChainWireEnv`, use
its `slots` as `b` and its `committed` equality with `commitTx_untouched_of_memStackOr` to recover clean keys.
A caller using the exact `StepFrame` can also compose it with earlier and later steps before committing.

## System CreateAccount and signer seeds

`SystemProgram.writeCreateData` emits the 52-byte instruction below. `SystemProgram.createAccount` checks the
System program ID, writes the payload, and requests writable signer privilege for payer and target.

| Byte offset | Width | Value |
| --- | --- | --- |
| 0 | 4 | Little-endian opcode 0 |
| 4 | 8 | Lamports |
| 12 | 8 | Space |
| 20 | 32 | Owner pubkey copied from the caller |

`SeedTable.nil` and `SeedTable.cons` describe an ordered list of live C seed descriptors and backing slices.
`seedBytes` concatenates their bytes. `SeedTable.decoded` identifies the bytes returned by the checked runtime
decoder after scratch writes. `SeedTable.derives` uses the actual group pointer and count when a wrapper wrote
the outer group itself. `SignerGroup` records the pointer range, count and table for a caller-built group.
`SignerGroup.derives` proves the digest and off-curve status from a successful single-group signature.
`seedBytes_key_bump` simplifies the common 32-byte pubkey and one-byte bump suffix.

```lean
#check SeedTable
#check SeedTable.nil
#check SeedTable.cons
#check seedBytes
#check SeedTable.decoded
#check SeedTable.derives
#check seedBytes_key_bump
#check SignerGroup
#check SignerGroup.derives
#check SystemProgram.writeCreateData
#check SystemProgram.createAccount
#check createCall
#check CreateAccountInputs
#check createAccount_pda_spec
#check CreateAccountPdaSpec
#check CreateAccountPdaSpec.wire
#check allocateWithSeeds_pda_spec
#check Examples.TypedTransferHook.validation_allocate_cpi
```

`CreateAccountInputs` collects the 240-byte stack budget, three account-header bounds, live owner range,
distinct payer and target keys, the target's caller non-signer flag, and the signer-group layout.
Distinct keys make meta 1 resolve to the target. The non-signer flag makes success require a PDA signature.
`createCall` computes the syscall arguments from the original stack pointer.

`createAccount_pda_spec` returns the actual handler equation and a `CreateAccountPdaSpec`. Its `program`,
`length`, `opcode`, `amount`, `size`, and `ownerKey` fields identify the request. `targetInfo`, `targetKey`,
and `writable` identify the resolved target and its privileges. `derives` and `offCurve` certify the caller's
seed bytes. `invoked`, `trace`, and `frame` give the successful invocation, appended trace, and full caller frame.
Use `spec.wire.frameSlots spec.invoked b hi cover` to frame the entire CreateAccount operation against a
transaction slot bundle. Only the payer and target need slot witnesses.

```lean
example {s t : SvmState} {system payer target : AccountView} {owner group key bump : Ptr}
    (env : CreateAccountInputs s system payer target owner group [⟨key, 32⟩, ⟨bump, 1⟩])
    (run : SystemProgram.createAccount system payer target 5000 128 owner group s = .ok () t) :
    pdaDerive (pubkeyToBytes (readPubkey s key) ++ [s.readU8 bump]) s.callerProgramId =
      pubkeyToBytes (accKey s target) := by
  obtain ⟨_, _, spec⟩ := createAccount_pda_spec env run
  exact (seedBytes_key_bump s key bump) ▸ spec.derives
```

At this revision the default System handler implements Transfer, Allocate, and Assign. For opcode 0,
supply a handler contract for the account changes your application relies on. The engine checks the request,
PDA, and writeback boundary for any successful handler. Its executable fixture supplies a recording handler
and checks the payer debit, target credit, owner, length, and trace. A separate signed call exercises
a reordered info array with a writable padding account and checks that account's balance after writeback.

`allocateWithSeeds_pda_spec` handles the existing `Token2022.systemAllocateWithSeeds` path used by the hook.
The showcase `Examples.TypedTransferHook.validation_allocate_cpi` derives the validation key from the
`extra-account-metas` bytes, mint pubkey, and bump, and reads the requested configuration size from the traced call.

The engine measures complete, synchronous theorem elaboration for a signed program call and a CreateAccount
PDA-init call. Each benchmark enforces a strict ceiling of 2,500 heartbeats. The namespace audit runs during build.

## Order-independent stack layouts and `STACK_MEM_HI` account windows

`AccWindow a` weakens `AccountHeader` from `ACC_MEM_LO` to `STACK_MEM_HI` (`STACK_MEM_HI.toNat ≤ a.toNat` and
`a.toNat + 88 ≤ 2 ^ 64`). Convert `AccountHeader` with `AccWindow.of_accountHeader` and `WireAuto.CpiBufAuto.inAccMem`
with `AccWindow.of_inAccMem` or the zero-`omega` fast path `AccWindow.of_inAccMem88`.

`CpiInvokeSpec.programKey_window`, `CpiInvokeSpec.programKey_inAccMem`, `CpiInvokeSpec.lookup_window`, and
`CpiInvokeSpec.lookup_inAccMem` resolve callee pubkeys and caller infos in `[STACK_MEM_HI, 2^64)` using
`writeInfosList_accMem_spec` / `writeInfosList_inAccMem_spec`. For read-only or span-disjoint caller accounts above
`STACK_MEM_HI`, `CpiInvokeSpec.preserve_window`, `preserve_account_span`, `preserve_account_span_two`, and
`preserve_ro_data_two` discharge `cpiAccountWritable = false` via `AccWindow.disjoint_below` / `disjoint_above`
without unfolding the write-window filter at call sites.

```lean
#check AccWindow
#check AccWindow.of_accountHeader
#check AccWindow.of_inAccMem
#check AccWindow.of_inAccMem88
#check CpiInvokeSpec.programKey_inAccMem
#check CpiInvokeSpec.lookup_inAccMem
#check CpiInvokeSpec.preserve_ro_data_two
#check CpiInvokeSpec.owned_of_accOwner
#check CpiInvokeSpec.not_owned_of_accOwner
```

`CpiBufLayout` parameterizes arbitrary disjoint placements of `ixPtr`, `metasPtr`, and `infosPtr` inside `[lo, hi)`
alongside optional signer descriptors `groups` and `count`. `CpiMarshalOrder` selects `.metasFirst` or `.infosFirst`.
`invokeLayout`, `invokeMetasFirst`, and `invokeUnsigned` execute any layout/order pair, backed by `marshalLayout_spec`,
`invokeLayout_spec` / `invokeLayout_inAccMem_spec`, `invokeMetasFirst_spec` / `invokeMetasFirst_inAccMem_spec`,
`invokeUnsigned_spec`, and `invokeSigned_inAccMem_spec` (retaining `ACC_MEM_LO` compatibility and upgrading legacy
`invokeSigned` to `inAccMem`).

When a handler writes instruction payloads or PDA seed descriptors directly into stack scratch before marshaling metas
and infos, track the reserved frame with `CpiScratchBudget` (`alloc_frame`, `alloc_frame_eq`, `storeU8_step`,
`storeU64_pair`, `storeU8_u64_pair`, `step_op_u64`, `op_u64_seq`, `marshal_metasFirst_within`), `CpiScratchFrame`,
`MetasReady`, `InfosReady`, `IxHdrReady`, `BytesReady` (`preserveSpan`, `preserveSpan2`, `to_readU64`), and
`SeedGroupReady.consBytes`, then assemble `CpiInvokeSpec` with `CpiInvokeSpec.of_slices` or `marshalLayout_ok`.

```lean
#check CpiMarshalOrder
#check CpiBufLayout
#check CpiBufLayout.Fits
#check metasFirstLayout
#check infosFirstLayout
#check unsignedLayout
#check invokeLayout_inAccMem_spec
#check invokeMetasFirst_inAccMem_spec
#check invokeUnsigned_spec
#check invokeSigned_inAccMem_spec
#check CpiScratchBudget
#check CpiScratchFrame
#check BytesReady.preserveSpan2
#check CpiInvokeSpec.of_slices
```

## Constructive forward CPI execution, privileges, and writeback

`CpiForwardSpec` bundles `CpiInvokeSpec`, `SignedCpiCallSpec`, and `StepFrame (writableByte call u) reserve s t`.
Under `CpiMarshalForward`, `exec_forward`, `of_wire_forward`, `of_slices_forward`, `of_metasFirst_seq_forward`,
`metasFirst_tail_forward`, `metasFirst_two_one_forward`, `invokeLayout_forward`, `invokeUnsigned_metasFirst_forward`,
`invokeUnsigned_infosFirst_forward`, `invokeUnsigned_forward`, `invokeMetasFirst_forward`, and `invokeSigned_forward`
construct both the succeeding `SolanaM` execution `(.ok () t)` and `CpiForwardSpec` for non-vacuity and liveness proofs.

Privilege checks are discharged symbolically via `CpiInvokeSpec.privileges_of_views`, `privileges_of_nodup`, and
`privileges_unsigned`. Constructive PDA authorization uses `cpiSignedBySeeds_of_decoded`, `SeedTable.forward_on` /
`preserve`, `SignerGroup.signedBySeeds` / `forward_signedBySeeds`, or `Seed1Ready` (`write`, `step`, `seq`,
`preserve`, `seq_block40`, `cpiSignedBySeeds_block40`) for stack-built 1-byte seed groups.

When the callee preserves stack memory `< STACK_MEM_HI`, `CpiMarshalForward.budget_of_stackPreserved` discharges Agave's
`MAX_TX_DATA_ALLOC` bound via `cpiTotalDataIncrease_eq_zero_of_stackPreserved` (`cpiTotalDataIncrease_eq_zero_of_le`).
Committed callee-owned writes and read-only frames read back directly through `SignedCpiCallSpec.writeback_owned_*`,
`SignedCpiCallSpec.writeback_view_owned_*`, `SignedCpiCallSpec.writeback_lamports`, `CpiForwardSpec.handler_prop`,
`CpiForwardSpec.preserve_ro_data_two`, `CpiForwardSpec.writeback_view_owned_*`, and
`CpiForwardSpec.writeback_two_second_owned_u8`. Use `bind_seq_ok`, `bind_unit*_ok`, `bind_left*_ok`, and
`CpiInvokeSpec.bytes_of_ready_len` to chain custom pre-marshal `storeU8`/`storeU64`/seed sequences without backtracking.

```lean
#check CpiForwardSpec
#check CpiMarshalForward.of_wire_forward
#check CpiMarshalForward.of_metasFirst_seq_forward
#check CpiMarshalForward.metasFirst_two_one_forward
#check CpiMarshalForward.invokeUnsigned_forward
#check CpiMarshalForward.invokeMetasFirst_forward
#check CpiMarshalForward.invokeSigned_forward
#check CpiMarshalForward.budget_of_stackPreserved
#check CpiInvokeSpec.privileges_of_nodup
#check Seed1Ready.seq_block40
#check Seed1Ready.cpiSignedBySeeds_block40
#check CpiForwardSpec.writeback_view_owned_u64
#check CpiForwardSpec.writeback_two_second_owned_u8
```

The v2 benchmark suite exercises `metasBeforeInfosAccMem`, `unsignedForwardWitness`, and `customSlicesSignedForward`
against `STACK_MEM_HI` accounts under a strict 1,500-heartbeat ceiling, alongside `#guard exerciseV2Calls`.

## Caller-stack frame windows below `STACK_MEM_HI`

`CallerStackWindow s p len` is a live caller local: `s.stackSp ≤ p` and `p + len ≤ STACK_MEM_HI`. Build it with
`CallerStackWindow.of_alloc` from an aligned `stackAlloc`, narrow it with `sub`, and carry it down the stack with
`descend` or `of_stepFrame`. `CpiInvokeSpec.preserve_caller_stack` (and `CpiForwardSpec.preserve_caller_stack`)
returns `AccMemUnchanged s t p len` in one application. Its side conditions are that the info array lies below
the caller's stack pointer, that every view satisfies `inAccMem a 88`, and that each view is read-only, not owned
by the callee, or has a data window that does not wrap past `2^64`. `callArgs_infos_below`,
`metasFirst_infos_below`, `infosFirst_infos_below`, `unsigned_infos_below` and `CpiBufLayout.Fits.infos_below`
discharge the first for the built-in and custom layouts.
`preserve_caller_stack_window` takes an arbitrary disjointness fact instead.
Writeback updates the length cell of each info record, so a span overlapping the info array is not covered.
`readU8`, `readU16`, `readU32`, `readU64` and `readPubkey` on the window read fields back without an
account-memory `SpanValid`.

```lean
#check CallerStackWindow
#check CallerStackWindow.of_alloc
#check CallerStackWindow.readU64
#check cpiAccountWritable_false_of_outside
#check cpiAccountWritable_false_of_callerStack
#check CpiInvokeSpec.preserve_caller_stack_window
#check CpiInvokeSpec.preserve_caller_stack
#check CpiForwardSpec.preserve_caller_stack
#check metasFirst_infos_below
#check unsigned_infos_below
```

The v3 benchmarks `callerLocalSurvives`, `allocatedLocalSurvives` and
`unsignedLocalSurvives` run under a 2,000-heartbeat ceiling, and
`#guard exerciseCallerStack` checks that runtime writeback drops a callee's
proposed write to a caller local.

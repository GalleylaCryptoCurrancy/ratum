# §33. Chain transaction commit automation

`LeanSVM.Verify.TxCommitAuto` connects a successful `executeChainTxn` to byte and record observations
in `Chain.accts`. Import `LeanSVM.Verify` and open `LeanSVM.Verify.TxCommitAuto`.

## Unpack execution

`ChainWireEnv.of_execute b exec changed` recovers the successful run from
`exec : executeChainTxn c pid entry metas signers ix = c'` and `changed : c' ≠ c`.
The `changed` premise rules out the rollback branch. When a successful handler run is already
available, `ChainWireEnv.of_run b exec run` also handles successful no-ops and self-transfers.

Use `AgaveConstructiveStep.ofBounds` for a full list of distinct keys, `mkStrictBundle` for a
certified non-duplicate prefix, or `mkCanonBundle` to track canonical slots among duplicates.
All three serialize the entire meta list. Take `wire.run` into `svm_peel_prefix run with b`
and prove a `StepFrame` or `MemStackOr` over `b.inDirtyDataSlots dirty`.
`CommitEffect.ofStepFrame` packages the step frame for reuse. `CommitEffect.weaken` widens its
dirty list by inclusion.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitAuto

#check @ChainWireEnv.of_execute
#check @ChainWireEnv.of_run
#check @ChainWireEnv.unpack
#check @CommitEffect.ofStepFrame
#check @CommitEffect.weaken
#check @TxCommitFrame.AgaveConstructiveStep.ofBounds
#check @mkStrictBundle
#check @mkCanonBundle
```

## Read the committed record

`commit_mem_to_acct wire effect nd access` gives a certificate for
`c'.acctOrEmpty (b.key j)`. It reads the post-state bytes and preserves the old owner, data size,
lamports and executable bit. Supply canonical-slot evidence `nd` and either effective writable
privilege or exclusion of the slot index from the dirty list. Use `CommitReadback.of_lookup`
to read an account named by an explicit successful database lookup.

`commit_read_struct` takes `svm_codec S`, the layout fit and an equation for `S.read` in post-state
memory. The byte, `UInt32`, `UInt64` and public-key views take a byte offset and field fit.
`commit_spl_balance` and `commit_spl_meta` read classic SPL amount, mint, token owner, state,
delegate and close authority. The same readback works for both accounts of a distinct transfer
or for the single canonical account of a self-transfer. Transfer arithmetic and authorization
come from the handler proof.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitAuto

#check @commit_mem_to_acct
#check @CommitReadback.of_lookup
#check @commit_read_struct
#check @CommitReadback.byte
#check @CommitReadback.u32
#check @CommitReadback.u64
#check @CommitReadback.pubkey
#check @commit_spl_balance
#check @commit_spl_meta
```

## Close database goals

`svm_commit_wire` uses the most recent local `ChainWireEnv`. Add `with wire` to select one.
For slot readback, keep the slot key in the form `b.key j` and keep the relevant layout bounds
and post-state equations in scope. The tactic accepts a local `CommitEffect`,
`StepFrame`, or `MemStackOr`.

For a foreign key, use `CleanKey b dirty key`, which rules out the key in every dirty canonical
writable slot. For a canonical slot, a proof that its index is clean suffices.
Read-only keys can use effective `metaIsWritable metas key = false` alone. Effective
writability includes privileges from duplicate suffix metas. A duplicate of a dirty writable
key shares its committed account. An absent writable key can materialize during commit, so
an unchanged-account proof also needs `c.accts key = none → metaIsWritable metas key = false`
or a successful pre-state lookup.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.AccountFrameAuto

variable {c c' : Chain} {pid : Pubkey} {entry : Ptr → SolanaM Unit}
  {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n k : Nat} {dirty : List Nat}

example (wire : ChainWireEnv c pid entry m sg ix n c')
    (frame : StepFrame (wire.slots.inDirtyDataSlots dirty) k wire.slots.sPre wire.post)
    (j : Fin n) (nd : wire.slots.nonDup j = true)
    (writable : metaIsWritable m (wire.slots.key j) = true)
    (fit : 72 ≤ (wire.slots.acct j).data.size) :
    (c'.acctOrEmpty (wire.slots.key j)).splAmount = splBalance wire.post (wire.slots.slotPtr j.val) := by
  svm_commit_wire

example (wire : ChainWireEnv c pid entry m sg ix n c')
    (frame : MemStackOr wire.slots.sPre wire.post (wire.slots.inDirtyDataSlots dirty))
    (key : Pubkey) (clean : CleanKey wire.slots dirty key) (a : ChainAcct)
    (present : c.accts key = some a) : c'.accts key = c.accts key := by
  svm_commit_wire with wire

#check @commit_unchanged_other
#check @commit_unchanged_clean_slot
#check @commit_unchanged_readOnly
```

`Examples.TypedVault.entrypoint_deposit_commit_wire` shows the account database bridge on the
real vault entrypoint. The engine includes a heartbeat-checked eight-meta example with three
written program records, two token accounts and three suffix metas.

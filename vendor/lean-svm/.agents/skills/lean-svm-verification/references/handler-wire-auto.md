# §41. From Agave account slots to a committed chain invariant

Import `LeanSVM.Verify` and open `LeanSVM.Verify.HandlerWireAuto`. Each example below compiles independently.

## Declare the accounts and extract their wire facts

A `WireSlotTable n` describes an instruction with exactly `n` metas. Its `slot` function assigns a
`SlotReq` to each position. Use `.exact n` or `.min n` for the byte length. Omitted owner, writable,
signer and magic fields accept any value. A magic requirement checks a little-endian `UInt32` at
data offset zero and requires at least four bytes. Writability uses Agave's effective meta privilege.
The verified signer list determines the signer bit.

`parseAccounts` checks the count, walks `AccountView.nextCursor` once per slot, and returns the actual
views in meta order. `WireBundle.ofParse` relates those views and the state returned by the parser to
`serializeTxWithCpi`. Once the bundle exists, both disjointness results take one indexed theorem
application for any pair. The caller supplies only the index inequality.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto

def accounts (pid : Pubkey) : WireSlotTable 4 where
  slot i := match i.val with
    | 0 => { owner? := some pid, dataLen := .exact 32, writable := some true, magic := some 41 }
    | 1 => { owner? := some pid, dataLen := .min 80, writable := some true }
    | 2 => { dataLen := .exact 32, signer := some true }
    | _ => { dataLen := .min 1, writable := some false }

example (tx : WireInput) {v : Fin 4 → AccountView} {s : SvmState} (bounds : tx.Bounds)
    (run : parseAccounts (accounts tx.pid) ACC_MEM_LO tx.pre = .ok v s) :
    WireBundle tx (accounts tx.pid) v s := by
  svm_wire_extract

example {tx : WireInput} {T : WireSlotTable n} {v s} (w : WireBundle tx T v s)
    {i j : Fin n} (apart : i ≠ j) :
    spansDisjoint (AccountView.keyPtr (w.b.slotPtr i.val)) 32 (w.b.dataPtr j.val)
      (UInt64.ofNat (w.b.acct j).data.size) :=
  w.key_data_apart apart
```

Use `w.lookup i` for the exact pre-account and `w.cursor i`, `w.data_cursor i` and `w.key_pre i`
to substitute handler arguments. `dataSpan`, `fitSpan`, `keySpan`, `data_apart` and `key_data_apart`
provide full or smaller spans. `initial` and `room` give the parser's empty write footprint and stack
budget. `ownerOf`, `exactLength`, `minLength`, `writableOf`, `signerOf` and `magicOf` project requirements
using a descriptor equation, usually `rfl`.

## Account presence and duplicate policy

The serializer uses an empty System account for a missing key. A positive length, a non-System owner,
or a discriminator excludes that image. `svm_wire_presence` discharges those cases on concrete tables.
For a descriptor that accepts the empty image, supply `EmptyEvidence` from a chain lookup or a ledger
invariant. The obligation applies only when the empty image also passes the declared privilege checks.

The default `noDup := true` checks every marker. Programs that already know transaction keys are
pairwise distinct can set `noDup := false` and supply the key proof. This also covers zero-data
wallet and program accounts when the caller has presence evidence.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto

def walletPair : WireSlotTable 2 where
  noDup := false
  slot i := if i.val = 0 then { signer := some true } else { writable := some true }

example (tx : WireInput) {v s} (bounds : tx.Bounds)
    (run : parseAccounts walletPair ACC_MEM_LO tx.pre = .ok v s)
    (known : ∀ m ∈ tx.metas, tx.chain.accts m.key ≠ none) (keys : (tx.metas.map TxAccMeta.key).Nodup) :
    WireBundle tx walletPair v s := by
  have present : EmptyEvidence tx walletPair := fun _ hi _ => known _ (List.getElem_mem hi)
  exact WireBundle.ofParse bounds run present (fun _ => keys)
```

For an existing unpacker, pass its count, state, cursor, marker and header facts through `Parsed`
and `WireBundle.ofParsed`. `Parsed.ofCursors` accepts successful SDK `cursorAt` equations.
A bundle describes the input before the handler runs. Given a successful entrypoint run,
`w.chainWireEnv` constructs a `TxCommitAuto.ChainWireEnv` with the selected CPI handler installed.
`w.chainWireEnvDefault` retains the original entrypoint when the serializer uses `defaultCpiHandler`.

## Read records and array elements before and after commit

The same `TypedStructCodec` from `svm_codec` works for a whole account and for a slice of an array.
A layout fit, an element-width fit and the index bound suffice to recover an element at either state.
Data-only frames confine writes to `TxCommitFrame.dirtyData`. Their dirty list may overestimate actual writes.
On a `WireCommitPost` goal, the bare `svm_wire_commit` tactic infers the bundle from the goal.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto
open LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TypedArrayAuto

example {tx : WireInput} {T : WireSlotTable n} {v s t} (w : WireBundle tx T v s)
    {dirty : List (Fin n)} {cost : Nat} (fr : StepFrame (dirtyData w.b dirty) cost s t)
    (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (L : ArrayLayout) (C : TypedStructCodec α) (fit : L.totalSize ≤ (w.b.acct i).data.size)
    (width : C.size.toNat ≤ L.stride) (j : Fin L.cap) :
    C.readBytes (sliceBytes (w.b.acct i).data (L.elemOff j) C.size.toNat) =
        C.read s (L.elemPtr (w.b.dataPtr i.val) j) ∧
      C.readBytes (sliceBytes ((tx.commit t).acctOrEmpty (w.b.key i)).data (L.elemOff j) C.size.toNat) =
        C.read t (L.elemPtr (w.b.dataPtr i.val) j) := by
  have post : WireCommitPost w dirty t := by svm_wire_commit
  exact ⟨w.readArray i L C fit width j.isLt, post.readArray i wr L C fit width j.isLt⟩
```

Use `w.readStruct` and `post.readStruct` for a whole record. For each writable slot, `post.written i wr`
returns a `SlotReadback` with `lookup`, `data_eq`, `owner_eq`, `executable_eq`, `data_size_eq` and
`lamports_eq_read`. The last equation reads lamports at the post-state header, including native SPL
writeback. `post.untouched` preserves the full lookup for a slot outside the footprint.
`WireCommitPost.readOnly` handles effective read-only privileges, and `post.unlisted` handles any key
absent from the meta list, including a key already absent from the database.

## Use CPI and handler effects

`svm_wire_commit w` also accepts a matching `MemStackOr`, a successful run with `WritesWithin`,
a composed `TxCommitFrame.Frame`, or `SplTransferPostGen`. For a general signed invocation,
`ofAccountWrites` takes the call's account-memory frame and its owner and length postconditions on
touched writable slots. The SPL adapter gets both header facts from the signed or unsigned transfer spec.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto LeanSVM.Verify.SplTransferAuto

example {tx : WireInput} {T : WireSlotTable n} {v s t} (w : WireBundle tx T v s)
    {src dst : Fin n} {mint auth : AccountView} {amount : UInt64}
    (transfer : SplTransferPostGen s t (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amount)
    {key : Pubkey} (outside : key ∉ tx.metas.map TxAccMeta.key) :
    (tx.commit t).accts key = tx.chain.accts key := by
  have post : WireCommitPost w [src, dst] t := by svm_wire_commit w
  exact post.unlisted outside
```

When a handler already has a `WritesWithin` proof, combine it with its successful run directly.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto LeanSVM.Verify.TxCommitFrame

example {tx : WireInput} {T : WireSlotTable n} {v s t} (w : WireBundle tx T v s)
    {dirty : List (Fin n)} {handler : SolanaM Unit} (writes : WritesWithin (dirtyData w.b dirty) handler)
    (run : handler s = .ok () t) : WireCommitPost w dirty t := by
  svm_wire_commit w
```

## Lift a finite ledger sum or a signed bound

`ChainAccountDelta` subtracts the pre-sum from the post-sum over the supplied key list.
`sum_delta_lift` reduces that delta to the same list filtered to dirty keys, retaining order and
multiplicity. For a sum over accounts, supply the ledger's duplicate-free enumeration.
`sum_invariant_lift` turns a zero dirty delta into equality of sums. `spl_sum_lift` derives the
two-slot token conservation premise from the actual SPL balances and transfer postcondition.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto LeanSVM.Verify.TxCommitFrame

example {tx : WireInput} {T : WireSlotTable n} {v s t} {w : WireBundle tx T v s}
    {dirty : List (Fin n)} (p : WireCommitPost w dirty t) (keys : List Pubkey)
    (value : Pubkey → Option ChainAcct → Int) (limit : Int)
    (localBound : ChainAccountDelta tx.chain (tx.commit t) value (keys.filter (dirtyKeys w.b dirty).contains) ≤ limit) :
    ChainAccountDelta tx.chain (tx.commit t) value keys ≤ limit := by
  rw [sum_delta_lift p value keys]
  exact localBound
```

## Check a prefix and tolerate trailing accounts

A handler that requires `n ≤ count` and reads only its first `n` accounts uses `parseAccountsPrefix`
with the same `WireSlotTable`. `PrefixWireBundle.ofParse` (or `svm_wire_extract_prefix`) needs only
`tx.Bounds`, the successful parse and `PrefixPresenceEvidence` (found by `svm_prefix_presence`, and slots
with `allowMissing := true` owe none). Nothing is assumed about the number, keys, duplicate markers or presence
of the accounts after the prefix. With `noDup := false` the key proof
is `((tx.metas.take n).map TxAccMeta.key).Nodup`. `PrefixParsed.ofCursors` adapts an existing
unpacker, and `WireBundle.toPrefix` turns an exact-count bundle into a prefix bundle.

The prefix bundle has the same accessors as `WireBundle` (`cursor`, `data_cursor`, `key_pre`,
`fitSpan`, `readStruct`, `readArray`, `ownerOf`, `minLength`, ...). `OwnedSlot w owner i` packages
"writable, owned by `owner` and not `cpiMutable`", and `OwnedSlot.ofTable rfl rfl` reads all three facts
from the table.

`PrefixCommitPost.ofMemStackOr w frame` is the one lifter. It takes a single
`MemStackOr s t (dirtyData w.b dirty.slots)` (or use `ofStepFrame`, `ofWritesWithin`, `ofDataWrites`, or
`svm_wire_commit_prefix w`). `w.dirty_of_field` converts the `WSpan (dataPtr + off) width` footprint
left by `svm_struct_writes` and `svm_field_chain` into `dirtyData`.

```lean
#check parseAccountsPrefix
#check PrefixWireBundle.ofParse
#check OwnedSlot.ofTable
#check PrefixCommitPost.ofMemStackOr
#check PrefixCommitPost.owned        -- lookup, owner, lamports, executable, size, data of an owned slot
#check PrefixCommitPost.ownedStruct  -- typed readback of an owned slot
#check PrefixCommitPost.untouched    -- clean prefix slot: database entry unchanged
#check PrefixCommitPost.unchanged    -- any clean key that is present or read-only
#check PrefixCommitPost.acct         -- any clean key: `acctOrEmpty` unchanged, no side condition
#check PrefixCommitPost.metadata     -- clean keys: owner, lamports, executable and length preserved
```

`commitTx` materializes an absent writable account as the empty account. For that reason equality of
the `accts` lookup on a trailing key needs presence or read-only (`unchanged`), while `acct` and
`metadata` holds for every clean key (`key ∉ dirty.keys`).

## Prefix v3 helpers

`PrefixDirty` splits the dirty support into checked prefix `slots` and trailing `extraKeys`.
Use `PrefixCommitPost.ofFrame` or `ofAccountWrites` when a handler writes owned prefix data and
also dirties a finite list of trailing CPI-written accounts.

`PrefixWireBundle.transferSlots`, `transferContext`, `splBalance_pre` and `fullBundle` mirror the
exact-count SPL helpers for prefix parsers. `PrefixCommitPost.ofSplTransfer` and
`ofOptionalSplTransfer` then lift required or optional SPL transfers plus owned-slot writes into a
single commit theorem.

For ledger arguments, `prefix_sum_delta_lift`, `prefix_sum_invariant_lift` and
`prefix_spl_sum_lift` play the same role as the exact-count sum combinators, but reason through
`acctOrEmpty` so absent writable trailing keys stay generic.

## Prefix v4: CPI-mutable slots, strict parsers, mid-handler SPL commits

**`SlotReq.cpiMutable := true`** marks a writable prefix slot owned by a CPI callee, whose lamports and
data length may change during the call. The parser ignores the flag. `PrefixCommitPost.written` (and so
`owned`, `ownedStruct`, `readStruct`, `readArray`, `readSplBalance`) covers every writable slot with
`cpiMutable = false`. The readers take a trailing `fixed` argument that defaults to `rfl` on a concrete
table. `OwnedSlot` has a third field `fixed`, so a `cpiMutable` slot can never be an owned slot.
`acct`, `unchanged`, `untouched` and `metadata` are unchanged for every key outside `dirty.keys`.

`PrefixCommitPost.ofCpiFrame` and `ofCpiAccountWrites` owe readbacks or header facts only for the dirty
slots that are not `cpiMutable`. `ofFrame` and `ofAccountWrites` keep their old premises. For the flagged
slot itself, `w.commitSlot t i wr` gives the committed account as `readChainAcctFromSlot` at the post
state, and `w.commitSplBalance` and `w.commitToken` read token fields at the post-state length.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto LeanSVM.Verify.TxCommitFrame

def escrow (pid : Pubkey) : WireSlotTable 2 where
  slot i := match i.val with
    | 0 => { owner? := some pid, dataLen := .min 16, writable := some true }
    | _ => { dataLen := .min 1, writable := some true, cpiMutable := true }

example {tx : WireInput} {v s t} {w : PrefixWireBundle tx (escrow tx.pid) v s}
    (post : PrefixCommitPost w (⟨[0, 1], []⟩ : PrefixDirty w) t) :
    ((tx.commit t).acctOrEmpty (w.b.key 0)).lamports = (w.b.acct 0).lamports ∧
      (tx.commit t).accts (w.b.key 1) = some (readChainAcctFromSlot t (w.b.key 1)
        (w.b.slotPtr (1 : Fin 2).val) (w.b.acct 1).executable) :=
  ⟨(post.owned (.ofTable rfl rfl)).lamports, w.commitSlot t 1 (w.writableOf 1 rfl)⟩
```

**`StrictParseAdapter`** bridges `Input.parseStrict1` ... `parseStrict8`, or any hand-written
`Input.firstAccount` / `AccountView.nextCursor` chain, into a prefix bundle without `parseAccountsPrefix`.
`StrictParseAdapter.ofParseStrictN run header` takes the successful run and the handler's own header
checks. The views are `StrictParseAdapter.pack [a0, ..., a6]`, and `pack l i` reduces to the `i`-th view.
`StrictParseAdapter.ofWalk a0 rest` takes a chain as a `StrictWalk`. `PrefixWireBundle.ofStrictN bounds
adapter` (or `svm_wire_extract_prefix`) then builds the bundle. Use `allowMissing := true` on slots the
handler does not check.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto

def pair : WireSlotTable 2 where
  slot i := if i.val = 0 then { dataLen := .min 8, writable := some true } else { allowMissing := true }

example (tx : WireInput) {a0 a1 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} {s : SvmState}
    (bounds : tx.Bounds)
    (run : Input.parseStrict2 ACC_MEM_LO Err.invalidAccountData tx.pre = .ok (a0, a1, ix, pid) s)
    (header : ∀ i, (pair.slot i).header tx.pre (StrictParseAdapter.pack [a0, a1] i) = true) :
    accKey s a0 ≠ accKey s a1 := by
  let w : PrefixWireBundle tx pair _ s := .ofStrictN bounds (.ofParseStrict2 run header)
  have k0 : accKey s a0 = w.b.key 0 := w.key_pre 0
  have k1 : accKey s a1 = w.b.key 1 := w.key_pre 1
  rw [k0, k1]
  exact w.key_ne (by decide)
```

**`TokenCommitBridge.ofSplTransferSlots`** commits one SPL transfer `m → u` taken at any mid-handler
state. `SplTransferSlots w m u` holds the two slot indices, their transaction-level writability, their key
bytes at `m` (`w.key_at`) and the `SplTransferPostGen m u`. `SplTransferSlots.ofTransferSlots` reuses a
`w.transferSlots` geometry. The two premises say the rest of the handler kept both token slots between `u`
and the final state: `w.slotKept frame (by decide)` for a `dirtyData` frame over other slots, or
`AccMemUnchanged.refl` when the transfer is last. The result `SplTransferCommit w x t` has `debit`,
`credit`, `srcInit`, `dstInit` (`isInitSplTokenV1`), `srcMint`, `dstMint`, `srcOwner`, `dstOwner`,
`dstDelegate` and the conditional `srcDelegate` (a delegated transfer may clear the source allowance),
all against state `m`. It makes no lamports claim, and works for `cpiMutable` token slots.
`w.tokenFieldsAt i fit kept` links `m` back to the chain account, after which `c.delta`, `c.preserved`,
`c.srcBridge` and `c.dstBridge` speak about `w.b.acct`.

```lean
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerWireAuto LeanSVM.Verify.TxCommitFrame

example {tx : WireInput} {T : WireSlotTable n} {v s m u t} {w : PrefixWireBundle tx T v s}
    (x : SplTransferSlots w m u) {dirty : List (Fin n)} (after : MemStackOr u t (dirtyData w.b dirty))
    (srcOut : x.src ∉ dirty) (dstOut : x.dst ∉ dirty)
    (srcPre : TokenFieldsAt w x.src m) (dstPre : TokenFieldsAt w x.dst m) :
    (x.srcPost t).splAmount.toNat + x.amt.toNat = (w.b.acct x.src).splAmount.toNat ∧
      (x.dstPost t).splAmount.toNat = (w.b.acct x.dst).splAmount.toNat + x.amt.toNat :=
  (TokenCommitBridge.ofSplTransferSlots x (w.slotKept after srcOut) (w.slotKept after dstOut)).delta
    srcPre dstPre
```

**Zero-stack setter chains.** `svm_struct_writes run with frame` and `svm_field_chain` no longer need a
`StackRoom` when every write in the chain is a `writeU8`/`writeU16`/`writeU32`/`writeU64`, pubkey store or
`pubkeyCopy` setter. They leave `frame : MemStackOr s t W` with the same `W` as the room path, plus the
exact `frame_pure : HandlerStepAuto.SetterFrame W s t` (`mem`, `sp`, `toMemStackOr`, `room`). A chain with
a stack-using step still needs a budget.

## Build-time checks

`Benchmark.four_write` parses four slots, commits a typed counter write, reads an array element from a
second account, and preserves a clean lookup. `Benchmark.six_signed` derives the geometry for a real
PDA-signed SPL call, lifts the committed balance sum across a finite ledger, and preserves the sixth
account. Each benchmark measures the whole theorem command synchronously and fails at 1,500 heartbeats.
Executable fixtures check a committed write, signature and duplicate rejection, and a PDA-signed
transfer of four units between two distinct token accounts.
`Benchmark.prefix_write` parses a two-slot prefix, commits a typed write to the owned slot and derives owner,
lamport and trailing-account preservation under the same 1,500-heartbeat ceiling. Executable fixtures accept
2, 4 and 5 accounts (including a trailing duplicate), reject 1, show the exact parser rejecting an extra
account, and show an absent writable trailing account being materialized. `HandlerStepAuto.SelfTest.prefix_touchCell`
drives `svm_struct_writes` and `svm_read_frame` through the prefix lifter, and `touchCell_chain` does the same
for `svm_field_chain` by proving the body over an abstract data pointer and instantiating it at the slot.
`Benchmark.cpi_mutable_commit`, `strict_seven` and `mid_transfer` cover the v4 APIs under the same ceiling,
with `fail_if_success` checks that a `cpiMutable` slot is never an `OwnedSlot` and has no fixed-header
readback. `HandlerStepAuto.SelfTest.touchCell_bare`, `stampKey_bare` and `prefix_touchCell_bare` run the
setter tactics with no `StackRoom` in scope (limit 2,000 heartbeats).

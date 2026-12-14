# `LeanSVM.Verify` API Cheatsheet

Complete symbol reference for `import LeanSVM.Verify` (`open LeanSVM LeanSVM.Verify`).
Every theorem is pure Lean 4 kernel (`[propext, Classical.choice, Quot.sound]` ONLY).

---

## 1. `LeanSVM.Verify.Memory`

| Symbol | Purpose |
|---|---|
| `Pubkey`, `Pubkey.zero` | Canonical 4 × `UInt64` pubkey (`DecidableEq`, `BEq`, `Repr`, `Inhabited`). |
| `systemProgId`, `splTokenProgId`, `splToken2022ProgId` | Canonical Solana System, SPL Token v1, and Token-2022 program IDs. |
| `SPL_TOKEN_SIZE` (`165`), `SPL_MINT_SIZE` (`82`), `SPL_TOKEN_{MINT,OWNER,AMOUNT,DELEGATE_OPT,DELEGATE,STATE,IS_NATIVE,DELEGATED_AMT,CLOSE_OPT,CLOSE_AUTH}_OFF` | Exact SPL Token v1 byte offsets. |
| `STACK_MEM_LO`, `STACK_MEM_HI` (`0x300000000`), `ACC_MEM_LO` (`0x400000000`) | Standard sBPF memory-region boundaries. |
| `readPubkey s p`, `writePubkey s p pk`, `accKey s acc`, `accOwner s acc` | 32-byte pubkey accessors. |
| `splBalance s tok`, `splMint s tok`, `splOwner s tok`, `splState s tok` | Real SPL Token v1 field accessors over `AccountView`. |
| `u64_add_toNat_noWrap`, `u64_sub_toNat_noWrap`, `u64_add_ge_self_iff` | Exact no-wrap `UInt64` arithmetic bridges. |
| `inSpan base len x`, `inSpanNat base len x`, `spansDisjoint b1 l1 b2 l2`, `memEqRange m1 m2 base len`, `memEqOutside m1 m2 R` | Byte-span predicates & frame algebra. |
| `mem_writeU{8,16,32}_outside`, `mem_writeU64_outside_span`, `mem_writePubkey_outside_span` | Raw byte preservation outside a written span. |
| `readU{8,16,32,64,Pubkey}_eq_of_memEqRange`, `readU64_writeU64_disjoint_span`, `readPubkey_writePubkey_same` | Kernel-clean read-over-write & range congruence lemmas. |

---

## 2. `LeanSVM.Verify.Pure`

| Symbol | Purpose |
|---|---|
| `PureM m` | `∀ s a s', m s = .ok a s' → s' = s`. |
| `PureM.{pure,fail,require,bind,seqRight,ite,dite,cond,natLoop}` | Structural closure combinators. |
| `PureM.{rawLoadU*,loadU*,checkedAdd64,checkedSub64,checkedMul64,pubkeyEq,requireSigner,requireWritable,requireNonDup,requireKeyEq,requireKeyNe,nextCursor,skipAccounts,parse0..8,parseStrict1..8,checkSystemProg,checkTokenProg,checkTokenOr2022Prog}` | Ready-made instances for every read-only `SolanaM` primitive & input parser. |

---

## 3. `LeanSVM.Verify.Specs`

| Symbol | Purpose |
|---|---|
| `LawfulMonad SolanaM`, `SolanaPS`, `WP SolanaM SolanaPS`, `WPMonad SolanaM SolanaPS` | `Std.Do` / `mvcgen` integration for `SolanaM`. |
| `triple_iff`, `triple_ok`, `triple_err`, `triple_succeeds` | Bridge between `⦃P⦄ m ⦃Q⦄` and `m s = .ok a s'` / `.err e s'`. |
| `{pure,fail,bind,require,rawLoadU*,loadU*,rawStoreU*,storeU*,checkedAdd64,checkedSub64,checkedMul64,pubkeyEq,pubkeyCopy,requireSigner,requireWritable,requireNonDup,requireKeyEq,requireKeyNe,addU64At,subU64At,stackAlloc,nextCursor}_ok_iff` | Bidirectional exact step lemmas (`↔`). |
| `mulDiv64_exists_ok_iff`, `mulDiv64Ceil_exists_ok_iff` | Exact iff-specs pairing `Math.mulDiv64*_ok_spec` and `Math.mulDiv64*_succeeds`. |
| `getClockSlot_ok_spec`, `getClockSlot_succeeds` | Clock sysvar safety + liveness + 40B stack frame. |
| `@[spec]` triples for `require`, `loadU*`, `storeU*`, `checked{Add,Sub,Mul}64`, `Math.mulDiv64`, `Math.mulDiv64Ceil`, `pubkeyEq`, `pubkeyCopy`, `require{Signer,Writable,NonDup,KeyEq,KeyNe}`, `addU64At`, `subU64At`, `stackAlloc`, `getClockSlot`, `AccountView.*` | Automatically picked up by `mvcgen`. |

---

## 4. `LeanSVM.Verify.Footprint`

| Symbol | Purpose |
|---|---|
| `WritesWithin R m`, `PreservesMeta m`, `PreservesStackSp m` | Write-footprint and metadata preservation predicates. |
| `WritesWithin.{weaken,of_pureM,of_pureM_any,pure,fail,require,bind,bind_union,seqRight,ite,dite,cond}` | Footprint composition combinators. |
| `WritesWithin.{frame,memEqRange_outside,readU8_outside,readU16_outside,readU32_outside,readU64_outside,readPubkey_outside,readU64_disjoint_span,readPubkey_disjoint_span}` | One-line frame preservation consequences. |
| `WritesWithin.{rawStoreU*,storeU*,addU64At,subU64At,pubkeyCopy,stackAlloc,setLamports,writeDataU*,zeroWords}` + `{mulDiv64,mulDiv64Ceil,getClockSlot}_stack_frame` | Primitive write footprints. |
| `StateAgreeOn R s1 s2`, `ReadsWithin R m`, `ReadsWithin.cross_market_noninterference` | Upward-monotone, `bind`-closed non-interference & cross-market isolation. |
| `forRange`, `forU64`, `forRange_invariant`, `forRange_triple`, `forRange_{pureM,writesWithin,readsWithin}`, `forU64_{invariant,writesWithin,readsWithin}`, `natCountdown_invariant` | Generic bounded-loop invariant rules (including `Std.Do` Hoare triple loop rule). |

---

## 5. `LeanSVM.Verify.Layout`

| Symbol | Purpose |
|---|---|
| `align8Mask_toNat`, `accStride_bounds` | Exact Solana 8-byte alignment & stride bounds (`88 + dataLen + 10240 + 8 ≤ stride`). |
| `SerializedAccSpec`, `ValidAccSlot`, `ValidSerializedInput`, `accPtr`, `afterAccsPtr`, `cursorAt` | Generic Solana sBPF v1 input-buffer specification for arbitrary `accs : List SerializedAccSpec`. |
| `ValidSerializedInput.{accPtr_toNat,nextCursor_at,cursorAt_valid,skipAccounts_valid,slots_disjoint,data_disjoint,slot_above_stack,parse1_valid..parse8_valid,requireNonDup_at}` | Exact pointers (up to 8 accounts), pairwise disjoint `[dataPtr, +dataLen+10240)` spans, zero wrap, non-dup check, and stack separation (`≥ ACC_MEM_LO > STACK_MEM_HI`). |
| `FieldSpan`, `FieldSpan.disjoint`, `FieldSpan.disjoint_sound`, `StructLayout.pairwiseDisjoint`, `StructLayout.pairwiseDisjoint_sound` | Declarative struct-field layout disjointness checked by `decide`. |
| `read{U64,U8,Pubkey}_write{U64,U8,Pubkey}_field_disj` | One-liner read-over-write preservation for distinct struct fields. |

---

## 6. `LeanSVM.Verify.Cpi`

| Symbol | Purpose |
|---|---|
| `memReadU64_eq_readU64`, `memWriteU64_eq_writeU64_mem`, `memWriteU64_outside`, `memReadU64_writeU64_{same,disjoint}`, `memEq32_iff_readPubkey`, `memIsZero32_iff_readPubkey`, `memZeroBytes_{outside,inside}`, `memCopyBytes_outside` | Clean bridges between `Runtime.lean` raw byte maps and `SvmState`. |
| `sysInvokeSignedC_preserves_caller_meta`, `sysInvokeSignedC_preserves_caller_frame`, `sysInvokeSignedC_preserves_foreign_account_data` | Universal Agave CPI isolation (quantified over ALL `cpiHandler`s): caller stack/metadata preserved, foreign-owned `data`/`data_len`/`owner` untouchable, foreign `lamports` non-decreasing. |
| `defaultCpiHandler_splTransferChecked_ok`, `defaultCpiHandler_splTransferChecked_succeeds` | General safety + liveness + exact balance transition & byte frame for SPL Token v1 `TransferChecked` (op 12). |
| `defaultCpiHandler_splInitializeAccount3_ok`, `defaultCpiHandler_splInitializeAccount3_succeeds` | General safety + liveness + dirty-buffer zeroing (`+72..165`) + exact mint/owner/state=1/amount=0 & byte frame for SPL Token v1 `InitializeAccount3` (op 18). |
| `defaultCpiHandler_systemTransfer_ok`, `defaultCpiHandler_systemTransfer_succeeds` | General safety + liveness + lamport conservation & frame for `SystemProgram::Transfer` (op 2). |
| `defaultCpiHandler_systemAllocate_ok`, `defaultCpiHandler_systemAssign_ok` | General safety + zeroing / owner-update frame for `SystemProgram::Allocate` & `Assign`. |
| `pdaDerive`, `pda3SeedsBytes`, `not_global_pda_injective` | Canonical SHA-256 PDA derivation + pigeonhole refutation proving global injectivity over `List UInt8` is false! |
| `pdaListDistinct`, `PdaListDistinct`, `pdaListDistinct_sound` | Decidable finite concrete PDA pairwise distinctness (`by decide`/`rfl`, ZERO crypto assumption!). |
| `PdaTargetSeedUnique`, `pda3_target_seed_unique` | Satisfiable fixed-target second-preimage uniqueness for ONE concrete deployed PDA (`seeds.length ≤ 512`, NOT refutable by pigeonhole; prefer `IsOffCurvePda` / `PdaListDistinct` wherever they suffice). |
| `IsOffCurvePda`, `UserSignersOnCurve`, `offCurve_ne_onCurve`, `offCurve_not_in_signers` | Ed25519 off-curve PDA vs on-curve user-signer separation (`pda ≠ user`, `pda ∉ signers`, ZERO hash assumption!). |

---

## 7. `LeanSVM.Verify.World`

| Symbol | Purpose |
|---|---|
| `executeTxn`, `executeTxn_preserves` | Atomic `SvmState` transaction wrapper (commit on `.ok ()`, full revert on `.err _`). |
| `dispatchTag`, `dispatchTag_preserves_of_handlers`, `parseAndDispatch_preserves` | Generic opcode-dispatch invariant preservation (handles unknown opcodes automatically). |
| `ChainAcct` (`splMint`, `splOwner`, `splAmount`, `splDelegateOpt`, `splDelegate`, `splState`, `isInitSplTokenV1`), `Chain`, `TxAccMeta` | Persistent account-database Solana state (no signer flags stored persistently). |
| `serializeTx`, `serializeTx_valid_input`, `serializeTx_isSigner_iff`, `serializeTx_resets_runtime`, `serializeTx_data_byte`, `serializeTx_ix_byte` | Per-tx serializer producing a fresh `SvmState` (resets `stackSp`, `txDataAllocated`, `cpiHandler`), PROVING `ValidSerializedInput` AND unforgeable `isSigner ≠ 0 ↔ key ∈ signers`! |
| `commitTx`, `commitTx_readOnly_eq`, `commitTx_single_writable`, `byteArrayReadU64_readByteArray`, `executeChainTxn`, `executeChainTxn_preserves` | Writes back ALL writable accounts in `metas` from `sPost` (propagating both program-owned state and CPI-mutated SPL/System accounts) and atomically reverts on `.err`. |
| `ExternalCannotSign`, `ChainStep` (`targetTx`, `tick`, `externalTx`), `ChainTrace`, `chainTrace_preserves`, `chainTrace_monotonic`, `externalTx_pda_vault_non_debit`, `chainTrace_real_handler_witness` | Account-database multi-tx trace model with unforgeable top-level on-curve signers, non-decreasing lamport credits to `progId`-owned accounts, derived PDA vault non-debit, arbitrary external mutations/donations/slot jumps, and a real `SolanaM` handler non-vacuity witness! |
| `VaultTransfer`, `netTransferDelta`, `VaultLedgerTrace`, `splBalance_preserved_of_writesWithin`, `vaultLedger_of_splTransferChecked_credit`, `vaultLedger_of_splTransferChecked_debit`, `vault_delta_eq_signed_transfers`, `vault_delta_single_credit`, `vault_delta_single_debit` | Generic token-ledger conservation + direct CPI → `VaultLedgerTrace` bridges: `Δ(splBalance vaultTok) = netTransferDelta transfers`. |

---

> **Imports:** `import LeanSVM.Verify` includes §8–13 (all `Typed*`, `TxCommitFrame`, `SvmPeel`), §17 `Token2022Specs`,
> §22 `HandlerAuto`, `ScopedPda`, and §26–§33 (`AgaveAuto`, `StructUpdateAuto`, `ConstructiveAuto`, `TxEnv`,
> `DispatchAuto`, `LoopAuto`, `AccountFrameAuto`, `SplTransferAuto`, `TxCommitAuto`). Standalone imports are
> §14 `MathAuto`, §15 `Hygiene`, §16 `FrameAuto`, §18 `ExecAuto`, §19 `PeelFrameAuto`, §20 `TxBuilderAuto`,
> §21 `WireAuto`, §23 `StructFrameAuto`, §24 `TxForward`, and §25 `SymExec`. Files: `LeanSVM/Verify/<Module>.lean`.

## 8. `TypedStruct` — `svm_struct`

`svm_struct Name where | f : u8|u16|u32|u64|pubkey (@ off)?` (sequential layout if `@` omitted; `decide`-checked).

| Generated symbol | Purpose |
|---|---|
| `Name`, `Name.size`, `Name.fOff`, `Name.fieldSpans`, `Name.fieldSpans_disjoint`, `Name.fieldSpans_fit` | Pure record, byte size, per-field offset `abbrev`s, `FieldSpan` list + static disjointness/fit proofs (replaces hand-written `*_offsets_rfl`). |
| `Name.read s base`, `Name.readBytes ba`, `Name.toTypedArraySlot`, `Name.write`, `Name.write_writesWithin` | Pure-record readers (state / `ByteArray`), array-slot codec, whole-struct writer. |
| `Name.get_f`, `set_f`, `add_f`/`sub_f` (u64), `ptr_f`/`copy_f`/`eq_f`/`require_f`/`require_ne_f` (pubkey) | Zero-overhead `@[inline]` `SolanaM` accessors. |
| `Name.get_f_ok_iff` and `SvmPeel.PureOp (Name.get_f base)` | A successful getter returns `(Name.read s base).f` and preserves `s`. The generated instance lets `svm_peel` and `svm_peel_all` peel any getter, including `pubkey`. |
| `Name.read_after_set_f`, `read_after_add_f`, `read_after_sub_f`, `read_after_copy_f`, `set_f_writesWithin`, `require_f_ok_iff`, `require_ne_f_ok_iff` | Pure-record refinement. Write lemmas take `hv : SpanValid base Name.size`. |
| `Name.set_f_memStackOr`, `set_f_memStackOr_struct`, `set_f_stackSp`, `set_f_preserves_meta`, `set_f_succeeds` | Auto-generated per-field (`u8`/`u16`/`u32`/`u64`/`pubkey`) write-frame (`MemStackOr`), `stackSp`/meta preservation, and forward totality + readback (`∃ s', set_f … = .ok () s' ∧ read s' = …`). |
| `Name.read_eq_of_mem_agree`, `read_eq_of_memStackOr`, `read_eq_of_structMemWrites`, `readBytes_eq_read_pre`, `readBytes_commitTx` | Framing across `AccMemUnchanged` / `MemStackOr` / disjoint struct writes and `serializeTx`/`commitTx` byte readback. |
| `Name.read_congr`, `read_of_{memEqOutside,writesWithin,disjoint_write}` | Frame `Name.read` field-free. |
| `Name.set_f_read`, `set_f_writesWithin_field` | Record update after `set_f`; field-precise write footprint. |
| `Name.zero`, `zeroWords_read`, `zeroInit` | All-zero record; readback after `CPI.zeroWords p 0 (size >>> 3)`. |
| `svm_struct_congr [h₀, …]`, `svm_struct_congr using [h, …]` | Record equations; [§27](struct-update-auto.md). |
| `loadPubkeyAt`, `storePubkeyAt`, `{storeU8,…,storePubkeyAt}_at_spec`, `*_writesWithin`, `readU*_after_write`, `readU*_eq_of_accUnch`, `SpanValid` | Generic building blocks the macro uses. |

## 9. `TypedAccounts` — `svm_accounts`, `check*`, `unpack*`

| Symbol | Purpose |
|---|---|
| `svm_accounts N (dupErr := E) where \| slot : attr, …` | 1..8 slots; attrs `signer`, `writable`, `executable`, `owned <size>`, `magic <u32>`, `uninit`, `dup_of <slot>`, each with optional `err <code>`. Generates `N.unpack` (handler-side), `N.Bundle`, `N.unpack_sound`. |
| `checkSigner`, `checkWritable`, `checkExecutable`, `checkOwned`, `checkMagic`, `checkOwnedMagic`, `checkUninit`, `checkUninitErr` | Manual runtime slot checks (custom `err`). |
| `unpack1..unpack8`, `unpackK_bundle`, `parse1..8_bundle`, `mkStrictBundle`, `mkCanonBundle` | Strict (reject dups) / canonical (resolve dups) unpackers → `TxSlotBundle`. |
| `TxSlotBundle.{lift_progId,lift_read_keyPtr,lift_checkSigner,lift_checkWritable,lift_checkExecutable,lift_checkOwned,lift_checkMagic,lift_checkOwnedMagic,lift_checkUninit_err,lift_disj_data,data_disj_keyPtr}` | One-call lifts from runtime check success to key ∈ signers / writable meta / owner / magic / disjoint data spans. |

## 10. `TypedArray` / `TypedArrayExt` — fixed-stride arrays

| Symbol | Purpose |
|---|---|
| `slotAddr base idx stride`, `ArraySlotFrame` (`tailFrame`) | Slot addressing + geometry. |
| `TypedArraySlot α`, `readElem`, `writeElem`, `arrayView`, `arraySnapshot`, `readElem_writeElem_self`, `readElem_writeElem_ne`, `arrayView_writeElem`, `arraySnapshot_writeElem` | Typed codec; writing slot `i` leaves all `j ≠ i` and outside bytes untouched. |
| `forEachSlot`, `foldSlots`, `findFirstSlot` | Bounded typed loops (invariant, `MemStackOr`/`WritesWithin`, `SvmCpiPres`/`SvmMetaPres`, functional specs). |
| `updateSlotField`, `updateSlotFieldU8/16/32/64`, `addSlotFieldU64`, `subSlotFieldU64`, `copySlotFieldPubkey`, `slotFieldWrite_preserves_other_slot(s)`, `slotFieldWrite_preserves_other_fields`, `arrayView_after_slotFieldWrite`, `arraySnapshot_after_slotFieldWrite` | In-place single-field slot mutation. |
| `findFirstSlotEarly` (+ `_pureM`, `_memStackOr`, `_cpiPres`, `_metaPres`, `_spec`) | True early-exit scan (returns index or `count`). |
| `zeroWordsRun`, `zeroWords_{metaPres,cpiPres,spec}`, `zeroInit_all_zero_fields`, `zeroInit_all_zero_fields_div8` | Zero-wipe init bridge for any `svm_struct` with `size % 8 = 0`. |

## 11. `TypedCpi` / `TypedCpiExt` — CPI framing

| Symbol | Purpose |
|---|---|
| `cpi_preserves_other_slots`, `TxSlotBundle.hdr_unchanged_of_inDirtyDataSlots`, `TxSlotBundle.slot_unchanged_of_memStackOr`, `TxSlotBundle.arraySnapshot_of_unchanged` | Callee-writable slots confined to `dirty` ⟹ every other slot (header + data) byte-identical. |
| `splTransferCheckedSigned_{preserves_struct,preserves_array,bundle_frame,bundle_preserves_struct}`, `splTransfer_{preserves_struct,preserves_array}`, `systemTransfer_{ok,preserves_struct,preserves_array}` | SPL `TransferChecked` (± PDA seeds) and `SystemProgram::Transfer` frames over structs/arrays/bundles. |
| `checkSystemProgWithErr`, `checkTokenProgWithErr` (+ `TxSlotBundle.lift_checkTokenProgWithErr` / `lift_checkTokenProg_ext` lifters) | Pin canonical System / SPL Token program IDs with custom error. |
| `getClockSlotWithErr`, `getClockSlotWithErr_ok_iff`, `getClockSlotWithErr_preserves_bundle` | Typed `Clock.slot`. |
| `TxSlotBundle.{systemAllocateSigned,systemAssignSigned,tokenInitializeAccount3}_bundle_frame` (+ `_preserves_struct/_array`) | Vault-creation CPI frames (namespace `TxSlotBundle.`). |
| `callExternalSigned`, `callExternalSigned1/2/3`, `TxSlotBundle.callExternalSigned_bundle_preserves_other_slots` | Arbitrary external callee (matcher) with writable mask; discharges `hWrtConfined`. |

## 12. `TypedIx` / `TypedTrail` / `TypedMath` / `TypedProgram`

| Symbol | Purpose |
|---|---|
| `ixRequireMinLen`, `ixReadU8/U16/U32/U64/OptU8/OptU64/Pubkey` (+ `_ok_iff`, `PureM`, `MemStackOr`) | Wrap-free instruction-data decoders; serialized-`ixData` readback lemmas. |
| `IxData`, `nthCursorAt`, `isNonDupAcc`, `unpackTrailPrefix`, `parseStrict{1..7}Trail` (+ `ValidSerializedInput.parseStrictNTrail_ok`, `parseStrictNTrail_bundle`), `walkAccountsLoop`(`_spec`, `_pure_spec`), `findAccountInTrail`(`_spec`, `_memStackOr_spec`) | Prefix + trailing-account cursor unpackers & loops. |
| `checkedAdd64Err`, `checkedSub64Err`, `satSub64`, `satAdd64`, `minU64`, `maxU64`, `requireLe64/Lt64/Ne64/Pos64` | Custom-error checked/saturating ops & guards (all with `PureM`/`_ok_iff`). |
| `mulDivFloor64`, `mulDivCeil64`, `bpsFloor64`, `bpsCeil64`, `clampMove64`, `kAddClamped64`, `kSubClamped64`, `kUpdate64`, `biasedDelta64` | Pro-rata/bps (`bpsFloor ≤ bpsCeil ≤ bpsFloor + 1`), biased index (`K_ZERO = 2^62`), clamped moves (`\|newP-oldP\| ≤ oldP*maxBps/10000`); waterfall conservation lemmas. |
| `TypedStructCodec`, `svm_codec S`, `TypedStructArray` (header + N slots in one account) | Uniform pure-record codec; header/slot/cross-slot disjointness + readback. |
| `readIxTag`, `readIxU8`, `readIxU64`, `dispatch2..dispatch6`, `svm_dispatch op with \| t => h …` | Opcode dispatch (unknown tag → `Err.invalidInstructionData`). |
| `splTransferCheckedSigned_bundle_preserves_{struct_read,structArray}`, `splTransfer_bundle_preserves_{slot,struct_read,structArray}`, `splTransfer_bundle_commitTx`, `lift_checkTokenProg` (root-level) | SPL-CPI ⟷ `svm_struct` bridges. |

## 13. `TxCommitFrame` & `SvmPeel`

| Symbol | Purpose |
|---|---|
| `TxSlotBundle`, `TxCommitFrame.{dirtyKeys,dirtyData,CoversAbsentWritable,WritableSlot,SlotDisjoint,slotDisjoint}` | Serialized-slot bundle + dirty-set vocabulary. |
| `TxCommitFrame.{Frame,DataFrame,SlotReadback,readback_of_header,of_memStackOr,accts_unchanged_of_memStackOr}` | Account-DB frame (`Frame.acct_unchanged/slot_unchanged/metadata_unchanged`) and exact committed-slot readback. |
| `handler_lift_cpiFree`, `handler_lift_cpiFree_withCpi` | CPI-free handler memory spec ⟹ `DataFrame`. |
| `TransferSlots`, `TransferFrame`, `splTransfer_of_memStackOr`, `splTransferSigned_of_memStackOr`, `handler_lift_splTransfer` | Handler with one SPL `TransferChecked` ⟹ exact source/destination amounts + `authority ∈ signers`. |
| `AgaveConstructiveStep.{ofBounds,ofChainDataBounded,target_of_ok,target_of_ok_with_frame}` | Build bundles from chain bounds; successful entrypoint ⟹ `ProgramAgaveStep` + frame. |
| `SvmPeel.PureOp` (+ `instBind/instIte/instDite/inst<Prim>`) | Instance-resolved purity of `do`-prefixes. `svm_struct` provides an instance for each generated `get_f`. |
| `SvmPeel.bind_pureM_ok`, `bind_require_ok`, `bind_{load,rawLoad,store,rawStore}U{8,16,32,64}_ok`, `bind_{dataLen,isSigner,isWritable,pubkeyEq}_ok`, `bind_checked{Add,Sub}64_ok`, `bind_ite_{require,pureM,unit}_ok`, `ite_jp_{require,pureM,unit}_ok` | One-step peel lemmas; `ite_jp_*` = do-notation join-point `if`. |
| `svm_peel_step h`, `svm_peel h`, `svm_peel_all h` | Peel one linear step, one step with branching, or all linear steps, respectively. |

Use the generated `Name.get_f_ok_iff` to recover the record field from the successful getter equation left by the generic `PureOp` step.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SvmPeel

svm_struct Vault where
  | owner : pubkey

example (p : Ptr) (s s' : SvmState) (next : Pubkey → SolanaM Unit)
    (h : (Vault.get_owner p >>= next) s = .ok () s') :
    next (Vault.read s p).owner s = .ok () s' := by
  svm_peel h
  simp_all only [Vault.get_owner_ok_iff, and_true]
```

On very long handlers, peel helper `do`-blocks individually or rewrite with the specific `bind_*_ok` lemma to stay under default heartbeats. `LoopFrame`'s `svm_peels` remains available for loop bodies.

## 14. `MathAuto` (`import LeanSVM.Verify.MathAuto`)

| Symbol | Purpose |
|---|---|
| `u64_arith` | Tactic: `UInt64` goal/hyps → `Nat` (+ range facts) → `omega`. |
| `toNat_add_eq`, `toNat_sub_eq`, `toNat_mul_eq`, `toNat_div_eq`, `le_iff_toNat`, `lt_iff_toNat`, `eq_iff_toNat`, `u64_max_eq` | Wrap-free `toNat` bridges. |
| `checkedAdd64_lift`, `checkedSub64_lift`, `checkedMul64_lift`, `mulDiv64_lift`, `mulDiv64_lift_fast`, `mulDiv64Ceil_lift` | `.ok` ⟹ exact `Nat` result + no-wrap/floor/ceil sandwich + state facts. |
| `mulDiv64CeilSat`, `mulDiv64CeilSat_toNat`, `mulDiv64CeilSat_exact_iff` | Pure saturating ceil mulDiv; exact iff `a*b ≤ (2^64-1)*d`. |
| `MathSpecs.ceilDiv`, `ceilDiv_eq`, `le_ceilDiv_mul`, `ceilDiv_mul_lt`, `floorDiv_le_ceilDiv`, `ceilDiv_le_floorDiv_add_one`, `ceilDiv_mono`, `ceilDiv_le_iff`, `ceilDiv_mul_self` | Ceiling/floor algebra. |
| `prorata_floor_trunc`, `prorata_floor_ge`, `prorata_floor_value` | Pro-rata floor shares never exceed deposit. |
| `ratio_preserved_add`, `ratio_preserved_sub` | `M*b ≤ a*S` preserved under floor-mint / ceil-burn. |
| `bleed_le_one`, `bleed_zero_of_dvd`, `bleed_eq_one_of_mod_pos`, `bleed_eq_zero_iff`, `bleed_units_le`, `bleed_mulDiv_le_one` | Ceil-vs-floor ADL/rounding bleed bounds (≤ 1 unit per op). |

## 15. `Hygiene` (`import LeanSVM.Verify.Hygiene`)

| Symbol | Purpose |
|---|---|
| `Hygiene.auditNamespace "Prefix."` | `MetaM` audit of every theorem under the prefix: 0 unconstrained/unused existentials; axioms strictly `[propext, Classical.choice, Quot.sound]`. Throws on violation. |
| `Hygiene.checkRecordLinkage`, `auditRecordLinkage`, `auditRecordLinkageMulti` | Every non-exempt witness-record field is projected by the validator(s). |
| `Hygiene.auditWitnessStructures nsPrefix structNames` | Existentially-quantified witness records must constrain every field. |

Use universal symbolic proofs for `SolanaM` and dispatch execution. Reserve `decide` for small closed facts and keep default heartbeat and recursion limits. Run `lake build --wfail`.

## 16. `FrameAuto` (`import LeanSVM.Verify.FrameAuto`)

Standalone import (not in `import LeanSVM.Verify`); imports `TxCommitFrame` + `Hygiene`. Namespace `LeanSVM.Verify.FrameAuto`.

| Symbol | Purpose |
|---|---|
| `CommitCoverage b dirty`, `CommitCoverage.covers`, `CommitCoverage.{fullBundle,materialized,materialized_facts,full_nonDup}` | Dirty keys cover absent-writable slots `commitTx` materializes ⟹ `CoversAbsentWritable`. |
| `CleanAccounts b dirty sPost` | `commitTx` leaves `accts key` unchanged for `key ∉ dirtyKeys b dirty`. |
| `lift_data_commit` | `MemStackOr sPre sPost (dirtyData b dirty)` + `hw` + `CommitCoverage` ⟹ `CleanAccounts ∧ ∀ i ∈ dirty, SlotReadback b sPost i`. |
| `lift_spl_commit` | Handler with one `CPI.tokenTransferChecked` ⟹ `TransferFrame ∧ b.key slots.authority ∈ signers`; `CommitCoverage b (source :: destination :: dirty)`, source/dest `∉ dirty`. |
| `slotSize`, `WithinSlot`, `slots_disjoint`, `slot_base_span`, `slot_subspan`, `slot_data_subspan`, `slot_data_span`, `slot_spanValid`, `account_stack_disjoint`, `fields_disjoint`, `base_field_disjoint`, `header_end_lt`, `not_dirtyData_of_clean_slot` | Serialized-slot span geometry. |
| `keyPtr_noWrap`, `ownerPtr_noWrap`, `dataPtr_noWrap`, `lamportsOffset_noWrap`, `dataLenOffset_noWrap` | Header pointer arithmetic does not wrap (`a.toNat + 88 < 2^64`). |
| `MemStackOr.{trans_union,weaken_or,readU8_disjoint,readU64_disjoint,readPubkey_disjoint,readStruct_disjoint}` | Framing reads through `MemStackOr` (re-exported to `LeanSVM.Verify.MemStackOr`). |
| `storeU64_preserves_other_field`, `storeU8_preserves_other_field`, `storePubkey_preserves_other_field`, `addU64At_frame`, `subU64At_frame` | Single-field write preserves a disjoint fitting field (`AccMemUnchanged`). |
| `svm_disj` | Tactic: `spansDisjoint`, `¬ inSpan`, `¬ dirtyData b dirty x`. Works cleanly with `Fin` slot indices + local `nonDup`/`≠` hyps; bare `Nat` slot literals may need an explicit `Fin` index. |
| `svm_frame` | Tactic: `AccMemUnchanged`, `MemStackOr` union/trans/weaken, read equalities (`readU8/readU64/readPubkey`, `TypedStructCodec.read`, `svm_struct` reads). |

## 17. `Token2022` and `Token2022Specs`

| Symbol | Purpose |
|---|---|
| `findExtensionOffset`, `findExtensionOffset_ok_iff` | First matching TLV payload offset, or zero when absent. Success validates the complete initialized TLV region and preserves state. |
| `requireSafeMintTlv`, `requireSafeMintTlv_rejects` | Extended mint type and canonical owner check. A reachable `ExtensionAt` with a rejected type prevents success. |
| `requireTransferringFlag`, `requireTransferringFlag_spec` | Canonical token account owner, account type, and the one-byte `TransferHookAccount` payload equal to one. All three guards have `PureOp` instances. |
| `EXECUTE_DISCRIMINATOR`, `INIT_EXTRA_ACCOUNT_METAS_DISCRIMINATOR`, `writeExtraAccountMeta` | Official little-endian discriminators and 35-byte packed meta writer. `INIT_EXTRA_META_LIST_DISCRIMINATOR` hashes the alternate spelling ending in `meta-list`. |
| `systemAllocateWithSeeds`, `systemAssignWithSeeds` | Sign a System CPI with one PDA and 1–16 C `(pointer, length)` seed descriptors. |
| `writeTransferExtraAccount`, `splTransferCheckedWithExtra` | Forward up to 32 resolved trailing metas with explicit CPI privileges. The authority can use a transaction signature or one PDA signer group. |

`Examples.TypedTransferHook.SetConfigAccounts` takes the signer, the mint, the writable validation PDA, and the System Program. For initialization, fund the PDA to rent exemption and sign with the mint authority. The instruction data is `SET_CONFIG_DISCRIMINATOR`, maximum transfer as a little-endian `u64`, then a pause byte. The stored authority signs subsequent updates.

## 18. `ExecAuto` (`import LeanSVM.Verify.ExecAuto`)

Standalone import (forward dual of `SvmPeel`); namespace `LeanSVM.Verify.ExecAuto`.

| Symbol | Purpose |
|---|---|
| `ExecOk m s P`, `ExecOk.{of_eq,pure,bind,bind_of_eq,congr,mono,ite_true,ite_false,ite,dite,require,of_pureOp,forRange}` | Forward totality + postcondition (`∃ r s', m s = .ok r s' ∧ P r s'`) and compositional rules. |
| `ExecFramed m s W P`, `ExecFramed.{toExecOk,of_eq,of_writesWithin,pure,mono,bind,weaken,bind_union,of_pureOp,require,ite,stackRoom}` | Forward totality threading `MemStackOr s s' W` and `s'.stackSp = s.stackSp` (plus `StackRoom` preservation). |
| `exec_{rawLoad,load,rawStore,store}U{8,16,32,64}`, `exec_{load,store}Pubkey`, `exec_pubkeyCopy`, `exec_zeroWords` | Primitive memory forward execution with exact value, `MemStackOr` write span, `stackSp`, and readback. |
| `exec_checked{Add,Sub,Mul}64`, `exec_{add,sub}U64At`, `exec_mulDiv64`, `exec_mulDiv64Ceil` | Exact arithmetic forward execution (`toNat`, floor/ceil sandwich, `StackRoom` budget). |
| `exec_forRange`, `exec_forU64`, `exec_forRange_budgeted`, `exec_forU64_budgeted`, `exec_readStruct`, `exec_writeField` | Bounded forward loop induction and typed struct forward read/write. |
| `svm_step`, `svm_exec` | Tactics advancing an `ExecOk` (or equivalent `∃ r s', … = .ok r s' ∧ …`) goal by one or all straight-line monadic steps. |

## 19. `PeelFrameAuto` (`import LeanSVM.Verify.PeelFrameAuto`)

Standalone import (imports `FrameAuto`, `SvmPeel`, `Hygiene`); namespace `LeanSVM.Verify.PeelFrameAuto`.

| Symbol | Purpose |
|---|---|
| `SvmPeel.PureOp` instances (`instParse0..9`, `instParseIxOnly`, `instParseStrict1..8`, `instUnpack1..8`, `instCheck*`, `instPubkeyIsZero`, `instRequireKeyEq/Ne`, `instReadIx*`) | Automatic `svm_peel` / `svm_peel_all` peeling across all input parsers, account checks, and pubkey/ix helpers. |
| `svm_peel_step_ext`, `svm_peel_ext_all`, `bind_{pubkeyIsZero,requireKeyEq,check*,readIx*}_ok` | O(1) head-dispatched extended peel tactics and single-step bind peel lemmas. |
| `StructFrame2`/`3`/`4`, `StructFrame*.of_bundle`, `unionSpan2`/`3`/`4` | Disjoint multi-struct memory frames (`SpanValid` + pairwise `spansDisjoint`), directly constructible from `TxSlotBundle`. |
| `FrameCtx2`/`3`/`4` (`.refl`, `.trans`, `.stackOnly`, `.stackOnly_mem`, `.upd1..4`, `.upd*_field`, `.preserves_outside`, `.preserves_other_struct`) | Stateful multi-struct readback + `MemStackOr` threading across updates and stack-only steps. |
| `StackRoom`, `StackStep` (`.refl`, `.trans`, `.mono`, `.of_sp_eq`, `.room_after`, `.of_pureM`) | Composable stack-budget accounting (also exported under `LeanSVM.Verify.MathSpecs`). |
| `pubkeyCopy_{memStackOr,stackSp,stackStep,preserves_outside}`, `zeroWords_{memStackOr,memStackOr_span,stackSp,stackStep,preserves_outside}` | Reusable framing lemmas for `CPI.pubkeyCopy` and `CPI.zeroWords`. |

## 20. `TxBuilderAuto` (`import LeanSVM.Verify.TxBuilderAuto`)

Standalone import (imports `ExecAuto`, `FrameAuto`, `Hygiene`); namespace `LeanSVM.Verify.TxBuilderAuto`.

| Symbol | Purpose |
|---|---|
| `mkMetas`, `mkMetas_nodup`, `agaveTxBounds_of_slot_sizes`, `mkBundle` | Constructive distinct-key `TxAccMeta` list, `AgaveTxBounds`, and `TxSlotBundle` builders. |
| `ixSlice`, `parseIxOnly_ok`, `parse1_ok`..`parse8_ok`, `nextCursor_chain_ok`, `slotHeader`, `readStruct`, `readIxByte`, `readIxWord`, `serializeTx_stackRoom`, `stackRoom` | Exact `serializeTx` parser, header, struct, ix, and initial `StackRoom` readbacks on a `TxSlotBundle`. |
| `agaveStep_of_execOk`, `agaveStep_of_execFramed`, `agaveTrace_snoc`, `agaveTrace_snoc_execFramed`, `agaveTrace_cons_execFramed` | Lift `ExecOk` / `ExecFramed` straight into `ProgramAgaveStep` / `ProgramAgaveTrace` with `CleanAccounts` + `SlotReadback`. |
| `mkIx1`, `mkIxU8`, `mkIxU8U64`, `mkIxU8U64U64`, `byteArrayReadU8` | Constructive instruction-data builders with `@[simp]` byte/word readback lemmas. |
| `mkChainAcct`, `putChainAcct`, `putChainAcct_lookup_of_ne`, `setStructBytes`, `setStructBytes_readStruct`, `mkStructChainAcct`, `mkStructChainAcct_readStruct` | Account-database `ChainAcct` & typed-struct byte-buffer builders. |

## 21. `WireAuto` (`import LeanSVM.Verify.WireAuto`)

Standalone import (imports `FrameAuto`, `TypedCpi`, `SplTokenSpecs`, `Hygiene`); namespace `LeanSVM.Verify.WireAuto` (CPI-buffer framing lemmas under `WireAuto.CpiBufAuto`).

| Symbol | Purpose |
|---|---|
| `MultiSlotPost`, `SlotSpec`, `DirtySlotSet.commit`, `commit_dirty_and_clean`, `CleanView`, `lift_data_open` | Multi-slot commit lift yielding `CleanAccounts` + per-slot `SlotReadback`/`codec.readBytes` (or open `CleanView` without coverage). |
| `commitCoverage_of_{readonly_or_mem,writable_present,present,slots}`, `CommitCoverage.mono` | Generic `CommitCoverage` builders for arbitrary `List (Fin n)` dirty sets. |
| `MemStackOr.{to_dirty,chain_dirty,chain_dirty_mem,stack_then,then_stack}`, `dirtyData_subset_of_mem` | Multi-phase `MemStackOr` chaining & `dirtyData` widening (re-exported under `LeanSVM.Verify.MemStackOr`). |
| `inAccMem`, `inAccMem_{sub,hdr_*,data,data_field,slot}`, `stackOnly_preserves_accMem`, `Avoids.{none,span,or,spans₂,spans₃,spans₄,clean_slot}` | CPI stack-buffer & disjoint-span account-memory framing (`CpiBufAuto`). |
| `accMemUnchanged_outside_writes`, `readU{8,16,32,64}_outside_writes` | Generic read framing across `MemStackOr` + `Avoids` without manual `mem_writeU64_outside_span` chains. |
| `svm_dirty_sub`, `svm_acc_read`, `svm_wire_commit` | Tactics for dirty-set inclusion, multi-hop account read/header equalities, and full `commitTx` lifting. |

## 22. `HandlerAuto` (`import LeanSVM.Verify.HandlerAuto`; also pulled in by `import LeanSVM.Verify`)

Namespace `LeanSVM.Verify.HandlerAuto` (imports `PeelFrameAuto`, `TypedStruct`, `MonadPres`, `Cpi`, `Hygiene`). Zero program-specific logic.

| Symbol | Purpose |
|---|---|
| `MemBelowBoundOr bound s s' W`, `MemBelowSpOr s s' W` (`bound := s.stackSp.toNat`) | `∀ x, ¬ (x.toNat < bound ∨ W x) → s'.mem x = s.mem x`: everything at/above the live `stackSp` outside `W` is unchanged (stronger than `MemStackOr`, bound `STACK_MEM_HI`). |
| `MemBelowBoundOr.{refl,weaken,mono_bound,trans_same,trans,of_acc,of_stackOnly,of_writesWithin,span_below,span_sub}` | Algebra. `trans` yields bound `max b1 b2` and footprint `W1 ∨ W2`; `of_stackOnly` takes a footprint that is itself `x < bound`. |
| `MemBelowBoundOr.{read_eq_of_disj,readU8/16/32/64_eq_of_disj,readPubkey_eq_of_disj,readStruct_eq_of_disj}` | Readback of a span at/above the bound and disjoint from `W` (`s'.readU64 p = s.readU64 p`, `c.read s' p = c.read s p`). |
| `MemBelowSpOr.{refl,weaken,trans,trans_same,trans_anchor,of_acc,of_stackOnly,to_memStackOr,read_eq_of_disj,readU*_eq_of_disj,readPubkey_eq_of_disj,readStruct_eq_of_disj}` | Sp-anchored forms (dot-notation friendly). `trans`/`trans_same` need `s'.stackSp.toNat ≤ s.stackSp.toNat`; `to_memStackOr` needs `s.stackSp.toNat ≤ STACK_MEM_HI.toNat`. |
| `{rawStore,store}U{8,16,32,64}_belowBound` / `_belowSp` | Primitive steps: `MemBelowBoundOr/SpOr s s' W ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot`. Hypothesis `hSub : ∀ x, inSpan p n x → x.toNat < bound ∨ W x` (use `MemBelowBoundOr.span_below` for a buffer below `bound`, `span_sub` for a span inside `W`). **Prove `_belowBound` with `bound := s0.stackSp.toNat` for writes into a buffer allocated after `s0`** (the buffer is below `s0.stackSp` but not below the intermediate state's `stackSp`). |
| `addU64AtErr_belowBound/_belowSp`, `subU64AtErr_belowBound/_belowSp` (state over `subU64At … errCode`; there is no separate `subU64AtErr` def), `pubkeyCopy_{belowBound,belowSp,slot}`, `zeroWords_{belowBound,belowSp,slot}` | Checked in-place arithmetic, 32-byte copy, word zeroing. |
| `stackAlloc_belowSp` (`size.toNat + 7 ≤ s.stackSp.toNat` ⇒ `s'.stackSp.toNat ≤ s.stackSp.toNat ∧ MemBelowSpOr s s' (fun _ => False) ∧ …`), `stackAlloc_stackStep`, `stackAlloc_buf` (8-aligned size: `p = s'.stackSp`, `p.toNat + size.toNat = s.stackSp.toNat`), `mulDiv64_belowSp` (needs `8 ≤ s.stackSp.toNat`) | Stack-pointer-moving helpers; room hypotheses prevent `UInt64` underflow. |
| `cpi_belowBound`, `cpi_belowSp`, `sysInvokeSignedC_belowSp` | Stack-buffer CPI setup (`WritesWithin (inSpan p w) m` + `PreservesStackSp` + `PreservesMeta`); the invoke itself with abstract `W ⊇ {x ≥ STACK_MEM_HI}` and the `preserves_caller_frame` account-above-stack side condition. |
| `StepFrame W s s'` (`mem : MemBelowSpOr s s' W`, `spLe`, `slotEq`) | One-contract bundle for a step or chain. |
| `StepFrame.{refl,trans,weaken,trans_anchor,to_memStackOr,room_mono,room_of_spent,of_step,of_pureM,of_rawStoreU8,of_rawStoreU64,of_storeU8,of_storeU16,of_storeU32,of_storeU64,of_addU64AtErr,of_subU64AtErr,of_pubkeyCopy,of_zeroWords,of_stackAlloc,of_mulDiv64,of_sysInvokeSignedC,of_if,of_cond,read_disjoint,readU64_disjoint}` | Constructors/composition. `trans_anchor` frames the 2nd step against the FIRST state's `stackSp` (alloc-then-store). `room_mono` needs `need ≤ s'.stackSp.toNat`; `room_of_spent` uses `StackStep`. `of_if`/`of_cond` need both branches to give `StepFrame W`. |
| `StackOnlyStep s s'` (`frame : StepFrame (fun _ => False) s s'`), `.{to_stepFrame,of_stepFrame,to_stepFrameW,refl,trans,preserves_above,preserves_acc,to_memStackOr}` | `W = ∅` steps: all memory at/above the old `stackSp` (hence all account memory, given `stackSp ≤ STACK_MEM_HI`) is preserved. |
| `svm_peel_fast_step h`, `svm_peel_fast h` (= `repeat svm_peel_fast_step h`), `peelFastTable`, `PeelKind` | Head-dispatched peel: one hash-table lookup on the head constant of the leading `>>=` action, **no `first | …` backtracking, no typeclass-search fallback**; unknown head makes `svm_peel_fast_step` fail loudly (`svm_peel_fast` stops there). Keeps every guard as `hg` (`require` condition, `checkExecutable`/`checkSigner`/`checkOwned`/… payload) and every parser result equation as `hp`. Heads: `SolanaM.require/pure`, `Pure.pure`, `loadU*`, `rawLoadU*`, `AccountView.{dataLen,isSigner,isWritable,isExecutable,lamports,nextCursor}`, `pubkeyEq`, `pubkeyIsZero`, `requireKey{Eq,Ne}`, `check{Signer,Writable,Owned,Executable,SystemProg,TokenProg}`, `checked{Add,Sub,Mul}64`, `Math.mulDiv64` (split, new state `s1`), `parseIxOnly`, `parseStrict1..8`, `parse0..9`, `unpack1..8`, `log64`, `sysLogComputeUnits`. |
| `bind_{solanaPure,purePure,isExecutable,lamports,checkedMul64,sysLogComputeUnits,log64}_ok` | Peel lemmas behind the table. |
| `if_op_dispatch`, `if_op_dispatch_pos`, `if_op_dispatch_neg`, `opDispatch`, `opDispatch_nil`, `opDispatch_cons`, `opDispatch_ok` | Multi-opcode `if op == k then h_k else …` splitting for any `[BEq ι] [LawfulBEq ι]` opcode type; `opDispatch` is the data form of an arm table. |

Related fixes: `PeelFrameAuto.bind_checkExecutable_ok` and the `svm_peel_ext_all` `checkExecutable` arm now keep the guard (`hg : s.readU8 (acc + ABI.accIsExecutableOffset) ≠ 0`); parse/unpack arms keep `hp`. `Hygiene` rejects arithmetic tautologies closed by a bounded `omega` (`∃ x, x % 2 < 2`) and unused proof binders over closed tautologies (`∃ _h : 0 = 0, True`). `WireAuto.CleanView` is `acctOrEmpty`-level; `CleanAccounts` is exact `accts` equality and needs `CommitCoverage`.

```lean
import LeanSVM.Verify.HandlerAuto
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerAuto
example (acc : AccountView) (s s' : SvmState)
    (h : (do checkExecutable acc 7; storeU8 acc 0 1 : SolanaM Unit) s = .ok () s') :
    s.readU8 (acc + ABI.accIsExecutableOffset) ≠ 0 := by
  svm_peel_fast h
  exact hg
```

## 23. `StructFrameAuto` (`import LeanSVM.Verify.StructFrameAuto`)

Standalone import (not in `import LeanSVM.Verify`); imports `HandlerAuto`, `MathAuto`, `WireAuto`, and
`StructUpdateAuto` (plus `TypedStruct` and `Hygiene` transitively). Namespace `LeanSVM.Verify.StructFrameAuto`.

| Symbol | Purpose |
|---|---|
| `svm_layout_ctx Ctx (a : StructA) … (k : Ptr, size := n)` | Command macro for 2–6 spans generating `Ctx`, `valid_*`, `above_*`, `inAccMem_*`, bidirectional `disj_*_*`, `disj_inSpan_*_*`, and `preserves_*_of_write_*` / `_belowSp` (`AccMemUnchanged`). |
| `svm_raw_read` | `Lean.Meta` tactic closing `readU{8,16,32,64}` / `readPubkey` equalities across raw writes, `store*`, `set_<f>`, `MemStackOr`, `MemBelowSpOr`, `MemBelowBoundOr`, `StepFrame`, `memEqOutside`, and `AccMemUnchanged`. |
| `svm_field_eq` | Extends `svm_raw_read` to full `svm_struct` `S.read s' p = { S.read s p with f := v }` and field projection equalities using `svm_layout_ctx` disjointness. |
| `PureMathAuto.{mul_div_add_mul_div_le,sub_floor_mul_ge,ceil_mul_div_ge,sum_conserved_of_transfer,bps_scale_le,bps_complement_sum,sat_sub_add_cancel_of_le,u64_add_sub_cancel,div_le_of_mul_le,le_div_of_mul_le}` | Kernel-proved DeFi floor/ceil/bps/transfer-conservation lemmas. |
| `svm_nat_div`, `u64_div_bounds` | Tactics discharging `Nat`/`UInt64` floor/ceil division & monotonicity bounds via `omega` + proved multiplication rules. |

## 24. `TxForward` (`import LeanSVM.Verify.TxForward`)

Standalone import (not in `import LeanSVM.Verify`); imports `TxBuilderAuto`, `WireAuto`, `PeelFrameAuto`, `ExecAuto`, `Hygiene`. Namespace `LeanSVM.Verify.TxForward`.

| Symbol | Purpose |
|---|---|
| `TxExecState W m s r t`, `TxExecution W m s P`, `.{of_meta,weaken,stackStep,stackRoom,toExecOk,toExecFramed}` | Forward execution certificates bundling `run`, `MemStackOr`, `spGe`, `slotEq`, `clockUnixTs`, `clockEpoch`. |
| `fwd_{of_eq,pure,bind,bind_pure,if_true,if_false,dispatch_eq,require,requireKeyEq,requireKeyNe}` | Compositional forward combinators & lawful-BEq dispatch selector. |
| `fwd_{parseIxOnly,parse1..8,parseStrict1..8,unpack1..8,nextCursor,loadU*,rawLoadU*,readIxU*,loadPubkeyAt,storePubkeyAt,dataLen,isSigner,isWritable,isExecutable,lamports,pubkeyEq*,pubkeyIsZero*,check*,checked*64,mulDiv64,storeU*,rawStoreU*,addU64AtErr,subU64AtErr,pubkeyCopy,zeroWords,stackAlloc,log64,sysLogComputeUnits,getClock,getClockSlot}` | Complete kernel-proved primitive forward rules. |
| `svm_fwd_step`, `svm_fwd` (`using […]`) | O(1) hash-table `Lean.Meta` forward evaluator over `m s = .ok r s'`, `∃ t, …`, `ExecOk`, `ExecFramed`, `TxExecState`, `TxExecution`. |
| `svm_tx_step b [dirty […]] [using […]]` | End-to-end `ProgramAgaveStep` compiler via `ProgramAgaveStep.targetTx` (`AgaveTxBounds` + `CommitCoverage` + `MultiSlotPost`). |
| `fwd_to_agaveStep`, `fwd_to_agaveTrace_{snoc,cons}`, `commitSlot_read{U8,U16,U32,U64,Pubkey,Struct,StructAt}`, `commitSlot_{dataSize,meta}` | Direct trace composition and committed-slot ByteArray readbacks (no manual `sliceBytes` unfolding). |

### Framed transaction sequences

- `FramedAgaveTrace pid prog isOffCurve isProgPda allowedSigners allowedInboundPdas guard keep c₀ c₁`
  bundles a `ProgramAgaveTrace` and exact database lookup equality at each key satisfying `keep`.
- `FramedAgaveTrace.refl` starts a sequence. Use `.trans` to join two sequences with the same
  protected-key predicate, and `.commit` to append a step from a matching `MultiSlotPost`.
- `fwd_to_framedAgaveTrace D prev hSign hExec clean` appends a successful `ExecFramed` handler.
  The bundle supplies `AgaveTxBounds`. Use `D : DirtySlotSet b` to supply writable slots and
  coverage together. The result carries the new trace, handler postcondition, and slot readbacks.
- `commitSlot_preserved slots clean observe` transports an account observation through one
  commit. Use `trace.lookup key hk` for a database lookup or `trace.read hk observe` for an
  observation through the whole sequence.

For each handler, prove a helper that takes a framed prefix and the handler's current preconditions.
Use `svm_fwd` for the execution fact, then append the transaction and extract the next preconditions
from the returned `MultiSlotPost`. A sequence can then reuse those helpers directly.

```lean
obtain ⟨_, tr₁, oracle⟩ := updateOracle (.refl genesis) hGenesis
obtain ⟨_, tr₂, refreshed⟩ := refreshLeg tr₁ oracle
obtain ⟨_, tr₃, traded⟩ := trade tr₂ refreshed
obtain ⟨c', tr₄, received⟩ := withdraw tr₃ traded
exact ⟨c', tr₄.trace, received, tr₄.read hProtected ChainAcct.lamports⟩
```

## 25. `SymExec` (`import LeanSVM.Verify.SymExec`)

Import `LeanSVM.Verify.SymExec` explicitly. Its namespace is `LeanSVM.Verify.SymExec`.

- `WSpan a n x` covers the exact mod-`2^64` write footprint. `WSpan.iff_inSpan` converts it to
  `inSpan` when the span is non-wrapping.
- `MemBelowBoundOr`, `MemBelowSpOr`, `withStackSp`, `SymFrame W s s'` and its `refl`, `trans`,
  `weaken`, `to_memStackOr`, `of_*`, and `*_preserved` lemmas compose memory and stack facts.
- `svm_symexec h [n] [using […]] [with hF hS]` and `svm_symexec_step h` dispatch by action head
  in O(1), keep guards, and accumulate `hframe : SymFrame …` and `hstack : StackStep …`.
  Use `svm_symexec +split h` to split undecided branches.
- `@[svm_symexec_rule]` registers a theorem in downstream imports. The theorem takes an explicit
  `helper … s = .ok r s'` premise or a `(helper … >>= k) s = .ok r s'` premise. A bind rule
  can return the successful continuation equation alongside facts, frames, and stack steps.
  The latest active registration takes precedence over the built-in rule for the same head. A theorem in
  `using [...]` takes precedence for that call, with the first listed theorem winning for a given head.
  Pass the downstream helper definition in `using [...]` to inline it in place of its registered rule.
  Use `attribute [local svm_symexec_rule]` for a section or `[scoped svm_symexec_rule]` with `open scoped`.
- `svm_frame_close` and `svm_close_mem` close `SymFrame`, `MemStackOr`, `MemBelowSpOr`,
  `MemBelowBoundOr`, `memEqOutside`, `AccMemUnchanged`, `HdrEq`, and preserved `readU8/16/32/64`,
  `readPubkey`, `accKey`, `accOwner`, `svm_struct` and `TypedStructCodec.read` goals.
  They trace local frames, state equations, and successful stores and pubkey copies. Supply `SpanValid`
  and `spansDisjoint` hypotheses for the relevant spans, and `StackRoom` or an explicit bound when
  projecting a frame relative to the stack pointer into `MemStackOr`. `StackStep` propagates that bound.
  Supply an `Avoids` hypothesis when the write footprint is an opaque predicate.
- `RuleRegistry.Rule`, `RuleRegistry.ofTheorem`, and `RuleRegistry.getRules` expose the indexed theorem,
  the shared premise inspection used by the attribute and `using`, and the active downstream table.

Additional primitive rules are available through the built-in dispatch table.

- `step_mulDiv64Ceil` keeps the nonzero denominator, exact ceiling quotient, and an 8-byte
  stack bound. Supply `8 ≤ s.stackSp.toNat`.
- `step_sysGetClock` keeps the null-pointer result or the successful guard and five clock
  readbacks, plus the 40-byte write span. The `getClock` wrapper uses the same rule.
- `step_sysInvokeSignedC` keeps the CPI return code and the full-state equality on failure.
  On success it records the instruction-pointer, account-count, and privilege guards.
  Its frame uses the runtime's `cpiWriteback` predicate.

```lean
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.SymExec

open LeanSVM.Verify.TxForward LeanSVM.Verify.SymExec

#check @FramedAgaveTrace
#check @FramedAgaveTrace.refl
#check @FramedAgaveTrace.trans
#check @FramedAgaveTrace.commit
#check @FramedAgaveTrace.read
#check @FramedAgaveTrace.lookup
#check @FramedAgaveTrace.trace
#check @fwd_to_framedAgaveTrace
#check @commitSlot_preserved
#check @cpiWriteback
#check @step_sysInvokeSignedC
#check @step_sysGetClock
#check @step_mulDiv64Ceil
#check RuleRegistry.Rule
#check RuleRegistry.Rule.thm
#check RuleRegistry.Rule.bindForm
#check RuleRegistry.ofTheorem
#check RuleRegistry.getRules
#check svmFrameClose
#check svmCloseMem
```

**v3 `svm_frame_close` / `svm_close_mem` goal shapes** (all over local `s₁ = s.writeU64 …`, `SymFrame`,
`MemStackOr`, `pubkeyCopy … = .ok () t` hypotheses; test: `storeChain_*` in `SymExec.lean`):
  1. State fields: `s'.f = s.f` or `s.f = s'.f` for every `SvmState` field but `mem` (`slot`, `logs`,
     `rent`, `cpiTrace`, …) along writes and `pubkeyCopy`; `stackSp` falls back to the stack bounds
     (`SymFrame` is only `≤`, so a `SymFrame`-only chain proves `slot` but not `stackSp`).
  2. Pointwise memory: `s'.mem x = s.mem x` (either side) when every edge footprint misses `x`; give
     `¬ inSpan p n x`, `x.toNat < p.toNat ∨ …`, `s.stackSp.toNat ≤ x.toNat`, `SpanValid` as hypotheses.
  3. Readback across later disjoint writes: `readU8/16/32/64`, `readI64` (`v.toUInt64` or plain value),
     `readPubkey` after `writeU*`/`writePubkey`/`storeU*`; `readPubkey s' dst = readPubkey s src` from
     `pubkeyCopy dst src` (needs `spansDisjoint dst 32 src 32`); later overlapping writes are refused.
  4. `WritesWithin P m` for `m` built from `storeU*`, `rawStoreU*`, `addU64At`, `subU64At`, `pubkeyCopy`,
     `>>=`, `if`; `P` may be opaque with `hP : ∀ y, inSpan p n y → P y`. The state-relation forms
     `MemStackOr s s' P` and `MemBelowSpOr s s' P` take the same `hP`, also under `∨` targets.
  Pointer args must match syntactically (`p + 0`, not `p`); footprint proofs use `SpanValid`.

## 26. `AgaveAuto` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify.AgaveAuto`. Use `svm_agave_close` for routine serialization, slot geometry,
codec readbacks, and commit frames. Build a `WireAuto.DirtySlotSet` once and apply its `commit`
method to obtain exact lookups and typed readbacks for all dirty slots. `accountFrame_of_avoid`
preserves the owner, data, and executable flag of present clean accounts and handles absent
writable accounts that materialize. Supply `FrameAuto.CommitCoverage` when proving exact
lookup equality, including account existence.

Use `svm_cpi_close` with successful buffer-write equations, stack bounds, and CPI evidence.
`CpiFrame.writeMeta` and `writeAccountInfo` return the decoded 16-byte and 56-byte ABI entries.
`cpiPrivileges_of_resolved` checks resolved metas against caller writability, signer flags, and
PDA signer seeds. `CpiFrame.preserve` chains the setup, syscall writeback, and handler tail.

`svm_symexec` uses the registered SDK rules on import. `checkOwned` yields both the owner and
exact data length. The classic SPL Token transfer rules take a `TransferContext`, a CPI
policy for the caller, and stack room. Build the context with `TransferContext.of_bundle` when
the handler prefix has only written stack and account data. The signed rule keeps the PDA
derivation when the authority did not sign in the caller.

Use `svm_agave_step` with a real Agave step and its protected-key frame, or
`svm_agave_step [t₁, t₂, t₃]` to compose framed trace segments in order.
`FramedAgaveTrace.preserves` carries any predicate on protected `Chain.accts` lookups.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto

#check @validInput_of_sizes
#check @slotSpans_disjoint
#check @cleanSlot_unchanged
#check @WireAuto.DirtySlotSet.commit
#check @readStruct_of_lookup
#check @readStruct_readAccDataBytes
#check @TxForward.commitSlot_preserved
#check @commitLookup_preserved
#check @SlotsAvoid.of_dirtyData
#check @accountFrame_of_avoid
#check @CpiFrame.writeMeta
#check @CpiFrame.writeAccountInfo
#check @CpiFrame.preserve
#check @cpiPrivileges_of_resolved
#check @invoke_ok
#check @TransferContext.of_bundle
#check @step_tokenTransferChecked
#check @step_tokenTransferCheckedSigned
#check @FramedAgaveTrace.commit_mem
#check @FramedAgaveTrace.preserves

example {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c ms sg ix pid n) :
    ValidSerializedInput b.sPre ACC_MEM_LO b.specs (UInt64.ofNat ix.size) := by
  svm_agave_close

example {p : Ptr} {a : AccountView} {s t : SvmState}
    (bound : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (run : CPI.writeAccountInfo p a s = .ok () t) : MemStackOr s t (fun _ => False) := by
  svm_cpi_close

example {pid : Pubkey} {prog : SvmProgram} {off : IsOffCurvePda}
    {pda signers inbound keep : Pubkey → Prop} {guard : ByteArray → Prop} {a b c : Chain}
    (t₁ : TxForward.FramedAgaveTrace pid prog off pda signers inbound guard keep a b)
    (t₂ : TxForward.FramedAgaveTrace pid prog off pda signers inbound guard keep b c) :
    TxForward.FramedAgaveTrace pid prog off pda signers inbound guard keep a c := by
  svm_agave_step [t₁, t₂]
```

---

## 27. `StructUpdateAuto` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify.StructUpdateAuto`. Reference: [struct-update-auto.md](struct-update-auto.md).

| Symbol | Purpose |
|---|---|
| `svm_struct_update`, `svm_pres_close` | Closes `{ pre with f := v }` updates, field readbacks, and frames. |
| `svm_frame_close` | Proves `S.read t q = S.read s q` across frames/writes without arithmetic. |
| `svm_struct_congr [h₀, …]` / `using […]` | Constructor congruence via fields, `StructMemWrites`, or zeroed spans. |
| `StructLens.{after_store,preserved}` | Zero-WHNF record lens updating/preserving one field without unfolding. |
| `FieldUpdate.{u8,u16,u32,u64,i64,pubkey}` | Per-field updates (plus `ByteEffect`, `codec_preserved`). |
| `memcpy_step`, `zeroBytes_step`, `*_writesWithin` | Bulk `svm_symexec` rules (`storeI64`, `memcpy`, `memset`). |
| `S.read_congr`, `read_of_{memEqOutside,writesWithin}` | Field-free whole-struct framing (`read_of_disjoint_write`). |
| `S.set_f_read`, `set_f_writesWithin{_field,}` | Record update readback and field-precise `WritesWithin` footprints. |
| `S.zero`, `zeroWords_read`, `zeroInit` | Zero record & `CPI.zeroWords` readback + frame (`size % 8 = 0`). |

---

## 28. `ConstructiveAuto` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify.ConstructiveAuto`. Reference: [constructive-auto.md](constructive-auto.md).

| Symbol | Purpose |
|---|---|
| `svm_fwd_run` (`using […]`) | Proves `∃ t, m s = .ok r t ∧ Post`; uses `[svm_fwd_rule]` (`local`/`scoped`). |
| `{loadI64,storeI64,zeroBytes}_exec` | Forward specs (with `requireOwner`, `requireDataLen`, `mulDiv64Ceil_exec`). |
| `TransferInputs`, `TransferPost` | SPL transfer inputs & `sourceBalance`/`destBalance`/`memory`/`unchanged`. |
| `tokenTransferChecked{Signed,}_succeeds` | Constructive SPL transfer liveness (≥ 377B / ≥ 449B stack room). |
| `tokenTransferChecked{Signed,}_exec_ok` | `TxExecution` / `ExecOk` certificates for classic SPL transfers. |
| `agaveStep_of_exec`, `agaveTrace_snoc_of_exec` | Lift serialized runs into `ProgramAgaveStep` / `ProgramAgaveTrace`. |
| `svm_constructive_tx` | Compiles `b dirty [slot, …]` or composes steps into `ProgramAgaveTrace`. |

---

## `ScopedPda` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify.ScopedPda`. Domain-scoped, pigeonhole-safe PDA seed uniqueness (finite trace domains are
unconditionally satisfiable and inhabited alongside `ConcreteIsOffCurvePda`).

| Symbol | Purpose |
|---|---|
| `DomainScopedPdaUnique D progId seeds key` | Seed uniqueness deriving `key` under `progId`, scoped to `D`. |
| `traceDomain`, `TraceNoForeignPdaCollision` | Finite-trace seed domain (`TracePdaCollisionFree`). |
| `SignedCall`, `SignedCall.Derives` | Signed CPI call record (`seeds`, `progId`, `signer`) + derivation prop. |
| `domainScoped_{of_targetSeedUnique,mono,pair}` | From `PdaTargetSeedUnique`, monotonicity, & 2-element domains. |
| `signedCall_seeds_eq`, `trace_call_seeds_eq` | Proves `c.seeds = targetSeeds` for any in-domain deriving call. |
| `pda3_domain_scoped_unique` | Scoped `(tag, key, bump)` uniqueness for `pda3SeedsBytes`. |
| `ScopedPdaWorld`, `exists_concrete_pda_world_inhabitant` | Non-vacuity witness (scoped unique + off-curve PDA). |

---

## 29. `TxEnv` & `DispatchAuto` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify` and `LeanSVM.Verify.DispatchAuto`. Reference: [dispatch-auto.md](dispatch-auto.md).

| Symbol | Purpose |
|---|---|
| `TxEnv c m sg ix pid s k (cpi := …)` | Bundles `hSer`, `hValid`, `hNodup`, `hStack : StackRoom s k`. |
| `AgaveTxEnv …` | Extends `TxEnv` with `hBounds : AgaveTxBounds c m sg ix`. |
| `svm_tx_env env` | Exposes serialization, validity, `disjoint_slots`, bounds, stack room. |
| `{TxEnv,AgaveTxEnv}.iff_hypotheses` | Bidirectional unpack (plus `AgaveTxEnv.ofBounds`, `TxEnv.fwd_parseIxOnly`). |
| `AgaveTxEnv.commit_{frame,modified,unmodified,writable}` | Commit readbacks & writable-slot lookup on `commitTx`. |
| `svm_peel_prefix run with valid` | Peels `parseIxOnly`/`parseStrict3..8`, cursors & checks (`h_nd_i`..`h_magic_i`). |
| `mkStrictBundle`, `TxSlotBundle.validInput` | Non-dup prefix bundle (dup suffix stubs OK) + `nonDup` check. |
| `nonDup_of_marker_on_validInput` | Converts `mem p = nonDupMarker` on `ValidSerializedInput` to `nonDup`. |
| `svm_peel_accounts run with …` | Peels `parseStrict3..8`, cursors, guards (`AccountCursorChain.of_valid`). |
| `svm_peel_cpi run`, `CpiCallSpec` | Peels `sysInvokeSignedC` setup (`extract`, `metas`, `infos`, `signerSeeds`). |
| `CpiCallSpec.{programKey_of_header,instructionData_of_header}` | Decoded CPI key/data (`frame`, `failed`). |
| `svm_wire_handler run with env` | Compiles serialized handler runs to `ProgramAgaveStep` (`using`/`closing`). |

---

## 30. `LoopAuto` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify.LoopAuto`. Reference: [loop-auto.md](loop-auto.md).

| Symbol | Purpose |
|---|---|
| `svm_loop_eqs go` | Proves `hLt` / `hGe` unfolding equations for `UInt64` `[i, n)` loops. |
| `svm_loop_step`, `svm_loop_fwd_step` | Step-goal closers (`svm_symexec` + `svm_frame_close`, or `svm_fwd_run`). |
| `svm_loop_{frame,check,inv,fwd}` | Tactics for loop frame, read-only validation, invariants, forward runs. |
| `u64_loop_{ind,inv,frame,writesWithin}` | Generic induction, invariant, frame, and `WritesWithin` loop principles. |
| `u64_loop_{check,check_zero,check_frame}` | Validation loops (`s' = s ∧ ∀ j ∈ [i, n), Check j s`). |
| `u64_loop_{fold,mut,mut_stride}` | Read-only folds (`u64Fold`, `_lt`, `_ge`) and stride array mutation. |
| `u64_loop_{fwd,fwd_res,fwd_fold}` | Constructive `∃ s', go i a s = .ok r s' ∧ Post` forward loop rules. |
| `idx_succ_{toNat,le}`, `idx_le_succ` | Overflow-free `(i + 1).toNat = i.toNat + 1` bounds. |
| `u64_stride_{addr,span,disjoint}`, `readU64_eq_of_outside` | Stride pointer address arithmetic & disjoint readback. |

---

## 31. `AccountFrameAuto` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify.AccountFrameAuto`. Reference: [account-frame-auto.md](account-frame-auto.md).

| Symbol | Purpose |
|---|---|
| `AccRegion`, `.{Valid,Disjoint}` | `Ptr × UInt64` byte spans & pairwise `spansDisjoint`. |
| `WallOf rs`, `DisjointSpans rs` | Union wall (`∨`) & `Pairwise` disjointness (`.perm`/`.swap`). |
| `DisjointSpans.{refine,avoids_at}` | Split head region into sub-regions (`svm_within`) and index avoidance. |
| `AccountFrameAuto.StepFrame W k s s'` | `MemBelowSpOr s s' W` + `StackStep s s' k` + `slotEq` (not `HandlerAuto`). |
| `StepFrame.{refl,of_eq,trans,trans_same,trans_wall}` | Sequential composition over same/union/`WallOf` footprints. |
| `StepFrame.{weaken,relax,mono,weaken_below}` | Weaken footprint/budget; drop scratch writes below `s.stackSp`. |
| `StepFrame.{room_after,room_of_le,stackHi,seq}` | `StackRoom` propagation & `sPre_stackHi` stack bound. |
| `StepFrame.{preserves_span,accMemUnchanged}` | Untouched spans & `AccMemUnchanged` extraction. |
| `StepFrame.read{U8,U16,U32,U64,I64}_preserved` | Preserved scalar reads outside `W`. |
| `StepFrame.read{Pubkey,Struct}_preserved` | Preserved pubkeys & structs (`readStruct_of_disjoint`). |
| `StepFrame.{unchanged_at,region_unchanged}` | Disjoint-region `AccMemUnchanged` (plus `region_unchanged_at`). |
| `StepFrame.{to_memStackOr,to_commitTx_dirty}` | Bridges to `MemStackOr`, `commitTx`, `to_dataFrame`. |
| `StepFrame.{to_agave_commit,of_symexec}` | `AgaveTxEnv` bridge + rule packaging (`step_bind`, `step_run`). |
| `svm_step_compose` (`[h₁, …] => h`) | Chains `StepFrame` / `SymFrame`+`StackStep` steps into union `=> h`. |
| `svm_wall_sub`, `svm_disjoint_spans`, `svm_within` | Closes `W ⊆ V`, `DisjointSpans`, `∀ a ∈ ws, a.Within r`. |
| `inDirtyDataSlots_of_{field,wspan}` | Maps `b.dataPtr i` field/`WSpan` writes into `b.inDirtyDataSlots`. |

---

## 32. `SplTransferAuto` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify.SplTransferAuto` (activates scoped `svm_symexec_rule`s for self + distinct + delegated +
native-wSOL classic SPL Token transfers). Reference: [spl-transfer-auto.md](spl-transfer-auto.md).

| Symbol | Purpose |
|---|---|
| `spl_transfer_checked_{postgen_spec,signed_postgen_spec}` | Full SPL v1 state specs → `SplTransferPostGen`. |
| `spl_transfer_checked_{full_spec,signed_full_spec}` | Lighter corollaries → `SplTransferEffect` + privileges. |
| `SplTransferPostGen`, `SplSelfPre` | Bundles `effect`, `frame`, pre/post fields, distinct auth & `is_native`. |
| `SplTransferEffect.{conserves,frame}` | `src + dst` balance conservation in all branches + outside byte frame. |
| `SplTransferPrivileges`, `SplSignedPrivileges` | Unconditional (incl. self) writable + signer / exact PDA facts. |
| `TransferGeometry{,.of_context}` | Distinct-optional geometry (plus `tokenTransferChecked{Signed,}_self_ok`). |
| `step_splTransferChecked{Signed,}` | `@[scoped svm_symexec_rule]` overriding `AgaveAuto` rules on `open`. |
| `spl_transfer_checked_handler_spec` | Exact handler bytes (`splTransferResultMem`, `SplDistinctEffect`). |
| `splTransferResultMem_{delegateCleared,dstLamports}` | Cleared delegate allowance & native-wSOL lamports. |
| `token2022_{tlv,mint_tlv}_guard_spec` | TLV specs (`requireNoExtension_spec`, `findExtensionOffset_zero_absent`). |
| `rejected{Account,Mint}Extension_named` | Named rejected account (7) / mint (13) TLV extensions. |
| `requireNonNativeAccount_spec`, `requireNotNativeMint_spec` | Native wSOL (`+109` `u32` = 0) & native-mint guards. |

---

## 33. `TxCommitAuto` (`import LeanSVM.Verify`)

Open `LeanSVM.Verify.TxCommitAuto`. Reference: [tx-commit-auto.md](tx-commit-auto.md).

| Symbol | Purpose |
|---|---|
| `ChainWireEnv.{of_execute,of_run,unpack}` | Recovers `slots`, `post`, `run`, `committed` from `executeChainTxn`. |
| `CommitEffect.{ofStepFrame,weaken}` | Packages `StepFrame (wire.slots.inDirtyDataSlots dirty)` / `MemStackOr`. |
| `CleanKey` | Rules out `key` in every dirty canonical writable slot (incl. dup stubs). |
| `svm_commit_wire` (`with wire`) | Closes `(c'.acctOrEmpty (b.key j))` readbacks and `c'.accts key = c.accts key`. |
| `commit_mem_to_acct`, `CommitReadback.of_lookup` | Committed account byte certificate + old metadata preservation. |
| `CommitReadback.{byte,u32,u64,pubkey}` | Typed readbacks of committed account bytes (`commit_read_struct`). |
| `commit_spl_balance`, `commit_spl_meta` | Classic SPL balance, mint, owner, state, delegate, close readbacks. |
| `commit_unchanged_{other,clean_slot,readOnly}` | Preservation for `CleanKey`, clean slots, read-only keys. |

## §34 `ConstructiveChainAuto` (`import LeanSVM.Verify.ConstructiveChainAuto`)
- `ChainTxSetup`: bundles `ChainDataBounded`, account count, packet size, distinct keys (357 hb 8-acc setup).
- `constructive_agave_step`, `ConstructiveChainTrace` (steps + `advanceSlot`, preserving `ChainDataBounded` and untouched accounts via `lookup`/`view`), `svm_chain_fwd`, `svm_agave_chain`, `svm_dirty_frame`, `svm_raw_close`.

## §35 `CpiInvokeAuto` (`import LeanSVM.Verify.CpiInvokeAuto`)
- Key-resolved CPI account metas, `ixData` reads, PDA signer-seed extraction, `invokeSigned_spec` (831 hb), `createAccount_pda_spec` (244 hb), `allocateWithSeeds_pda_spec`.

## §36 `HandlerStepAuto` (`import LeanSVM.Verify.HandlerStepAuto`)
- `svm_peel_body`, `svm_step_one`, `@[svm_step_spec]`: single-pass straight-line symbolic stepper for guards, loads/writes, checked math (`checkedDiv64`), syscalls, `StackRoom`, and `MemStackOr` (226 hb 15-step).

## §37 `TypedArrayAuto` (`import LeanSVM.Verify.TypedArrayAuto`)
- `ArrayLayout`, `StructArrayLens`, O(1) element/header disjointness & write-framing (`StepFrame`/`MemStackOr`), backward + constructive `arrayForAll` / `arrayFindFirst` / `arrayCount` / `arrayFold` (1,136 hb combined 8×64B).

## §38 `SharePoolMath` (`import LeanSVM.Verify.SharePoolMath`)
- `PoolConfig` + `PoolConfig.SafeOffset` (`vAssets ≤ vShares`, `safeOffset_inflation_no_profit`), `mintShares`/`redeemAssets`/`burnSharesForAssets`, `UInt64` checked bridges, `SharePoolTrace` (`late_depositor_cash_floor`, `pool_solvent_invariant`), `ExitReceipt` (`onDeposit`/`onRequestExit`/`onCancelExit`/`onExecuteExitCapped`, `trace_reward_window_capped`, `cumulative_partial_exits_le_cap`, `requireCooldownElapsed64`).

## §40 `CpiChainStepAuto` (`import LeanSVM.Verify.CpiChainStepAuto`)
- `CalleeContract`, `CalleeFaithfulWitness`, `compose_caller_callee_step`: composes caller pre/post frames with a key-resolved PDA-authorized callee CPI through `commitTx`, lifting joint `Chain` invariants & clean-key preservation (1,000 hb benchmark).
- `MultiProgTrace` (`directCalleeStep`, `callerViaCpiStep`, `advanceSlot`, `preserves`, `refines`): generic multi-program interleaved trace invariance & refinement.

## §39 `UInt64ArithAuto` (`import LeanSVM.Verify.UInt64ArithAuto`)
- `svm_u64_norm`, `svm_u64_arith`, `@[svm_u64_norm]`, `BiasedU64`: normalizes `UInt64`/`Int64` checked ops (`checkedAdd64`/`Sub`/`Mul`/`Div`, `mulDiv64`/`Ceil`/`Sat`), clamps, `absDiff`, and biased-signed deltas into exact `Nat`/`Int` facts and closes via `omega` (437–1,353 hb).

## §41 `HandlerWireAuto` (`import LeanSVM.Verify.HandlerWireAuto`)

- `SlotReq`, `WireSlotTable`, `parseAccounts`, `WireBundle.ofParse` and `svm_wire_extract` bind views to accounts.
- `WireCommitPost`, `svm_wire_commit w` and `sum_delta_lift` lift data and CPI frames to finite ledger observations.
  [Checked examples and benchmark coverage](handler-wire-auto.md)

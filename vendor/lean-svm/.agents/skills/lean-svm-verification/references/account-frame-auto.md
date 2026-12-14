## §31. AccountFrameAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.AccountFrameAuto`. The module gives one generic frame
for steps that write several accounts, plus an algebra of disjoint regions. Use it in place of
per-program `Frame`/`PFrame`/`QuadFrame` records, `TriWall`/`QuadWall` footprints and their
symmetry lemmas, and `StepOKB`/`TQ`/`FreshFrame` step bundles.

- `AccRegion := Ptr × UInt64` is the byte region `[base, base + size)`. `r.Valid` is
  `SpanValid r.1 r.2`, `r.Disjoint q` is `spansDisjoint`, and `a.Within r` is containment in
  `Nat` arithmetic.
- `WallOf rs x` holds when `x` lies in one of the regions. `WallOf [] = ∅`.
- `DisjointSpans rs` says the regions are pairwise disjoint (`List.Pairwise`).
- `StepFrame W k s s'` bundles three facts. Memory at or above `s.stackSp` and outside `W` is
  unchanged (`SymExec.MemBelowSpOr`). The stack pointer descends by at most `k` bytes
  (`StackStep`). The slot is unchanged.

This `StepFrame` is not `HandlerAuto.StepFrame W s s'` (C7), which has no stack budget. When both
namespaces are open, qualify the name as `AccountFrameAuto.StepFrame`.

`StepFrame` doesn't track `cpiHandler` or `callerProgramId`, because `svm_symexec` doesn't
accumulate them. A program that needs them, like Percolator's `FreshFrame`, keeps them as
separate conjuncts.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify MathSpecs AccountFrameAuto

#check @StepFrame.refl
#check @StepFrame.trans
#check @StepFrame.trans_same
#check @StepFrame.trans_wall
#check @StepFrame.mono
#check @StepFrame.seq
#check @StepFrame.room_after
#check @StepFrame.preserves_span
#check @StepFrame.readU64_preserved
#check @StepFrame.readI64_preserved
#check @StepFrame.readPubkey_preserved
#check @StepFrame.readStruct_of_disjoint
#check @StepFrame.unchanged_at
#check @StepFrame.to_memStackOr
#check @StepFrame.to_commitTx_dirty
#check @StepFrame.to_dataFrame
#check @StepFrame.to_agave_commit
#check @StepFrame.of_symexec
#check @StepFrame.step_bind
#check @StepFrame.step_run
#check @WallOf.perm
#check @WallOf.swap
#check @WallOf.append_iff
#check @DisjointSpans.perm
#check @DisjointSpans.swap
#check @DisjointSpans.refine
#check @DisjointSpans.avoids_at
#check @inDirtyDataSlots_of_field
#check @inDirtyDataSlots_of_wspan

-- Six steps over four accounts become one frame; the fourth account is untouched.
example {d m pL pS : AccRegion} {s s₁ s₂ s₃ s₄ s₅ s₆ : SvmState}
    (hd : DisjointSpans [d, m, pL, pS]) (hv : pS.Valid) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h₁ : StepFrame (WallOf [d]) 0 s s₁) (h₂ : StepFrame (WallOf [m]) 0 s₁ s₂)
    (h₃ : StepFrame (WallOf [pL]) 8 s₂ s₃) (h₄ : StepFrame (WallOf [d, m]) 0 s₃ s₄)
    (h₅ : StepFrame (WallOf [m]) 0 s₄ s₅) (h₆ : StepFrame (WallOf [pL]) 8 s₅ s₆) :
    StepFrame (WallOf [d, m, pL]) 16 s s₆ ∧ AccMemUnchanged s s₆ pS.1 pS.2 := by
  have frame : StepFrame (WallOf [d, m, pL]) 16 s s₆ := by svm_step_compose
  exact ⟨frame, frame.unchanged_at hd (i := 3) (by simp) (by svm_wall_sub) hv hHi⟩

-- Pairwise facts in either order build the region list.
example {a b c d : AccRegion} (hab : spansDisjoint a.1 a.2 b.1 b.2)
    (hca : spansDisjoint c.1 c.2 a.1 a.2) (had : spansDisjoint a.1 a.2 d.1 d.2)
    (hbc : spansDisjoint b.1 b.2 c.1 c.2) (hdb : spansDisjoint d.1 d.2 b.1 b.2)
    (hcd : spansDisjoint c.1 c.2 d.1 d.2) : DisjointSpans [a, b, c, d] := by
  svm_disjoint_spans

-- Footprints from `svm_symexec` are placed in the regions they write.
example (p : Ptr) (s s' : SvmState) (hv : SpanValid p 64)
    (h : (do storeU64 p 0 1; storeU64 p 8 2 : SolanaM Unit) s = .ok () s') :
    StepFrame (WallOf [(p, 64)]) 0 s s' := by
  svm_symexec h
  svm_step_compose
```

### Algebra

| Lemma | Statement |
|---|---|
| `refl`, `of_eq` | `StepFrame W k s s` |
| `trans` | `W₁`, `k₁` then `W₂`, `k₂` give `fun x => W₁ x ∨ W₂ x` and `k₁ + k₂` |
| `trans_same`, `trans_wall` | the same wall, or `WallOf (rs₁ ++ rs₂)` |
| `weaken`, `relax`, `mono` | weaken `W₁ ⊆ W₂` and/or `k₁ ≤ k₂` |
| `weaken_below` | drop footprint bytes below `s.stackSp` (scratch buffers) |
| `room_after`, `room_of_le`, `stackHi` | `StackRoom s (k + need) → StackRoom s' need` |
| `seq` | extend a run; the next step's room comes from the first state's room |
| `preserves_span`, `accMemUnchanged`, `read*_preserved` | bytes above `s.stackSp` and outside `W` |
| `readStruct_preserved`, `readStruct_of_disjoint` | typed-codec reads |
| `region_unchanged(_at)`, `unchanged_at` | a `DisjointSpans` region outside the written ones |
| `to_memStackOr`, `to_belowSp`, `of_belowSp` | bridges to `MemStackOr` and `HandlerAuto.MemBelowSpOr` |
| `of_storeU{8,16,32,64}`, `of_storePubkeyAt`, `of_addU64AtErr`, `of_subU64At` | `WSpan` writes, `k = 0` |
| `of_stackAlloc`, `of_mulDiv64`, `of_pureM`, `to_region` | stack and pure steps; a write into a region |

`WallOf` has `iff_exists`, `of_mem`, `mono`, `sublist`, `perm`, `swap`, `append_iff`,
`sub_cons`, `sub_cons_mem` and `sub_or`. `DisjointSpans` has `nil`, `cons`,
`cons_iff`, `tail`, `head`, `sublist`, `perm`, `swap`, `append_iff`, `get`, `avoids` and
`avoids_at`. `DisjointSpans.refine` splits the head region into pairwise-disjoint
sub-regions that lie `Within` it, for example an account's header and one array slot.

### Tactics

- `svm_step_compose` closes `StepFrame W k s t`. It chains local `StepFrame` hypotheses, and
  `SymFrame`/`StackStep` pairs with equal endpoints (the `hframe`/`hstack` accumulators of
  `svm_symexec`), from `s` to `t`. It lifts each footprint into `W` with `svm_wall_sub` and
  bounds the summed budget by `omega`. `svm_step_compose [h₁, …, hₙ]` uses an explicit chain.
  `svm_step_compose [h₁, …] => h` and `svm_step_compose => h` instead add the composite
  step with its union footprint (concatenated `WallOf` lists) and summed budget.
- `svm_wall_sub` closes `∀ x, W x → V x`. Equal footprints, `False`, and `WallOf` sublists
  are handled syntactically. Footprints joined by `∨` and `WallOf` lists are split into atoms.
  A `WSpan`/`inSpan` atom at `base + c₁ + … + cₙ` is peeled with `WSpan.of_shift` to the
  base of a target region. That region needs a local `SpanValid base size`. The width bound
  is closed by `decide` or `omega`, using the values of named offsets. The target can also be
  `b.inDirtyDataSlots dirty` or `dirtyData b dirty`, when the address peels to `b.dataPtr i`.
  Anything else falls back to the `svm_symexec` arithmetic (`svm_frame_arith`) or is left
  as a goal.
- `svm_disjoint_spans` closes `DisjointSpans [r₁, …, rₙ]` from local pairwise facts in either
  order. It proves any other pair arithmetically.
- `svm_within` closes `∀ a ∈ ws, a.Within r`, the containment premise of `refine`.

Give each step a region whose base is the address that the step's stores are relative to,
such as an account's data pointer or an array slot pointer. The width checks are then closed
literals, and composition needs no `omega`.

### `svm_symexec` integration

`StepFrame.of_symexec hframe hstack` packages the accumulators. A helper proved once as a
`StepFrame` becomes a rule in one line. `step_bind` gives the bind form and `step_run` the
direct form. The engine folds the exposed `SymFrame` and `StackStep` conjuncts into its
accumulators, and closes explicit premises of the rule (`SpanValid`, room) from the context.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify MathSpecs AccountFrameAuto
open LeanSVM.Verify.SymExec (SymFrame)

def settle (p : Ptr) (v : UInt64) : SolanaM UInt64 := do
  let q ← Math.mulDiv64 v 3 4
  storeU64 p 24 q
  pure q

theorem settle_frame {p : Ptr} {v q : UInt64} {s t : SvmState} (hv : SpanValid p 64)
    (hRoom : 8 ≤ s.stackSp.toNat) (h : settle p v s = .ok q t) :
    StepFrame (WallOf [(p, 64)]) 8 s t := by
  unfold settle at h
  svm_symexec h
  svm_step_compose

@[svm_symexec_rule]
theorem settle_rule {p : Ptr} {v q : UInt64} {s s' : SvmState} (hv : SpanValid p 64)
    (hRoom : 8 ≤ s.stackSp.toNat) (h : settle p v s = .ok q s') :
    SymFrame (WallOf [(p, 64)]) s s' ∧ StackStep s s' 8 :=
  StepFrame.step_run (fun hm => settle_frame hv hRoom hm) h

def twice (a b : Ptr) (v : UInt64) : SolanaM Unit := do
  let q ← settle a v
  let _ ← settle b q

example {a b c : Ptr} {v : UInt64} {s s' : SvmState} (hd : DisjointSpans [(a, 64), (b, 64), (c, 64)])
    (hva : SpanValid a 64) (hvb : SpanValid b 64) (hvc : SpanValid c 64) (hRoom : StackRoom s 16)
    (h : twice a b v s = .ok () s') :
    StepFrame (WallOf [(a, 64), (b, 64)]) 16 s s' ∧ s'.readU64 (c + 8) = s.readU64 (c + 8) := by
  unfold twice at h
  svm_symexec h
  have frame : StepFrame (WallOf [(a, 64), (b, 64)]) 16 s s' := by svm_step_compose
  have hc : AccMemUnchanged s s' c 64 :=
    frame.unchanged_at hd (i := 2) (by simp) (by svm_wall_sub) hvc hRoom.2
  exact ⟨frame, (hc.readU64 hvc (by decide)).symm⟩
```

### Commit bridges

A frame from the serialized pre-state `b.sPre` already satisfies the stack bound
(`StepFrame.sPre_stackHi`). The following lemmas read it into the account database.

- `to_commitTx_dirty` gives `commitTx` equality for every account outside the dirty data slots.
- `to_dataFrame` gives `TxCommitFrame.DataFrame`, which adds the readbacks of the written accounts.
- `to_agave_commit` is the `AgaveTxEnv` form. It takes the stack bound from `env.hStack`.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify AccountFrameAuto

example {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId 2) {t : SvmState} {v : UInt64}
    (hnd : b.nonDup ⟨1, by decide⟩ = true) (hsz : 24 ≤ (b.acct ⟨1, by decide⟩).data.size)
    (hClean : b.key ⟨1, by decide⟩ ≠ b.key ⟨0, by decide⟩)
    (hNew : c.accts (b.key ⟨0, by decide⟩) = none → metaIsWritable metas (b.key ⟨0, by decide⟩) = false)
    (h : storeU64 (b.dataPtr 1) 16 v b.sPre = .ok () t) :
    (commitTx c metas signers t).accts (b.key ⟨0, by decide⟩) = c.accts (b.key ⟨0, by decide⟩) := by
  svm_symexec h
  have frame : StepFrame (b.inDirtyDataSlots [1]) 0 b.sPre t := by svm_step_compose
  exact frame.to_commitTx_dirty (fun i _ hk hi => hClean (by
    have hi1 : i = ⟨1, by decide⟩ := Fin.ext (List.mem_singleton.mp hi)
    subst hi1; exact hk)) hNew
```

### Replacing per-program boilerplate

| Hand-written | `AccountFrameAuto` |
|---|---|
| `Frame`/`PFrame`/`QuadFrame` (validity + pairwise `spansDisjoint`) | `DisjointSpans [...]` + `AccRegion.Valid` |
| `QuadFrame.swap` | `DisjointSpans.swap` / `DisjointSpans.perm` |
| `TriWall`, `QuadWall`, `DexMktWall` | `WallOf [(d, Dex.size), (m, Market.size), ...]` |
| `QuadWall_symm`, `QuadWall.inSpan_to_quadL` | `WallOf.swap`, `WallOf.perm`, `svm_wall_sub` |
| `pfl_unchanged_of_memBelowSpOr` | `StepFrame.unchanged_at` / `region_unchanged_at` |
| `StepOKB s s' k` | `StepFrame (WallOf []) k s s'` |
| `StepOKB.trans`/`.mono`/`.weaken`, `TQ.cat`/`TQ.step`/`TQ.room` | `trans_same`, `mono`, `seq`, `room_of_le` |
| the `mem`/`st`/`slot` fields of `TQ` | one `StepFrame` field next to the program invariants |

### Benchmarks

`LeanSVM/Verify/AccountFrameAuto.lean` checks its budgets in the build with a local
`IO.getNumHeartbeats` counter, in thousands of raw heartbeats (the unit of the heartbeat limit):

- Four-account, six-step handler: 754 of a 5,000 limit. Each of the six helper calls is a
  registered `StepFrame` rule. The measured proof is `unfold`, then `svm_symexec`, then
  `svm_step_compose` into a three-account wall, then `unchanged_at` for the fourth account.
- Six-step `StepFrame` composition with a four-region `unchanged_at`: 110 of a 3,000 limit.

`Examples.TypedPerpPool.processOpenSlot_account_frame` splits `processOpenSlot` into a header
phase and a slot phase (`svm_symexec … with`) and composes them over the header and slot
regions. It refines the pool account of a three-account `DisjointSpans` list and proves that
the user and vault token balances are unchanged.

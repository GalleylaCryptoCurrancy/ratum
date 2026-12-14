## §37. TypedArrayAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.TypedArrayAuto` (`open LeanSVM LeanSVM.Verify TypedArrayAuto`).
`LeanSVM.Verify.TypedArrayAuto` verifies fixed-capacity, fixed-stride struct arrays laid out
immediately after a header struct (`hdrSize + cap * stride < 2 ^ 64`), with O(1) element/header
write framing, `ByteArray`/`serializeTx`/`commitTx` readbacks, and both **backward safety** and
**forward constructive** (`StackRoom`-budgeted) bounded-array scans (`forAll`, `findFirst`,
`count`, `fold`).

### 1. `ArrayLayout` Geometry, Disjointness & Write Framing

`ArrayLayout` bundles `hdrSize`, `stride`, `cap`, `hStride : 0 < stride`, and
`hTotal : hdrSize + cap * stride < 2 ^ 64` (or construct from a `TypedStructArray` with
`ArrayLayout.ofTypedStructArray`). Regions are `AccountFrameAuto.AccRegion` values (`Ptr × UInt64`):
- `L.elemOff i := L.hdrSize + i * L.stride`
- `L.elemPtr base i := base + L.hdrSizeU64 + UInt64.ofNat i * L.strideU64`
- `L.hdrSpan base`, `L.arraySpan base`, `L.totalSpan base`, `L.elemSpan base i`
- `L.Valid base := (L.totalSpan base).Valid` (`Valid.of_spanValid`, `Valid.of_bounds`, `elemPtr_toNat`)

| Lemma | Purpose |
|---|---|
| `elemSpan_disjoint_elemSpan` | `i ≠ j` (`i, j < L.cap`) ⇒ `(L.elemSpan base i).Disjoint (L.elemSpan base j)` |
| `elemSpan_disjoint_hdr` | every element `i < L.cap` is disjoint from header `[base, +hdrSize)` |
| `hdrSpan_disjoint_elemSpan` | symmetric header-vs-element disjointness |
| `hdrSpan_disjoint_arraySpan` | header is disjoint from `[base + hdrSize, +cap * stride)` |
| `elemSpan_within_arraySpan`, `elemSpan_sub_arraySpan` | element `i < L.cap` fits inside `L.arraySpan base` |
| `elemSpan_within_totalSpan`, `elemSpan_sub_totalSpan` | element `i < L.cap` fits inside `L.totalSpan base` |
| `elem_field_in_elemSpan` | field span inside element `i` lifts to `L.elemSpan base i` |
| `elem_wspan_in_elemSpan` | `WSpan` inside element `i` lifts to `L.elemSpan base i` |
| `disjointSpans_elems`, `disjointSpans_hdr_elems` | pairwise `DisjointSpans` over `0..cap-1` (and with header) |
| `elem_memStackOr_preserves_other_elem` | element-`i` write preserves every `j ≠ i` (`AccMemUnchanged`) |
| `elem_memStackOr_preserves_hdr` | element-`i` write preserves header `[base, +hdrSize)` |
| `elem_stepFrame_preserves_other_elem`, `_hdr` | same from `AccountFrameAuto.StepFrame (WallOf [L.elemSpan base i])` |
| `elem_writesWithin_preserves_other_elem`, `_hdr` | same from `WritesWithin (inSpan (L.elemPtr base i) L.strideU64)` |
| `hdr_memStackOr_preserves_elem`, `hdr_stepFrame_preserves_elem` | header write preserves every element `j < L.cap` |
| `elemSpan_in_dirtyData`, `totalSpan_in_dirtyData` | lifts element/total spans to `b.inDirtyDataSlots dirty` |
| `stepFrame_elem_to_dirtyData` | lifts element `StepFrame` to `b.inDirtyDataSlots dirty` |
| `memStackOr_elem_to_dirtyData` | lifts element `MemStackOr` to `b.inDirtyDataSlots dirty` |

### 2. `StructArrayLens` & Chain Readbacks

`StructArrayLens L readElem` records `read_congr` on `[p, p + L.stride)`. Build one in one line
for any `svm_struct S` via `StructArrayLens.ofStruct L S.size hFit hCap S.read_congr`, for any
`svm_codec` via `StructArrayLens.ofCodec`, or for scalars (`u8`, `u16`, `u32`, `u64`, `i64`, `pubkey`).

| Lemma | Purpose |
|---|---|
| `readElem_eq_of_other_elem_write` | `readElem` at `j ≠ i` preserved across `MemStackOr` write at `i` |
| `readElem_eq_of_other_elem_stepFrame` | same from `StepFrame (WallOf [L.elemSpan base i])` |
| `readElem_eq_of_other_elem_writesWithin` | same from `WritesWithin (inSpan (L.elemPtr base i) L.strideU64)` |
| `readElem_eq_of_other_elem_structWrites` | same from `StructMemWrites` at element `i` |
| `readElem_eq_of_hdr_write`, `_stepFrame`, `_writesWithin` | `readElem` at `j` preserved across header writes |
| `readElem_eq_of_hdr_structWrites` | `readElem` at `j` preserved across header `StructMemWrites` |
| `readElem_eq_of_memStackOr`, `_empty`, `_stepFrame` | `readElem` at `j` unchanged across disjoint/stack writes |
| `readElem_eq_of_disjoint_write`, `_stepFrame` | `readElem` unchanged across write disjoint from `totalSpan` |
| `elemView_after_elem_write`, `elemSnapshot_after_elem_write` | pure array view updated only at index `i` |
| `readElem_eq_readBytes`, `readElem_eq_readBytes_codec` | lifts `readElem` to `readBytes (sliceBytes ba ...)` |
| `readElem_eq_readBytes_serializeTx` | lifts out of `b.sPre` to `sliceBytes (b.acct slot).data` |
| `readElem_serializeTx_codec` | `TypedStructCodec` specialization for `b.sPre` |
| `readElem_eq_readBytes_commitTx`, `readElem_commitTx_codec` | lifts across `commitTx` for dirty writable slots |
| `readElem_eq_of_slotReadback`, `slotReadback_codec` | lifts `SlotReadback` at element `j` to `sliceBytes` |
| `readElem_eq_of_commitReadback`, `commitReadback_codec` | lifts `ChainWireEnv` `CommitReadback` at element `j` |

### 3. Bounded Scans: `forAll`, `findFirst`, `count`, `fold`

All four scans have **backward** (safety: if `.ok`, invariant/witness/minimality/value +
`MemStackOr s0 s' (fun _ => False)`) and **forward constructive** (liveness: given pure invariant /
witness `k < L.cap` and `StackRoom s0 (cap * stepStack)` or `(k + 1) * stepStack`, returns `.ok`)
theorems. Both `ArrayLayout` combinators (`arrayForAll`, `arrayFindFirst`, `arrayFindFirstOrFail`,
`arrayCount`, `arrayFold`) and arbitrary first-order `LoopAuto` tail-recursive loops
(`u64_forAll_*`, `u64_findFirst_*`, `u64_count_*`, `u64_fold_*`, unfolded by `svm_array_loop_eqs`)
are supported.

| Operation | Backward Specs | Forward Constructive Specs |
|---|---|---|
| `arrayForAll` | `array_forAll_spec`, `_pure_spec` | `array_forAll_constructive`, `_pure_constructive` |
| `arrayForAll` (lens) | `array_forAll_spec_lens` | `array_forAll_constructive_lens` |
| `forLoop` (`forAll`) | `u64_forAll_spec`, `_pure_spec` | `u64_forAll_constructive`, `_pure_constructive` |
| `arrayFindFirst` | `array_findFirst_spec`, `_pure_spec`, `_lens` | `array_findFirst_constructive{,_all,_pure,_lens}` |
| `arrayFindFirstOrFail` | `array_findFirstOrFail_spec` | `array_findFirstOrFail_constructive` |
| `go` (`findFirst`) | `u64_findFirst_spec`, `_pred_spec` | `u64_findFirst_{pred_,}constructive_{all,hit}` |
| `arrayCount` | `array_count_spec`, `u64_count_spec` | `array_count_constructive`, `u64_count_constructive` |
| `arrayFold` | `array_fold_{spec,inv_spec,spec_lens}` | `array_fold_constructive`, `_lens`, `u64_fold_constructive` |
| Pure models | `natCount_{eq_zero_iff,pos_iff,update}` | `natFold_eq_of_eq`, `natSum_update`, `natSum_mono_prefix` |

### 4. `#check`-Verified Usage Example & Benchmarks

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify MathSpecs AccountFrameAuto LoopAuto TypedArrayAuto

#check @ArrayLayout.elemSpan_disjoint_elemSpan
#check @ArrayLayout.elemSpan_disjoint_hdr
#check @ArrayLayout.elemSpan_sub_arraySpan
#check @ArrayLayout.elemSpan_sub_totalSpan
#check @StructArrayLens.ofStruct
#check @StructArrayLens.readElem_eq_of_other_elem_write
#check @StructArrayLens.readElem_eq_of_hdr_write
#check @StructArrayLens.readElem_eq_readBytes_serializeTx
#check @StructArrayLens.readElem_eq_readBytes_commitTx
#check @array_forAll_spec_lens
#check @array_forAll_constructive_lens
#check @array_findFirst_spec_lens
#check @array_findFirst_constructive_lens
#check @array_count_spec
#check @array_count_constructive
#check @array_fold_inv_spec
#check @array_fold_constructive

namespace DocEx

svm_struct Header where
  | magic : u64 @ 0
  | count : u64 @ 8

svm_struct Slot where
  | owner  : pubkey @ 0
  | slotId : u64    @ 32
  | margin : u64    @ 40
  | active : u8     @ 48
  | pad0   : u8     @ 49
  | pad1   : u16    @ 50
  | tag    : u32    @ 52
  | extra  : u64    @ 56

def layout : ArrayLayout where
  hdrSize := Header.size.toNat
  stride  := Slot.size.toNat
  cap     := 8
  hStride := by decide
  hTotal  := by decide

theorem slotLens : StructArrayLens layout Slot.read :=
  StructArrayLens.ofStruct layout Slot.size (by decide) (by decide) Slot.read_congr

def findActiveById (base targetId : Ptr) (idx : UInt64) : SolanaM UInt64 :=
  if h : idx >= 8 then pure 8
  else do
    let lp := layout.elemPtr base idx.toNat
    let act ← Slot.get_active lp
    if act == 0 then findActiveById base targetId (idx + 1)
    else
      let sid ← Slot.get_slotId lp
      if sid == targetId then pure idx else findActiveById base targetId (idx + 1)
termination_by 8 - idx.toNat
decreasing_by
  all_goals (
    have hlt : idx < 8 := UInt64.not_le.mp h
    rw [idx_succ_toNat hlt]
    have hLt := UInt64.lt_iff_toNat_lt.mp hlt
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega)

theorem set_margin_preserves (base : Ptr) (hv : layout.Valid base) {i : Nat} (hi : i < 8)
    (v : UInt64) {s s' : SvmState}
    (hw : Slot.set_margin (layout.elemPtr base i) v s = .ok () s') :
    (∀ j, j < 8 → j ≠ i →
      Slot.read s' (layout.elemPtr base j) = Slot.read s (layout.elemPtr base j)) ∧
    Header.read s' base = Header.read s base := by
  have hvI : SpanValid (layout.elemPtr base i) Slot.size := layout.elemSpan_valid hv hi
  have hMem := Slot.set_margin_memStackOr_struct (layout.elemPtr base i) v s s' hvI hw
  exact ⟨fun j hj hne => slotLens.readElem_eq_of_other_elem_write hv hi hj hne.symm hMem,
    Header.read_eq_of_mem_agree (layout.hdrSpan_valid hv)
      (elem_memStackOr_preserves_hdr hv hi hMem)⟩

end DocEx
```

Checked 8-element `svm_struct` array (`64B` header + `8 × 64B` elements) benchmarks in
`LeanSVM.Verify.TypedArrayAuto.Bench` (`-DElab.async=false`, default `200000` budget):

| Benchmark | Target Operation | Heartbeats |
|---|---|---|
| `bench_write_preserves_other_and_hdr` | 2-field element write preserving other 7 elements + header | 713 |
| `bench_forAll_backward` | `arrayForAll` backward safety (`∀ i < 8, P i` + `MemStackOr`) | 39 |
| `bench_forAll_constructive` | `arrayForAll` forward execution (`StackRoom` budgeted) | 63 |
| `bench_findFirst_backward` | `arrayFindFirst` backward safety + minimality | 55 |
| `bench_findFirst_constructive` | `arrayFindFirst` forward execution from witness `k < 8` | 223 |
| `bench_count_backward` | `arrayCount` backward `cnt = natCount p 8` | 93 |
| `bench_count_constructive` | `arrayCount` forward execution | 123 |
| `bench_fold_backward` | `arrayFold` checked sum backward safety | 529 |
| `bench_fold_constructive` | `arrayFold` checked sum forward with overflow bound | 504 |
| `bench_firstOrder_loop` | `if idx >= 8` first-order loop via `svm_array_loop_eqs` | 159 |
| `bench_combined_8x64B` | Combined inline write + `forAll` + `findFirst` (bwd & fwd) | 1136 |

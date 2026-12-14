/-
  LeanSVM.Verify.TypedArrayAuto
  Generic Fixed-Stride Struct-Array & `findFirst`/`forAll`/`count`/`fold` Scan Verification Engine:
    1. `ArrayLayout`: header + `cap * stride` non-wrapping layout with `elemPtr`, `hdrSpan`,
       `arraySpan`, `totalSpan`, `elemSpan`, O(1) disjointness & inclusion lemmas, and
       `AccRegion` / `StepFrame` / `MemStackOr` / `TxSlotBundle` framing bridges.
    2. `StructArrayLens`: parameterized by any reader `readElem : SvmState → Ptr → α` with
       `read_congr` on `[p, p + stride)`, giving 1-line `readElem_eq_of_other_elem_write`,
       `readElem_eq_of_hdr_write`, `readElem_eq_of_memStackOr`, and `readElem_eq_readBytes`
       (`serializeTx` / `commitTx` readbacks).
    3. Generic bounded-array scans (`forLoop`, `arrayForAll`, `arrayFindFirst`, `arrayCount`,
       `arrayFold`, plus arbitrary `LoopAuto`-shape `go` loops) with BOTH backward safety AND
       forward constructive specs (including `StackRoom` budgets).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.TypedArray
import LeanSVM.Verify.LoopAuto
import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.TxCommitAuto
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.TypedArrayAuto

open LeanSVM LeanSVM.Verify MathSpecs AccountFrameAuto LoopAuto TxCommitFrame TxCommitAuto
open LeanSVM.Verify.SymExec (SymFrame WSpan)

/-! ### 1. `ArrayLayout` Geometry, `UInt64` Arithmetic, and Disjointness -/

/-- Fixed-capacity fixed-stride struct array layout: a `hdrSize`-byte leading header followed
    immediately by `cap` consecutive `stride`-byte elements. -/
structure ArrayLayout where
  hdrSize : Nat
  stride  : Nat
  cap     : Nat
  hStride : 0 < stride
  hTotal  : hdrSize + cap * stride < 2 ^ 64

namespace ArrayLayout

variable (L : ArrayLayout)

/-- Byte offset of element `i` from the account data base. -/
@[inline] def elemOff (i : Nat) : Nat := L.hdrSize + i * L.stride

/-- Total byte size of the array body (`cap * stride`). -/
@[inline] def arraySize : Nat := L.cap * L.stride

/-- Total byte size of header + array (`hdrSize + cap * stride`). -/
@[inline] def totalSize : Nat := L.hdrSize + L.cap * L.stride

/-- Header size as `UInt64`. -/
@[inline] def hdrSizeU64 : UInt64 := UInt64.ofNat L.hdrSize

/-- Element stride as `UInt64`. -/
@[inline] def strideU64 : UInt64 := UInt64.ofNat L.stride

/-- Array capacity as `UInt64`. -/
@[inline] def capU64 : UInt64 := UInt64.ofNat L.cap

/-- Array body size as `UInt64`. -/
@[inline] def arraySizeU64 : UInt64 := UInt64.ofNat L.arraySize

/-- Total size (header + array) as `UInt64`. -/
@[inline] def totalSizeU64 : UInt64 := UInt64.ofNat L.totalSize

/-- Pointer to element `i` starting at `base + hdrSize`. -/
@[inline] def elemPtr (base : Ptr) (i : Nat) : Ptr :=
  base + L.hdrSizeU64 + UInt64.ofNat i * L.strideU64

/-- Header `AccRegion` `[base, base + hdrSize)`. -/
@[inline] def hdrSpan (base : Ptr) : AccRegion := (base, L.hdrSizeU64)

/-- Array body `AccRegion` `[base + hdrSize, base + hdrSize + cap * stride)`. -/
@[inline] def arraySpan (base : Ptr) : AccRegion := (base + L.hdrSizeU64, L.arraySizeU64)

/-- Combined header + array `AccRegion` `[base, base + hdrSize + cap * stride)`. -/
@[inline] def totalSpan (base : Ptr) : AccRegion := (base, L.totalSizeU64)

/-- Element `i` `AccRegion` `[elemPtr base i, elemPtr base i + stride)`. -/
@[inline] def elemSpan (base : Ptr) (i : Nat) : AccRegion := (L.elemPtr base i, L.strideU64)

/-- Validity of `L` at `base`: strictly above stack memory without 64-bit address wrap. -/
abbrev Valid (base : Ptr) : Prop := (L.totalSpan base).Valid

/-- Construct an `ArrayLayout` directly from a `TypedStructArray`. -/
def ofTypedStructArray {H E : Type} (sa : TypedStructArray H E) (hStride : 0 < sa.stride.toNat) :
    ArrayLayout where
  hdrSize := sa.hdr.size.toNat
  stride  := sa.stride.toNat
  cap     := sa.count.toNat
  hStride := hStride
  hTotal  := sa.hTotNW

theorem cap_lt : L.cap < 2 ^ 64 :=
  Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_right L.cap L.hStride) (Nat.le_add_left _ _))
    L.hTotal

theorem hdrSize_lt : L.hdrSize < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) L.hTotal

theorem arraySize_lt : L.arraySize < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) L.hTotal

theorem stride_lt_of_pos (hCap : 0 < L.cap) : L.stride < 2 ^ 64 :=
  Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_left L.stride hCap) (Nat.le_add_left _ _))
    L.hTotal

theorem stride_lt_of_lt {i : Nat} (hi : i < L.cap) : L.stride < 2 ^ 64 :=
  L.stride_lt_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)

theorem hdrSizeU64_toNat : L.hdrSizeU64.toNat = L.hdrSize := by
  rw [hdrSizeU64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt L.hdrSize_lt]

theorem arraySizeU64_toNat : L.arraySizeU64.toNat = L.arraySize := by
  rw [arraySizeU64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt L.arraySize_lt]

theorem totalSizeU64_toNat : L.totalSizeU64.toNat = L.totalSize := by
  have hT : L.totalSize < 2 ^ 64 := L.hTotal
  rw [totalSizeU64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hT]

theorem capU64_toNat : L.capU64.toNat = L.cap := by
  rw [capU64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt L.cap_lt]

theorem strideU64_toNat_of_pos (hCap : 0 < L.cap) : L.strideU64.toNat = L.stride := by
  rw [strideU64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (L.stride_lt_of_pos hCap)]

theorem strideU64_toNat {i : Nat} (hi : i < L.cap) : L.strideU64.toNat = L.stride :=
  L.strideU64_toNat_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)

theorem lt_two_pow_64 {i : Nat} (hi : i < L.cap) : i < 2 ^ 64 :=
  Nat.lt_trans hi L.cap_lt

theorem ofNat_toNat_of_lt {i : Nat} (hi : i < L.cap) : (UInt64.ofNat i).toNat = i := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (L.lt_two_pow_64 hi)]

theorem ofNat_ne_of_lt {i j : Nat} (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j) :
    UInt64.ofNat i ≠ UInt64.ofNat j := fun hEq => by
  have h := congrArg UInt64.toNat hEq
  rw [L.ofNat_toNat_of_lt hi, L.ofNat_toNat_of_lt hj] at h
  exact hne h

theorem elemPtr_eq_add_off (base : Ptr) (i : Nat) :
    L.elemPtr base i = base + UInt64.ofNat (L.elemOff i) := by
  unfold elemPtr elemOff hdrSizeU64 strideU64
  rw [u64_add_assoc, ← UInt64.ofNat_mul, ← UInt64.ofNat_add]

theorem elemPtr_eq_arraySlotPtr (base : Ptr) (i : Nat) :
    L.elemPtr base i = arraySlotPtr base L.hdrSizeU64 L.strideU64 (UInt64.ofNat i) := rfl

theorem elemPtr_eq_slotAddr (base : Ptr) (i : Nat) :
    L.elemPtr base i = slotAddr (base + L.hdrSizeU64) (UInt64.ofNat i) L.strideU64 := rfl

theorem elemPtr_u64 (base idx : Ptr) :
    L.elemPtr base idx.toNat = base + L.hdrSizeU64 + idx * L.strideU64 := by
  unfold elemPtr; rw [UInt64.ofNat_toNat]

theorem Valid.aboveStack {base : Ptr} (hv : L.Valid base) : STACK_MEM_HI.toNat ≤ base.toNat :=
  hv.1

theorem Valid.noWrap {base : Ptr} (hv : L.Valid base) :
    base.toNat + L.hdrSize + L.cap * L.stride < 2 ^ 64 := by
  have h := hv.2
  change base.toNat + L.totalSizeU64.toNat < 2 ^ 64 at h
  rw [L.totalSizeU64_toNat] at h
  unfold totalSize at h
  omega

theorem Valid.of_bounds {base : Ptr} (hAb : STACK_MEM_HI.toNat ≤ base.toNat)
    (hNW : base.toNat + L.hdrSize + L.cap * L.stride < 2 ^ 64) : L.Valid base := by
  refine ⟨hAb, ?_⟩
  change base.toNat + L.totalSizeU64.toNat < 2 ^ 64
  rw [L.totalSizeU64_toNat]
  unfold totalSize
  omega

theorem Valid.of_spanValid {base sz : Ptr} (hv : SpanValid base sz)
    (hFit : L.totalSize ≤ sz.toNat) : L.Valid base :=
  hv.mono (by change L.totalSizeU64.toNat ≤ sz.toNat; rw [L.totalSizeU64_toNat]; exact hFit)

theorem Valid.to_arraySlotFrame {base : Ptr} (hCap : 0 < L.cap) (hv : L.Valid base) :
    ArraySlotFrame base L.hdrSizeU64 L.strideU64 L.capU64 :=
  ⟨hv.aboveStack, by
    rw [L.hdrSizeU64_toNat, L.capU64_toNat, L.strideU64_toNat_of_pos hCap]
    exact hv.noWrap⟩

theorem Valid.of_arraySlotFrame {base : Ptr} (hCap : 0 < L.cap)
    (hf : ArraySlotFrame base L.hdrSizeU64 L.strideU64 L.capU64) : L.Valid base := by
  refine Valid.of_bounds L hf.aboveStack ?_
  have h := hf.noWrap
  rwa [L.hdrSizeU64_toNat, L.capU64_toNat, L.strideU64_toNat_of_pos hCap] at h

theorem elemPtr_toNat {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap) :
    (L.elemPtr base i).toNat = base.toNat + L.hdrSize + i * L.stride := by
  have hnw := hv.noWrap
  have hMul : i * L.stride ≤ L.cap * L.stride := Nat.mul_le_mul_right _ (Nat.le_of_lt hi)
  rw [L.elemPtr_eq_add_off, u64_add_ofNat_toNat_noWrap (by unfold elemOff; omega)]
  unfold elemOff; omega

theorem arrBase_toNat {base : Ptr} (hv : L.Valid base) :
    (base + L.hdrSizeU64).toNat = base.toNat + L.hdrSize := by
  have hnw := hv.noWrap
  rw [u64_add_toNat_noWrap (by rw [L.hdrSizeU64_toNat]; omega), L.hdrSizeU64_toNat]

theorem hdrSpan_valid {base : Ptr} (hv : L.Valid base) : (L.hdrSpan base).Valid := by
  have hnw := hv.noWrap
  refine ⟨hv.aboveStack, ?_⟩
  change base.toNat + L.hdrSizeU64.toNat < 2 ^ 64
  rw [L.hdrSizeU64_toNat]
  omega

theorem arraySpan_valid {base : Ptr} (hv : L.Valid base) : (L.arraySpan base).Valid := by
  have hnw := hv.noWrap
  have hArr := L.arrBase_toNat hv
  refine ⟨by change STACK_MEM_HI.toNat ≤ (base + L.hdrSizeU64).toNat; rw [hArr]; have := hv.aboveStack; omega, ?_⟩
  change (base + L.hdrSizeU64).toNat + L.arraySizeU64.toNat < 2 ^ 64
  rw [hArr, L.arraySizeU64_toNat]
  unfold arraySize
  omega

theorem elemSpan_valid {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap) :
    (L.elemSpan base i).Valid := by
  have hnw := hv.noWrap
  have hp := L.elemPtr_toNat hv hi
  have hStep : (i + 1) * L.stride ≤ L.cap * L.stride := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hStep
  refine ⟨by change STACK_MEM_HI.toNat ≤ (L.elemPtr base i).toNat; rw [hp]; have := hv.aboveStack; omega, ?_⟩
  change (L.elemPtr base i).toNat + L.strideU64.toNat < 2 ^ 64
  rw [hp, L.strideU64_toNat hi]
  omega

/-- Two distinct element spans `[elemPtr base i, +stride)` and `[elemPtr base j, +stride)`
    are disjoint in exact `Nat` arithmetic. -/
theorem elemSpan_disjoint_elemSpan {base : Ptr} (hv : L.Valid base)
    {i j : Nat} (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j) :
    (L.elemSpan base i).Disjoint (L.elemSpan base j) := by
  have hpi := L.elemPtr_toNat hv hi
  have hpj := L.elemPtr_toNat hv hj
  have hSi := L.strideU64_toNat hi
  unfold AccRegion.Disjoint spansDisjoint elemSpan
  dsimp only
  rw [hpi, hpj, hSi]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hLe : (i + 1) * L.stride ≤ j * L.stride := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hLe
    omega
  · right
    have hLe : (j + 1) * L.stride ≤ i * L.stride := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at hLe
    omega

/-- Every element span `i < cap` is disjoint from the header `[base, base + hdrSize)`. -/
theorem elemSpan_disjoint_hdr {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap) :
    (L.elemSpan base i).Disjoint (L.hdrSpan base) := by
  have hpi := L.elemPtr_toNat hv hi
  unfold AccRegion.Disjoint spansDisjoint elemSpan hdrSpan
  dsimp only
  rw [hpi, L.hdrSizeU64_toNat]
  right
  omega

/-- Symmetric header-vs-element disjointness. -/
theorem hdrSpan_disjoint_elemSpan {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap) :
    (L.hdrSpan base).Disjoint (L.elemSpan base i) :=
  (L.elemSpan_disjoint_hdr hv hi).symm

/-- Header `[base, base + hdrSize)` is disjoint from the array body `[base + hdrSize, ...)`. -/
theorem hdrSpan_disjoint_arraySpan {base : Ptr} (hv : L.Valid base) :
    (L.hdrSpan base).Disjoint (L.arraySpan base) := by
  unfold AccRegion.Disjoint spansDisjoint hdrSpan arraySpan
  dsimp only
  rw [L.arrBase_toNat hv, L.hdrSizeU64_toNat]
  left
  exact Nat.le_refl _

/-- Element `i < cap` lies within `arraySpan base`. -/
theorem elemSpan_within_arraySpan {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap) :
    (L.elemSpan base i).Within (L.arraySpan base) := by
  have hpi := L.elemPtr_toNat hv hi
  have hArr := L.arrBase_toNat hv
  have hStep : (i + 1) * L.stride ≤ L.cap * L.stride := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hStep
  unfold AccRegion.Within elemSpan arraySpan
  dsimp only
  rw [hpi, hArr, L.strideU64_toNat hi, L.arraySizeU64_toNat]
  unfold arraySize
  exact ⟨by omega, by omega⟩

theorem elemSpan_sub_arraySpan {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap)
    {x : Ptr} (hx : inSpan (L.elemPtr base i) L.strideU64 x) :
    inSpan (L.arraySpan base).1 (L.arraySpan base).2 x :=
  (L.elemSpan_within_arraySpan hv hi).mem hx

/-- Element `i < cap` lies within `totalSpan base`. -/
theorem elemSpan_within_totalSpan {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap) :
    (L.elemSpan base i).Within (L.totalSpan base) := by
  have hpi := L.elemPtr_toNat hv hi
  have hStep : (i + 1) * L.stride ≤ L.cap * L.stride := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, Nat.one_mul] at hStep
  unfold AccRegion.Within elemSpan totalSpan
  dsimp only
  rw [hpi, L.strideU64_toNat hi, L.totalSizeU64_toNat]
  unfold totalSize
  exact ⟨by omega, by omega⟩

theorem elemSpan_sub_totalSpan {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap)
    {x : Ptr} (hx : inSpan (L.elemPtr base i) L.strideU64 x) :
    inSpan base L.totalSizeU64 x :=
  (L.elemSpan_within_totalSpan hv hi).mem hx

/-- Header `[base, base + hdrSize)` lies within `totalSpan base`. -/
theorem hdrSpan_within_totalSpan : (L.hdrSpan base).Within (L.totalSpan base) := by
  unfold AccRegion.Within hdrSpan totalSpan
  dsimp only
  rw [L.hdrSizeU64_toNat, L.totalSizeU64_toNat]
  unfold totalSize
  exact ⟨Nat.le_refl _, by omega⟩

theorem hdrSpan_sub_totalSpan {x : Ptr} (hx : inSpan base L.hdrSizeU64 x) :
    inSpan base L.totalSizeU64 x :=
  (L.hdrSpan_within_totalSpan (base := base)).mem hx

/-- Array body lies within `totalSpan base`. -/
theorem arraySpan_within_totalSpan {base : Ptr} (hv : L.Valid base) :
    (L.arraySpan base).Within (L.totalSpan base) := by
  unfold AccRegion.Within arraySpan totalSpan
  dsimp only
  rw [L.arrBase_toNat hv, L.arraySizeU64_toNat, L.totalSizeU64_toNat]
  unfold arraySize totalSize
  exact ⟨by omega, by omega⟩

theorem arraySpan_sub_totalSpan {base : Ptr} (hv : L.Valid base) {x : Ptr}
    (hx : inSpan (L.arraySpan base).1 (L.arraySpan base).2 x) :
    inSpan base L.totalSizeU64 x :=
  (L.arraySpan_within_totalSpan hv).mem hx

theorem elem_field_in_elemSpan {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap)
    {off w : UInt64} (hFit : off.toNat + w.toNat ≤ L.stride) {x : Ptr}
    (hx : inSpan (L.elemPtr base i + off) w x) :
    inSpan (L.elemPtr base i) L.strideU64 x :=
  (L.elemSpan_valid hv hi).inSpan_sub
    (by change off.toNat + w.toNat ≤ L.strideU64.toNat; rw [L.strideU64_toNat hi]; exact hFit) hx

theorem elem_wspan_in_elemSpan {base : Ptr} (hv : L.Valid base) {i : Nat} (hi : i < L.cap)
    {off : UInt64} {w : Nat} (hFit : off.toNat + w ≤ L.stride) {x : Ptr}
    (hx : WSpan (L.elemPtr base i + off) w x) :
    inSpan (L.elemPtr base i) L.strideU64 x := by
  have hvI := L.elemSpan_valid hv hi
  have hFit' : off.toNat + w ≤ L.strideU64.toNat := by rw [L.strideU64_toNat hi]; exact hFit
  have hnw := (hvI.field_noWrap hFit').2.1
  have hx' := (WSpan.iff_inSpanNat hnw).mp hx
  exact hvI.inSpanNat_sub hFit' hx'

theorem hdr_wspan_in_hdrSpan {base : Ptr} (hv : L.Valid base)
    {off : UInt64} {w : Nat} (hFit : off.toNat + w ≤ L.hdrSize) {x : Ptr}
    (hx : WSpan (base + off) w x) :
    inSpan base L.hdrSizeU64 x := by
  have hvH := L.hdrSpan_valid hv
  have hFit' : off.toNat + w ≤ L.hdrSizeU64.toNat := by rw [L.hdrSizeU64_toNat]; exact hFit
  have hnw := (hvH.field_noWrap hFit').2.1
  have hx' := (WSpan.iff_inSpanNat hnw).mp hx
  exact hvH.inSpanNat_sub hFit' hx'

/-- `[hdrSpan base, arraySpan base]` are `DisjointSpans`. -/
theorem disjointSpans_hdr_array {base : Ptr} (hv : L.Valid base) :
    DisjointSpans [L.hdrSpan base, L.arraySpan base] :=
  DisjointSpans.cons
    (fun q hq => by
      simp only [List.mem_singleton] at hq
      subst hq; exact L.hdrSpan_disjoint_arraySpan hv)
    (DisjointSpans.cons (fun _ hq => absurd hq List.not_mem_nil) DisjointSpans.nil)

private theorem pairwise_finRange_elems {base : Ptr} (hv : L.Valid base) :
    ∀ n start (_ : start + n ≤ L.cap),
      DisjointSpans ((List.finRange n).map fun i => L.elemSpan base (start + i.val)) := by
  intro n
  induction n with
  | zero => intro start _; simp [DisjointSpans.nil]
  | succ k ih =>
    intro start hk
    rw [List.finRange_succ, List.map_cons, List.map_map]
    refine DisjointSpans.cons ?_ ?_
    · intro q hq
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
      have hJl := j.isLt
      exact L.elemSpan_disjoint_elemSpan hv
        (by rw [Fin.val_zero]; omega)
        (by rw [Fin.val_succ]; omega)
        (by rw [Fin.val_zero, Fin.val_succ]; omega)
    · have := ih (start + 1) (by omega)
      simpa [Function.comp_def, Fin.val_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this

/-- All `cap` element spans are pairwise `DisjointSpans`. -/
theorem disjointSpans_elems {base : Ptr} (hv : L.Valid base) :
    DisjointSpans ((List.finRange L.cap).map fun i => L.elemSpan base i.val) := by
  simpa [Nat.zero_add] using L.pairwise_finRange_elems hv L.cap 0 (by omega)

/-- The complete partition `hdrSpan :: elems` is pairwise `DisjointSpans`. -/
theorem disjointSpans_hdr_elems {base : Ptr} (hv : L.Valid base) :
    DisjointSpans (L.hdrSpan base :: (List.finRange L.cap).map fun i => L.elemSpan base i.val) :=
  DisjointSpans.cons
    (fun q hq => by
      rcases List.mem_map.mp hq with ⟨i, _, rfl⟩
      exact L.hdrSpan_disjoint_elemSpan hv i.isLt)
    (L.disjointSpans_elems hv)

end ArrayLayout

/-! ### 2. `AccRegion` / `StepFrame` / `MemStackOr` Element-Write Framing Bridges -/

section Framing

variable {L : ArrayLayout} {base : Ptr} {i j k : Nat} {s s' : SvmState}

theorem elem_memStackOr_preserves_other_elem (hv : L.Valid base)
    (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j)
    (hMem : MemStackOr s s' (inSpan (L.elemPtr base i) L.strideU64)) :
    AccMemUnchanged s s' (L.elemPtr base j) L.strideU64 :=
  hMem.accMemUnchanged (L.elemSpan_valid hv hj)
    (fun _ hx => (L.elemSpan_disjoint_elemSpan hv hi hj hne).not_mem hx)

theorem elem_memStackOr_preserves_hdr (hv : L.Valid base) (hi : i < L.cap)
    (hMem : MemStackOr s s' (inSpan (L.elemPtr base i) L.strideU64)) :
    AccMemUnchanged s s' base L.hdrSizeU64 :=
  hMem.accMemUnchanged (L.hdrSpan_valid hv)
    (fun _ hx => (L.elemSpan_disjoint_hdr hv hi).not_mem hx)

theorem hdr_memStackOr_preserves_elem (hv : L.Valid base) (hj : j < L.cap)
    (hMem : MemStackOr s s' (inSpan base L.hdrSizeU64)) :
    AccMemUnchanged s s' (L.elemPtr base j) L.strideU64 :=
  hMem.accMemUnchanged (L.elemSpan_valid hv hj)
    (fun _ hx => (L.hdrSpan_disjoint_elemSpan hv hj).not_mem hx)

theorem array_memStackOr_preserves_hdr (hv : L.Valid base)
    (hMem : MemStackOr s s' (inSpan (L.arraySpan base).1 (L.arraySpan base).2)) :
    AccMemUnchanged s s' base L.hdrSizeU64 :=
  hMem.accMemUnchanged (L.hdrSpan_valid hv)
    (fun _ hx => (L.hdrSpan_disjoint_arraySpan hv).symm.not_mem hx)

theorem elem_memStackOr_to_arraySpan (hv : L.Valid base) (hi : i < L.cap)
    (hMem : MemStackOr s s' (inSpan (L.elemPtr base i) L.strideU64)) :
    MemStackOr s s' (inSpan (L.arraySpan base).1 (L.arraySpan base).2) :=
  hMem.weaken (fun _ hx => L.elemSpan_sub_arraySpan hv hi hx)

theorem elem_memStackOr_to_totalSpan (hv : L.Valid base) (hi : i < L.cap)
    (hMem : MemStackOr s s' (inSpan (L.elemPtr base i) L.strideU64)) :
    MemStackOr s s' (inSpan base L.totalSizeU64) :=
  hMem.weaken (fun _ hx => L.elemSpan_sub_totalSpan hv hi hx)

theorem hdr_memStackOr_to_totalSpan
    (hMem : MemStackOr s s' (inSpan base L.hdrSizeU64)) :
    MemStackOr s s' (inSpan base L.totalSizeU64) :=
  hMem.weaken (fun _ hx => L.hdrSpan_sub_totalSpan hx)

theorem array_memStackOr_to_totalSpan (hv : L.Valid base)
    (hMem : MemStackOr s s' (inSpan (L.arraySpan base).1 (L.arraySpan base).2)) :
    MemStackOr s s' (inSpan base L.totalSizeU64) :=
  hMem.weaken (fun _ hx => L.arraySpan_sub_totalSpan hv hx)

theorem elem_stepFrame_to_memStackOr {W : Ptr → Prop}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSub : ∀ x, W x → inSpan (L.elemPtr base i) L.strideU64 x)
    (hStep : StepFrame W k s s') :
    MemStackOr s s' (inSpan (L.elemPtr base i) L.strideU64) :=
  (hStep.weaken hSub).to_memStackOr hHi

theorem elem_stepFrame_preserves_other_elem (hv : L.Valid base)
    (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hStep : StepFrame (WallOf [L.elemSpan base i]) k s s') :
    AccMemUnchanged s s' (L.elemPtr base j) L.strideU64 :=
  elem_memStackOr_preserves_other_elem hv hi hj hne
    (elem_stepFrame_to_memStackOr hHi
      (fun _ hx => by simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx; exact hx) hStep)

theorem elem_stepFrame_preserves_hdr (hv : L.Valid base) (hi : i < L.cap)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hStep : StepFrame (WallOf [L.elemSpan base i]) k s s') :
    AccMemUnchanged s s' base L.hdrSizeU64 :=
  elem_memStackOr_preserves_hdr hv hi
    (elem_stepFrame_to_memStackOr hHi
      (fun _ hx => by simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx; exact hx) hStep)

theorem hdr_stepFrame_preserves_elem (hv : L.Valid base) (hj : j < L.cap)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hStep : StepFrame (WallOf [L.hdrSpan base]) k s s') :
    AccMemUnchanged s s' (L.elemPtr base j) L.strideU64 :=
  hdr_memStackOr_preserves_elem hv hj
    ((hStep.weaken
      (fun _ hx => by simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx; exact hx)).to_memStackOr hHi)

theorem elem_stepFrame_to_arraySpan (hv : L.Valid base) (hi : i < L.cap)
    (hStep : StepFrame (WallOf [L.elemSpan base i]) k s s') :
    StepFrame (WallOf [L.arraySpan base]) k s s' :=
  hStep.weaken fun _ hx => by
    simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx ⊢
    exact L.elemSpan_sub_arraySpan hv hi hx

theorem elem_stepFrame_to_totalSpan (hv : L.Valid base) (hi : i < L.cap)
    (hStep : StepFrame (WallOf [L.elemSpan base i]) k s s') :
    StepFrame (WallOf [L.totalSpan base]) k s s' :=
  hStep.weaken fun _ hx => by
    simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx ⊢
    exact L.elemSpan_sub_totalSpan hv hi hx

theorem hdr_stepFrame_to_totalSpan
    (hStep : StepFrame (WallOf [L.hdrSpan base]) k s s') :
    StepFrame (WallOf [L.totalSpan base]) k s s' :=
  hStep.weaken fun _ hx => by
    simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx ⊢
    exact L.hdrSpan_sub_totalSpan hx

theorem elem_wspan_to_stepFrame (hv : L.Valid base) (hi : i < L.cap)
    {off : UInt64} {w : Nat} (hFit : off.toNat + w ≤ L.stride)
    (hStep : StepFrame (WSpan (L.elemPtr base i + off) w) k s s') :
    StepFrame (WallOf [L.elemSpan base i]) k s s' :=
  hStep.to_region (L.elemSpan_valid hv hi) (by rw [L.strideU64_toNat hi]; exact hFit)

theorem elem_writesWithin_preserves_other_elem {β : Type} (hv : L.Valid base)
    (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j)
    {m : SolanaM β} {r : β}
    (hw : WritesWithin (inSpan (L.elemPtr base i) L.strideU64) m)
    (hok : m s = .ok r s') :
    AccMemUnchanged s s' (L.elemPtr base j) L.strideU64 :=
  elem_memStackOr_preserves_other_elem hv hi hj hne (MemStackOr.of_acc_writesWithin hw hok)

theorem elem_writesWithin_preserves_hdr {β : Type} (hv : L.Valid base) (hi : i < L.cap)
    {m : SolanaM β} {r : β}
    (hw : WritesWithin (inSpan (L.elemPtr base i) L.strideU64) m)
    (hok : m s = .ok r s') :
    AccMemUnchanged s s' base L.hdrSizeU64 :=
  elem_memStackOr_preserves_hdr hv hi (MemStackOr.of_acc_writesWithin hw hok)

theorem disjoint_memStackOr_preserves_totalSpan (hv : L.Valid base) {q sz : Ptr}
    (hDisj : spansDisjoint q sz base L.totalSizeU64)
    (hMem : MemStackOr s s' (inSpan q sz)) :
    AccMemUnchanged s s' base L.totalSizeU64 :=
  hMem.accMemUnchanged hv (fun _ hx => not_inSpan_of_spansDisjoint hDisj hx)

theorem disjoint_stepFrame_preserves_totalSpan (hv : L.Valid base) {q sz : Ptr}
    (hDisj : spansDisjoint q sz base L.totalSizeU64)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hStep : StepFrame (WallOf [(q, sz)]) k s s') :
    AccMemUnchanged s s' base L.totalSizeU64 :=
  disjoint_memStackOr_preserves_totalSpan hv hDisj
    ((hStep.weaken (fun _ hx => by simpa [WallOf] using hx)).to_memStackOr hHi)

private theorem bundle_dataSpanValid {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (b : TxSlotBundle c metas signers ix progId m) {slot : Fin m} (hnd : b.nonDup slot = true)
    (hFit : L.totalSize ≤ (b.acct slot).data.size) :
    L.Valid (b.dataPtr slot.val) := by
  have hv := (b.slot_spanValid hnd).1
  have hInfo := b.slot_info hnd
  have hMax : (b.acct slot).data.size < 2 ^ 64 := by omega
  exact ArrayLayout.Valid.of_spanValid L hv (by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMax]; exact hFit)

theorem totalSpan_in_dirtyData {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (b : TxSlotBundle c metas signers ix progId m) {slot : Fin m} {dirty : List Nat}
    (hMem : slot.val ∈ dirty) (hnd : b.nonDup slot = true)
    (hFit : L.totalSize ≤ (b.acct slot).data.size) :
    ∀ x, inSpan (b.dataPtr slot.val) L.totalSizeU64 x → b.inDirtyDataSlots dirty x := by
  have hIn := inDirtyDataSlots_of_field b hMem hnd (off := 0) (size := L.totalSizeU64)
    (by
      change (0 : UInt64).toNat + L.totalSizeU64.toNat ≤ (b.acct slot).data.size
      rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add, L.totalSizeU64_toNat]
      exact hFit)
  simpa only [u64_add_0] using hIn

theorem elemSpan_in_dirtyData {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (b : TxSlotBundle c metas signers ix progId m) {slot : Fin m} {dirty : List Nat}
    (hMem : slot.val ∈ dirty) (hnd : b.nonDup slot = true)
    (hFit : L.totalSize ≤ (b.acct slot).data.size) {idx : Nat} (hi : idx < L.cap) :
    ∀ x, inSpan (L.elemPtr (b.dataPtr slot.val) idx) L.strideU64 x →
      b.inDirtyDataSlots dirty x := fun x hx =>
  totalSpan_in_dirtyData b hMem hnd hFit x
    (L.elemSpan_sub_totalSpan (bundle_dataSpanValid b hnd hFit) hi hx)

theorem stepFrame_elem_to_dirtyData {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (b : TxSlotBundle c metas signers ix progId m) {slot : Fin m} {dirty : List Nat}
    (hMem : slot.val ∈ dirty) (hnd : b.nonDup slot = true)
    (hFit : L.totalSize ≤ (b.acct slot).data.size) {idx : Nat} (hi : idx < L.cap)
    (hStep : StepFrame (WallOf [L.elemSpan (b.dataPtr slot.val) idx]) k s s') :
    StepFrame (b.inDirtyDataSlots dirty) k s s' :=
  hStep.weaken fun x hx => by
    simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx
    exact elemSpan_in_dirtyData b hMem hnd hFit hi x hx

theorem stepFrame_total_to_dirtyData {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (b : TxSlotBundle c metas signers ix progId m) {slot : Fin m} {dirty : List Nat}
    (hMem : slot.val ∈ dirty) (hnd : b.nonDup slot = true)
    (hFit : L.totalSize ≤ (b.acct slot).data.size)
    (hStep : StepFrame (WallOf [L.totalSpan (b.dataPtr slot.val)]) k s s') :
    StepFrame (b.inDirtyDataSlots dirty) k s s' :=
  hStep.weaken fun x hx => by
    simp only [WallOf.cons_iff, WallOf.nil_iff, or_false] at hx
    exact totalSpan_in_dirtyData b hMem hnd hFit x hx

theorem memStackOr_elem_to_dirtyData {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (b : TxSlotBundle c metas signers ix progId m) {slot : Fin m} {dirty : List Nat}
    (hMem : slot.val ∈ dirty) (hnd : b.nonDup slot = true)
    (hFit : L.totalSize ≤ (b.acct slot).data.size) {idx : Nat} (hi : idx < L.cap)
    (hFr : MemStackOr s s' (inSpan (L.elemPtr (b.dataPtr slot.val) idx) L.strideU64)) :
    MemStackOr s s' (b.inDirtyDataSlots dirty) :=
  hFr.weaken (elemSpan_in_dirtyData b hMem hnd hFit hi)

end Framing

/-! ### 3. `StructArrayLens` Bridge (`readElem`, `readBytes`, `serializeTx`, `commitTx`) -/

/-- Lens certifying that element reader `readElem : SvmState → Ptr → α` depends only on the
    `L.stride`-byte span `[p, p + L.stride)`. -/
structure StructArrayLens {α : Type} (L : ArrayLayout) (readElem : SvmState → Ptr → α) : Prop where
  read_congr : ∀ {s1 s2 : SvmState} {p : Ptr},
    SpanValid p L.strideU64 →
    (∀ a, inSpan p L.strideU64 a → s2.mem a = s1.mem a) →
    readElem s2 p = readElem s1 p

namespace StructArrayLens

/-- Build a `StructArrayLens` from any `svm_struct` `read_congr` theorem (with `elemSize ≤ L.stride`). -/
theorem ofStruct {α : Type} (L : ArrayLayout) {readElem : SvmState → Ptr → α}
    (elemSize : UInt64) (hFit : elemSize.toNat ≤ L.stride) (hCap : 0 < L.cap)
    (hCongr : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p elemSize → (∀ a, inSpan p elemSize a → s2.mem a = s1.mem a) →
      readElem s2 p = readElem s1 p) :
    StructArrayLens L readElem where
  read_congr hv hMem :=
    have hvE : SpanValid _ elemSize :=
      hv.mono (by rw [L.strideU64_toNat_of_pos hCap]; exact hFit)
    hCongr hvE fun a ha =>
      hMem a (inSpan_mono (Nat.le_refl _) (by rw [L.strideU64_toNat_of_pos hCap]; omega) ha)

/-- Build a `StructArrayLens` from a `TypedStructCodec` (`svm_codec S`). -/
theorem ofCodec {α : Type} (L : ArrayLayout) (c : TypedStructCodec α)
    (hFit : c.size.toNat ≤ L.stride) (hCap : 0 < L.cap) :
    StructArrayLens L c.read where
  read_congr hv hMem :=
    have hvE : SpanValid _ c.size :=
      hv.mono (by rw [L.strideU64_toNat_of_pos hCap]; exact hFit)
    c.read_local hvE fun a ha =>
      (hMem a (inSpan_mono (Nat.le_refl _) (by rw [L.strideU64_toNat_of_pos hCap]; omega) ha)).symm

theorem u8 (L : ArrayLayout) (hCap : 0 < L.cap) : StructArrayLens L SvmState.readU8 :=
  ofStruct L 1 (by have := L.hStride; change 1 ≤ L.stride; omega) hCap fun _ hMem =>
    hMem _ ⟨Nat.le_refl _, by change _ < _ + 1; omega⟩

theorem u16 (L : ArrayLayout) (hFit : 2 ≤ L.stride) (hCap : 0 < L.cap) :
    StructArrayLens L SvmState.readU16 :=
  ofStruct L 2 hFit hCap fun hv hMem =>
    (readU16_eq_of_memEqRange (Nat.le_of_lt hv.2) fun a ha => (hMem a ha).symm).symm

theorem u32 (L : ArrayLayout) (hFit : 4 ≤ L.stride) (hCap : 0 < L.cap) :
    StructArrayLens L SvmState.readU32 :=
  ofStruct L 4 hFit hCap fun hv hMem =>
    (readU32_eq_of_memEqRange (Nat.le_of_lt hv.2) fun a ha => (hMem a ha).symm).symm

theorem u64 (L : ArrayLayout) (hFit : 8 ≤ L.stride) (hCap : 0 < L.cap) :
    StructArrayLens L SvmState.readU64 :=
  ofStruct L 8 hFit hCap fun hv hMem =>
    (readU64_eq_of_memEqRange (Nat.le_of_lt hv.2) fun a ha => (hMem a ha).symm).symm

theorem i64 (L : ArrayLayout) (hFit : 8 ≤ L.stride) (hCap : 0 < L.cap) :
    StructArrayLens L SvmState.readI64 :=
  ofStruct L 8 hFit hCap fun hv hMem =>
    (readI64_eq_of_memEqRange (Nat.le_of_lt hv.2) fun a ha => (hMem a ha).symm).symm

theorem pubkey (L : ArrayLayout) (hFit : 32 ≤ L.stride) (hCap : 0 < L.cap) :
    StructArrayLens L readPubkey :=
  ofStruct L 32 hFit hCap fun hv hMem =>
    (readPubkey_eq_of_memEqRange (Nat.le_of_lt hv.2) fun a ha => (hMem a ha).symm).symm

section Lemmas

variable {α : Type} {L : ArrayLayout} {readElem : SvmState → Ptr → α}
  (lens : StructArrayLens L readElem) {base : Ptr} {i j k : Nat} {s1 s2 : SvmState}

include lens in
theorem readElem_eq_of_accMemUnchanged (hv : L.Valid base) (hj : j < L.cap)
    (hUnch : AccMemUnchanged s1 s2 (L.elemPtr base j) L.strideU64) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.read_congr (L.elemSpan_valid hv hj) fun a ha => (hUnch a ha).symm

include lens in
theorem readElem_eq_of_memStackOr (hv : L.Valid base) (hj : j < L.cap) {W : Ptr → Prop}
    (hMem : MemStackOr s1 s2 W) (hDisj : ∀ x, inSpan (L.elemPtr base j) L.strideU64 x → ¬ W x) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_accMemUnchanged hv hj (hMem.accMemUnchanged (L.elemSpan_valid hv hj) hDisj)

include lens in
theorem readElem_eq_of_memStackOr_empty (hv : L.Valid base) (hj : j < L.cap)
    (hMem : MemStackOr s1 s2 (fun _ => False)) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_memStackOr hv hj hMem fun _ _ h => h

include lens in
theorem readElem_eq_of_stepFrame (hv : L.Valid base) (hj : j < L.cap) {W : Ptr → Prop}
    (hHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hStep : StepFrame W k s1 s2)
    (hDisj : ∀ x, inSpan (L.elemPtr base j) L.strideU64 x → ¬ W x) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_memStackOr hv hj (hStep.to_memStackOr hHi) hDisj

include lens in
theorem readElem_eq_of_stepFrame_empty (hv : L.Valid base) (hj : j < L.cap)
    (hHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hStep : StepFrame (WallOf []) k s1 s2) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_stepFrame hv hj hHi hStep fun _ _ h => h

include lens in
theorem readElem_eq_of_other_elem_write (hv : L.Valid base)
    (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j)
    (hMem : MemStackOr s1 s2 (inSpan (L.elemPtr base i) L.strideU64)) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_accMemUnchanged hv hj (elem_memStackOr_preserves_other_elem hv hi hj hne hMem)

include lens in
theorem readElem_eq_of_other_elem_stepFrame (hv : L.Valid base)
    (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j)
    (hHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hStep : StepFrame (WallOf [L.elemSpan base i]) k s1 s2) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_accMemUnchanged hv hj
    (elem_stepFrame_preserves_other_elem hv hi hj hne hHi hStep)

include lens in
theorem readElem_eq_of_other_elem_writesWithin {β : Type} (hv : L.Valid base)
    (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j) {m : SolanaM β} {r : β}
    (hw : WritesWithin (inSpan (L.elemPtr base i) L.strideU64) m) (hok : m s1 = .ok r s2) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_other_elem_write hv hi hj hne (MemStackOr.of_acc_writesWithin hw hok)

include lens in
theorem readElem_eq_of_other_elem_structWrites (hv : L.Valid base)
    (hi : i < L.cap) (hj : j < L.cap) (hne : i ≠ j) {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ L.stride)
    (hW : StructMemWrites (L.elemPtr base i) allowed s1 s2) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_other_elem_write hv hi hj hne (MemStackOr.weaken
    (fun _ ⟨g, hg, hx⟩ => (L.elemSpan_valid hv hi).inSpan_sub
      (by
        change g.off.toNat + g.size.toNat ≤ L.strideU64.toNat
        rw [L.strideU64_toNat hi]
        exact hFit g hg)
      hx)
    hW)

include lens in
theorem readElem_eq_of_hdr_write (hv : L.Valid base) (hj : j < L.cap)
    (hMem : MemStackOr s1 s2 (inSpan base L.hdrSizeU64)) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_accMemUnchanged hv hj (hdr_memStackOr_preserves_elem hv hj hMem)

include lens in
theorem readElem_eq_of_hdr_stepFrame (hv : L.Valid base) (hj : j < L.cap)
    (hHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hStep : StepFrame (WallOf [L.hdrSpan base]) k s1 s2) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_accMemUnchanged hv hj (hdr_stepFrame_preserves_elem hv hj hHi hStep)

include lens in
theorem readElem_eq_of_hdr_writesWithin {β : Type} (hv : L.Valid base) (hj : j < L.cap)
    {m : SolanaM β} {r : β}
    (hw : WritesWithin (inSpan base L.hdrSizeU64) m) (hok : m s1 = .ok r s2) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_hdr_write hv hj (MemStackOr.of_acc_writesWithin hw hok)

include lens in
theorem readElem_eq_of_hdr_structWrites (hv : L.Valid base) (hj : j < L.cap)
    {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ L.hdrSize)
    (hW : StructMemWrites base allowed s1 s2) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_hdr_write hv hj (MemStackOr.weaken
    (fun _ ⟨g, hg, hx⟩ => (L.hdrSpan_valid hv).inSpan_sub
      (by
        change g.off.toNat + g.size.toNat ≤ L.hdrSizeU64.toNat
        rw [L.hdrSizeU64_toNat]
        exact hFit g hg)
      hx)
    hW)

include lens in
theorem readElem_eq_of_disjoint_write (hv : L.Valid base) (hj : j < L.cap) {q sz : Ptr}
    (hDisj : spansDisjoint q sz base L.totalSizeU64) (hMem : MemStackOr s1 s2 (inSpan q sz)) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_memStackOr hv hj hMem
    (fun _ hx => not_inSpan_of_spansDisjoint hDisj (L.elemSpan_sub_totalSpan hv hj hx))

include lens in
theorem readElem_eq_of_disjoint_stepFrame (hv : L.Valid base) (hj : j < L.cap) {q sz : Ptr}
    (hDisj : spansDisjoint q sz base L.totalSizeU64)
    (hHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hStep : StepFrame (WallOf [(q, sz)]) k s1 s2) :
    readElem s2 (L.elemPtr base j) = readElem s1 (L.elemPtr base j) :=
  lens.readElem_eq_of_disjoint_write hv hj hDisj
    ((hStep.weaken (fun _ hx => by simpa [WallOf] using hx)).to_memStackOr hHi)

/-- Pure `Fin L.cap → α` element view at `base`. -/
def elemView (readElem : SvmState → Ptr → α) (L : ArrayLayout) (s : SvmState) (base : Ptr) :
    Fin L.cap → α :=
  fun j => readElem s (L.elemPtr base j.val)

/-- Pure `List α` element snapshot at `base`. -/
def elemSnapshot (readElem : SvmState → Ptr → α) (L : ArrayLayout) (s : SvmState) (base : Ptr) :
    List α :=
  List.ofFn (elemView readElem L s base)

theorem elemSnapshot_length (s : SvmState) (base : Ptr) :
    (elemSnapshot readElem L s base).length = L.cap :=
  List.length_ofFn

theorem elemSnapshot_getElem (s : SvmState) (base : Ptr) {idx : Nat} (hi : idx < L.cap) :
    (elemSnapshot readElem L s base)[idx]'(by rw [elemSnapshot_length]; exact hi) =
      readElem s (L.elemPtr base idx) := by
  unfold elemSnapshot elemView; simp

include lens in
theorem elemView_after_elem_write (hv : L.Valid base) (hi : i < L.cap)
    (hMem : MemStackOr s1 s2 (inSpan (L.elemPtr base i) L.strideU64)) (idx : Fin L.cap) :
    elemView readElem L s2 base idx =
      if idx.val = i then readElem s2 (L.elemPtr base i) else elemView readElem L s1 base idx := by
  unfold elemView
  by_cases heq : idx.val = i
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    exact lens.readElem_eq_of_other_elem_write hv hi idx.isLt (fun h => heq h.symm) hMem

include lens in
theorem elemSnapshot_after_elem_write (hv : L.Valid base) (hi : i < L.cap)
    (hMem : MemStackOr s1 s2 (inSpan (L.elemPtr base i) L.strideU64)) :
    elemSnapshot readElem L s2 base =
      (elemSnapshot readElem L s1 base).set i (readElem s2 (L.elemPtr base i)) := by
  apply List.ext_getElem
  · simp [elemSnapshot_length]
  · intro idx h1 _
    have hj : idx < L.cap := by simpa [elemSnapshot_length] using h1
    rw [elemSnapshot_getElem _ _ hj, List.getElem_set]
    have hV := lens.elemView_after_elem_write hv hi hMem ⟨idx, hj⟩
    unfold elemView at hV
    by_cases heq : i = idx
    · subst heq; simp
    · have hne : idx ≠ i := fun h => heq h.symm
      simp only [heq, ↓reduceIte, hne] at hV ⊢
      rw [elemSnapshot_getElem _ _ hj]
      exact hV

include lens in
theorem elemView_after_hdr_write (hv : L.Valid base)
    (hMem : MemStackOr s1 s2 (inSpan base L.hdrSizeU64)) :
    elemView readElem L s2 base = elemView readElem L s1 base :=
  funext fun idx => lens.readElem_eq_of_hdr_write hv idx.isLt hMem

include lens in
theorem elemView_after_memStackOr (hv : L.Valid base)
    (hMem : MemStackOr s1 s2 (fun _ => False)) :
    elemView readElem L s2 base = elemView readElem L s1 base :=
  funext fun idx => lens.readElem_eq_of_memStackOr_empty hv idx.isLt hMem

/-! #### 3.1 `ByteArray`, `serializeTx`, and `commitTx` Readback Lifters -/

/-- Lift an element read `readElem s (L.elemPtr base j)` to `readBytes (sliceBytes ba ...)`
    when `ba` matches `s.mem` on element `j`. -/
theorem readElem_eq_readBytes_elem {ba : ByteArray} {s : SvmState}
    (hv : L.Valid base) (hj : j < L.cap)
    (readBytes : ByteArray → α) (elemSz : Nat) (hElemFit : elemSz ≤ L.stride)
    (hRB : ∀ (bytes : ByteArray) (st : SvmState) (p : Ptr),
      SpanValid p (UInt64.ofNat elemSz) →
      (∀ off : Nat, off < elemSz → byteArrayRead bytes off = st.mem (p + UInt64.ofNat off)) →
      readBytes bytes = readElem st p)
    (hBytes : ∀ off : Nat, off < elemSz →
      byteArrayRead ba (L.elemOff j + off) = s.mem (L.elemPtr base j + UInt64.ofNat off)) :
    readElem s (L.elemPtr base j) = readBytes (sliceBytes ba (L.elemOff j) elemSz) := by
  have hvJ := L.elemSpan_valid hv hj
  have hElemLt : elemSz < 2 ^ 64 := Nat.lt_of_le_of_lt hElemFit (L.stride_lt_of_lt hj)
  have hElemU : (UInt64.ofNat elemSz).toNat = elemSz := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hElemLt]
  have hvE : SpanValid (L.elemPtr base j) (UInt64.ofNat elemSz) :=
    hvJ.mono (by
      change (UInt64.ofNat elemSz).toNat ≤ L.strideU64.toNat
      rw [hElemU, L.strideU64_toNat hj]
      exact hElemFit)
  symm
  refine hRB _ s (L.elemPtr base j) hvE fun off hoff => ?_
  rw [byteArrayRead_sliceBytes ba (L.elemOff j) elemSz off hoff, hBytes off hoff]

/-- Lift `readElem s (L.elemPtr base j)` to `readBytes (sliceBytes ba (L.elemOff j) elemSz)`
    when `ba` matches `s.mem` across `[base, base + L.totalSize)`. -/
theorem readElem_eq_readBytes {ba : ByteArray} {s : SvmState}
    (hv : L.Valid base) (hj : j < L.cap)
    (readBytes : ByteArray → α) (elemSz : Nat) (hElemFit : elemSz ≤ L.stride)
    (hRB : ∀ (bytes : ByteArray) (st : SvmState) (p : Ptr),
      SpanValid p (UInt64.ofNat elemSz) →
      (∀ off : Nat, off < elemSz → byteArrayRead bytes off = st.mem (p + UInt64.ofNat off)) →
      readBytes bytes = readElem st p)
    (hBytes : ∀ off : Nat, off < L.totalSize →
      byteArrayRead ba off = s.mem (base + UInt64.ofNat off)) :
    readElem s (L.elemPtr base j) = readBytes (sliceBytes ba (L.elemOff j) elemSz) := by
  refine readElem_eq_readBytes_elem hv hj readBytes elemSz hElemFit hRB fun off hoff => ?_
  have hnw := hv.noWrap
  have hp := L.elemPtr_toNat hv hj
  have hStep : (j + 1) * L.stride ≤ L.cap * L.stride := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hStep
  have hTot : L.elemOff j + off < L.totalSize := by
    unfold ArrayLayout.elemOff ArrayLayout.totalSize; omega
  rw [hBytes _ hTot]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by unfold ArrayLayout.totalSize at hTot; omega),
      u64_add_ofNat_toNat_noWrap (by rw [hp]; omega), hp]
  unfold ArrayLayout.elemOff; omega

/-- `TypedStructCodec` specialization of `readElem_eq_readBytes`. -/
theorem readElem_eq_readBytes_codec (c : TypedStructCodec α) {ba : ByteArray} {s : SvmState}
    (hv : L.Valid base) (hj : j < L.cap) (hElemFit : c.size.toNat ≤ L.stride)
    (hBytes : ∀ off : Nat, off < L.totalSize →
      byteArrayRead ba off = s.mem (base + UInt64.ofNat off)) :
    c.read s (L.elemPtr base j) = c.readBytes (sliceBytes ba (L.elemOff j) c.size.toNat) :=
  readElem_eq_readBytes hv hj c.readBytes c.size.toNat hElemFit
    (fun _ _ _ hvE hm => c.readBytes_eq (by simpa [UInt64.ofNat_toNat] using hvE)
      (by simpa [UInt64.ofNat_toNat] using hm))
    hBytes

/-- Lift element read out of `serializeTx` (`b.sPre`) to `sliceBytes (b.acct slot).data`. -/
theorem readElem_eq_readBytes_serializeTx {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (b : TxSlotBundle c metas signers ix progId m) {slot : Fin m} (hnd : b.nonDup slot = true)
    (hFit : L.totalSize ≤ (b.acct slot).data.size) (hj : j < L.cap)
    (readBytes : ByteArray → α) (elemSz : Nat) (hElemFit : elemSz ≤ L.stride)
    (hRB : ∀ (bytes : ByteArray) (st : SvmState) (p : Ptr),
      SpanValid p (UInt64.ofNat elemSz) →
      (∀ off : Nat, off < elemSz → byteArrayRead bytes off = st.mem (p + UInt64.ofNat off)) →
      readBytes bytes = readElem st p) :
    readElem b.sPre (L.elemPtr (b.dataPtr slot.val) j) =
      readBytes (sliceBytes (b.acct slot).data (L.elemOff j) elemSz) :=
  readElem_eq_readBytes (bundle_dataSpanValid b hnd hFit) hj readBytes elemSz hElemFit hRB
    (fun off hoff => ((b.slot_info hnd).2.2.2.2.2.2.2.2.2 off (Nat.lt_of_lt_of_le hoff hFit)).symm)

theorem readElem_serializeTx_codec {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (codec : TypedStructCodec α) (b : TxSlotBundle c metas signers ix progId m)
    {slot : Fin m} (hnd : b.nonDup slot = true)
    (hFit : L.totalSize ≤ (b.acct slot).data.size)
    (hElemFit : codec.size.toNat ≤ L.stride) (hj : j < L.cap) :
    codec.read b.sPre (L.elemPtr (b.dataPtr slot.val) j) =
      codec.readBytes (sliceBytes (b.acct slot).data (L.elemOff j) codec.size.toNat) :=
  readElem_eq_readBytes_serializeTx b hnd hFit hj codec.readBytes codec.size.toNat hElemFit
    (fun _ _ _ hvE hm => codec.readBytes_eq (by simpa [UInt64.ofNat_toNat] using hvE)
      (by simpa [UInt64.ofNat_toNat] using hm))

/-- Lift element read across `commitTx` to `sliceBytes a'.data` for any `TxSlotBundle`. -/
theorem readElem_eq_readBytes_commitTx {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (b : TxSlotBundle c metas signers ix progId m)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
    (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
    {slot : Fin m} (hnd : b.nonDup slot = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key slot) = some oldAcct)
    (hFit : L.totalSize ≤ oldAcct.data.size) (hWrt : metaIsWritable metas (b.key slot) = true)
    (readBytes : ByteArray → α) (elemSz : Nat) (hElemFit : elemSz ≤ L.stride)
    (hRB : ∀ (bytes : ByteArray) (st : SvmState) (p : Ptr),
      SpanValid p (UInt64.ofNat elemSz) →
      (∀ off : Nat, off < elemSz → byteArrayRead bytes off = st.mem (p + UInt64.ofNat off)) →
      readBytes bytes = readElem st p) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key slot) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧
      a'.executable = oldAcct.executable ∧
      ∀ idx : Nat, idx < L.cap →
        readBytes (sliceBytes a'.data (L.elemOff idx) elemSz) =
          readElem sPost (L.elemPtr (b.dataPtr slot.val) idx) := by
  obtain ⟨a', hC, hO, hS, hE, hB8, _, _, _, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites hs0 hFrame hnd hOld hWrt
  have hOr : b.acct slot = oldAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOld]
  have hv := bundle_dataSpanValid (L := L) b hnd (by rw [hOr]; exact hFit)
  refine ⟨a', hC, hO, hS, hE, fun idx hidx => ?_⟩
  exact (readElem_eq_readBytes hv hidx readBytes elemSz hElemFit hRB
    (fun off hoff => hB8 off (Nat.lt_of_lt_of_le hoff hFit))).symm

theorem readElem_commitTx_codec {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {m : Nat}
    (codec : TypedStructCodec α) (b : TxSlotBundle c metas signers ix progId m)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
    (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
    {slot : Fin m} (hnd : b.nonDup slot = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key slot) = some oldAcct)
    (hFit : L.totalSize ≤ oldAcct.data.size) (hElemFit : codec.size.toNat ≤ L.stride)
    (hWrt : metaIsWritable metas (b.key slot) = true) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key slot) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧
      a'.executable = oldAcct.executable ∧
      ∀ idx : Nat, idx < L.cap →
        codec.readBytes (sliceBytes a'.data (L.elemOff idx) codec.size.toNat) =
          codec.read sPost (L.elemPtr (b.dataPtr slot.val) idx) :=
  readElem_eq_readBytes_commitTx b hs0 hFrame hnd hOld hFit hWrt
    codec.readBytes codec.size.toNat hElemFit
    (fun _ _ _ hvE hm => codec.readBytes_eq (by simpa [UInt64.ofNat_toNat] using hvE)
      (by simpa [UInt64.ofNat_toNat] using hm))

theorem readElem_eq_of_slotReadback {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {m : Nat}
    {b : TxSlotBundle c metas signers ix progId m} {sPost : SvmState} {slot : Fin m}
    (hRead : SlotReadback b sPost slot) (hFit : L.totalSize ≤ (b.acct slot).data.size)
    (hj : j < L.cap) (readBytes : ByteArray → α) (elemSz : Nat) (hElemFit : elemSz ≤ L.stride)
    (hRB : ∀ (bytes : ByteArray) (st : SvmState) (p : Ptr),
      SpanValid p (UInt64.ofNat elemSz) →
      (∀ off : Nat, off < elemSz → byteArrayRead bytes off = st.mem (p + UInt64.ofNat off)) →
      readBytes bytes = readElem st p) :
    readElem sPost (L.elemPtr (b.dataPtr slot.val) j) =
      readBytes (sliceBytes ((commitTx c metas signers sPost).acctOrEmpty (b.key slot)).data
        (L.elemOff j) elemSz) := by
  have hTot : L.totalSize = L.hdrSize + L.cap * L.stride := rfl
  have hv := ArrayLayout.Valid.of_bounds L hRead.span_valid.1 (by have := hRead.span_valid.2; omega)
  refine readElem_eq_readBytes hv hj readBytes elemSz hElemFit hRB fun off hoff => ?_
  rw [hRead.data_eq, byteArrayRead_readByteArray _ _ _ _ (Nat.lt_of_lt_of_le hoff hFit)]

theorem readElem_eq_of_commitReadback {c c' : Chain} {pid : Pubkey}
    {entry : Ptr → SolanaM Unit} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {m : Nat}
    {wire : ChainWireEnv c pid entry metas signers ix m c'} {slot : Fin m} {acct : ChainAcct}
    (hRead : CommitReadback wire slot acct) (hFit : L.totalSize ≤ (wire.slots.acct slot).data.size)
    (hj : j < L.cap) (readBytes : ByteArray → α) (elemSz : Nat) (hElemFit : elemSz ≤ L.stride)
    (hRB : ∀ (bytes : ByteArray) (st : SvmState) (p : Ptr),
      SpanValid p (UInt64.ofNat elemSz) →
      (∀ off : Nat, off < elemSz → byteArrayRead bytes off = st.mem (p + UInt64.ofNat off)) →
      readBytes bytes = readElem st p) :
    readElem wire.post (L.elemPtr (wire.slots.dataPtr slot.val) j) =
      readBytes (sliceBytes acct.data (L.elemOff j) elemSz) := by
  have hTot : L.totalSize = L.hdrSize + L.cap * L.stride := rfl
  have hv := ArrayLayout.Valid.of_bounds L hRead.span_valid.1 (by have := hRead.span_valid.2; omega)
  refine readElem_eq_readBytes hv hj readBytes elemSz hElemFit hRB fun off hoff => ?_
  rw [hRead.data_eq, byteArrayRead_readByteArray _ _ _ _ (Nat.lt_of_lt_of_le hoff hFit)]

theorem slotReadback_codec {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {m : Nat}
    {b : TxSlotBundle c metas signers ix progId m} {sPost : SvmState} {slot : Fin m}
    (codec : TypedStructCodec α) (hRead : SlotReadback b sPost slot)
    (hFit : L.totalSize ≤ (b.acct slot).data.size) (hElemFit : codec.size.toNat ≤ L.stride)
    (hj : j < L.cap) :
    codec.read sPost (L.elemPtr (b.dataPtr slot.val) j) =
      codec.readBytes (sliceBytes ((commitTx c metas signers sPost).acctOrEmpty (b.key slot)).data
        (L.elemOff j) codec.size.toNat) :=
  readElem_eq_of_slotReadback hRead hFit hj codec.readBytes codec.size.toNat hElemFit
    (fun _ _ _ hvE hm => codec.readBytes_eq (by simpa [UInt64.ofNat_toNat] using hvE)
      (by simpa [UInt64.ofNat_toNat] using hm))

theorem commitReadback_codec {c c' : Chain} {pid : Pubkey}
    {entry : Ptr → SolanaM Unit} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {m : Nat}
    {wire : ChainWireEnv c pid entry metas signers ix m c'} {slot : Fin m} {acct : ChainAcct}
    (codec : TypedStructCodec α) (hRead : CommitReadback wire slot acct)
    (hFit : L.totalSize ≤ (wire.slots.acct slot).data.size)
    (hElemFit : codec.size.toNat ≤ L.stride) (hj : j < L.cap) :
    codec.read wire.post (L.elemPtr (wire.slots.dataPtr slot.val) j) =
      codec.readBytes (sliceBytes acct.data (L.elemOff j) codec.size.toNat) :=
  readElem_eq_of_commitReadback hRead hFit hj codec.readBytes codec.size.toNat hElemFit
    (fun _ _ _ hvE hm => codec.readBytes_eq (by simpa [UInt64.ofNat_toNat] using hvE)
      (by simpa [UInt64.ofNat_toNat] using hm))

end Lemmas

end StructArrayLens

/-! ### 4. Pure Bounded-Array Functional Models (`natFold`, `natSum`, `natCount`) -/

/-- Pure left fold over `0 .. n - 1` where `natFold f (k + 1) init = f k (natFold f k init)`. -/
def natFold {β : Type} (f : Nat → β → β) : Nat → β → β
  | 0, acc => acc
  | n + 1, acc => f n (natFold f n acc)

theorem natFold_zero {β : Type} (f : Nat → β → β) (init : β) : natFold f 0 init = init := rfl

theorem natFold_succ {β : Type} (f : Nat → β → β) (n : Nat) (init : β) :
    natFold f (n + 1) init = f n (natFold f n init) := rfl

theorem natFold_eq_of_eq {β : Type} {f g : Nat → β → β} {n : Nat}
    (h : ∀ i, i < n → f i = g i) (init : β) :
    natFold f n init = natFold g n init := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natFold_succ, ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _))),
      h k (Nat.lt_succ_self _)]

theorem natFold_eq_list_foldl {β : Type} (f : Nat → β → β) (n : Nat) (init : β) :
    natFold f n init = (List.range n).foldl (fun acc i => f i acc) init := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [natFold_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

/-- Pure `Nat` sum of `g 0 + ... + g (n - 1)`. -/
def natSum (g : Nat → Nat) (n : Nat) : Nat :=
  natFold (fun i acc => acc + g i) n 0

theorem natSum_zero (g : Nat → Nat) : natSum g 0 = 0 := rfl

theorem natSum_succ (g : Nat → Nat) (n : Nat) : natSum g (n + 1) = natSum g n + g n := rfl

theorem natSum_eq_list_sum (g : Nat → Nat) (n : Nat) :
    natSum g n = ((List.range n).map g).sum := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [natSum_succ, ih, List.range_succ, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem elem_le_natSum (g : Nat → Nat) {i n : Nat} (hi : i < n) : g i ≤ natSum g n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [natSum_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

theorem natSum_update (g g' : Nat → Nat) {i n : Nat} (hi : i < n)
    (hOther : ∀ j, j < n → j ≠ i → g' j = g j) :
    natSum g' n + g i = natSum g n + g' i := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [natSum_succ, natSum_succ]
    by_cases hik : i = k
    · subst hik
      have hPre : natSum g' i = natSum g i :=
        natFold_eq_of_eq (fun j hj => by
          rw [hOther j (Nat.lt_trans hj (Nat.lt_succ_self _)) (Nat.ne_of_lt hj)]) 0
      rw [hPre]
      omega
    · have hRec := ih (by omega)
        (fun j hj hne => hOther j (Nat.lt_trans hj (Nat.lt_succ_self _)) hne)
      have hk := hOther k (Nat.lt_succ_self _) (fun h => hik h.symm)
      omega

theorem natSum_mono_prefix (g : Nat → Nat) {k n : Nat} (hk : k ≤ n) :
    natSum g k ≤ natSum g n := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact Nat.le_refl _
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact Nat.le_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.le_add_right _ _)
    · exact Nat.le_refl _

/-- Pure `Nat` count of indices `i < n` with `p i = true`. -/
def natCount (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => natCount p n + if p n then 1 else 0

theorem natCount_zero (p : Nat → Bool) : natCount p 0 = 0 := rfl

theorem natCount_succ (p : Nat → Bool) (n : Nat) :
    natCount p (n + 1) = natCount p n + if p n then 1 else 0 := rfl

theorem natCount_le (p : Nat → Bool) (n : Nat) : natCount p n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [natCount_succ]; split <;> omega

theorem natCount_eq_countP (p : Nat → Bool) (n : Nat) :
    natCount p n = (List.range n).countP p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [natCount_succ, ih, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    cases p k <;> simp

theorem natCount_eq_natSum (p : Nat → Bool) (n : Nat) :
    natCount p n = natSum (fun j => if p j then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natCount_succ, natSum_succ, ih]

theorem natCount_eq_zero_iff (p : Nat → Bool) (n : Nat) :
    natCount p n = 0 ↔ ∀ j, j < n → p j = false := by
  induction n with
  | zero => simp [natCount]
  | succ k ih =>
    rw [natCount_succ]
    constructor
    · intro h j hj
      have hK : natCount p k = 0 := by split at h <;> omega
      have hP : (if p k = true then 1 else 0) = 0 := by omega
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact (ih.mp hK) j hlt
      · cases hp : p j <;> simp [hp] at hP ⊢
    · intro h
      have hK : natCount p k = 0 := ih.mpr fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self _))
      rw [hK, h k (Nat.lt_succ_self _)]
      rfl

theorem natCount_pos_iff (p : Nat → Bool) (n : Nat) :
    0 < natCount p n ↔ ∃ j, j < n ∧ p j = true := by
  constructor
  · intro hPos
    induction n with
    | zero => simp [natCount] at hPos
    | succ k ih =>
      rw [natCount_succ] at hPos
      cases hk : p k
      · simp [hk] at hPos
        rcases ih hPos with ⟨j, hj, hp⟩
        exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self _), hp⟩
      · exact ⟨k, Nat.lt_succ_self _, hk⟩
  · rintro ⟨j, hj, hp⟩
    rcases Nat.eq_zero_or_pos (natCount p n) with hz | hPos
    · have hf := (natCount_eq_zero_iff p n).mp hz j hj
      rw [hp] at hf
      exact absurd hf.symm Bool.false_ne_true
    · exact hPos

theorem natCount_eq_self_iff (p : Nat → Bool) (n : Nat) :
    natCount p n = n ↔ ∀ j, j < n → p j = true := by
  induction n with
  | zero => simp [natCount]
  | succ k ih =>
    rw [natCount_succ]
    have hLe := natCount_le p k
    constructor
    · intro h j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · apply ih.mp _ j hlt
        split at h <;> omega
      · cases hp : p j
        · rw [hp] at h; simp at h; omega
        · rfl
    · intro h
      rw [ih.mpr (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self _))), h k (Nat.lt_succ_self _)]
      rfl

theorem natCount_update (p p' : Nat → Bool) {i n : Nat} (hi : i < n)
    (hOther : ∀ j, j < n → j ≠ i → p' j = p j) :
    natCount p' n + (if p i then 1 else 0) = natCount p n + (if p' i then 1 else 0) := by
  rw [natCount_eq_natSum, natCount_eq_natSum]
  exact natSum_update (fun j => if p j then 1 else 0) (fun j => if p' j then 1 else 0) hi
    (fun j hj hne => by rw [hOther j hj hne])

/-! ### 5. `forLoop` & Generic `LoopAuto` Array Scan Engine (Backward + Constructive) -/

/-- Canonical bounded `UInt64` loop over `[lo, hi)` matching `LoopAuto`. -/
def forLoop {α : Type} (lo hi : UInt64) (body : UInt64 → α → SolanaM α) (init : α) :
    SolanaM α :=
  if h : lo < hi then do
    let acc' ← body lo init
    forLoop (lo + 1) hi body acc'
  else pure init
termination_by hi.toNat - lo.toNat
decreasing_by
  rw [idx_succ_toNat h]
  have := UInt64.lt_iff_toNat_lt.mp h
  omega

theorem forLoop_lt {α : Type} (hi : UInt64) (body : UInt64 → α → SolanaM α) :
    ∀ lo a, lo < hi → forLoop lo hi body a = body lo a >>= fun a' => forLoop (lo + 1) hi body a' := by
  intro lo a hlt
  rw [forLoop]
  simp only [hlt, ↓reduceDIte]

theorem forLoop_ge {α : Type} (hi : UInt64) (body : UInt64 → α → SolanaM α) :
    ∀ lo a, ¬ lo < hi → forLoop lo hi body a = pure a := by
  intro lo a hge
  rw [forLoop]
  simp only [hge, ↓reduceDIte]

theorem forLoop_inv {α : Type} {lo hi : UInt64} {body : UInt64 → α → SolanaM α}
    {Inv : UInt64 → α → SvmState → Prop}
    (hBody : ∀ i a s a' s', i < hi → Inv i a s → body i a s = .ok a' s' → Inv (i + 1) a' s')
    (hLe : lo ≤ hi) {a : α} {s : SvmState} (hInit : Inv lo a s) {res : α} {s' : SvmState}
    (hok : forLoop lo hi body a s = .ok res s') :
    Inv hi res s' :=
  u64_loop_inv (go := fun i x => forLoop i hi body x) (forLoop_lt hi body) (forLoop_ge hi body)
    hBody (fun _ _ _ _ hI hf => by
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hf
      exact hI)
    hLe hInit hok

theorem forLoop_frame {α : Type} {lo hi : UInt64} {body : UInt64 → α → SolanaM α}
    {W : Ptr → Prop}
    (hBody : ∀ i a s a' s', i < hi → body i a s = .ok a' s' → MemStackOr s s' W)
    (hLe : lo ≤ hi) {a : α} {s : SvmState} {res : α} {s' : SvmState}
    (hok : forLoop lo hi body a s = .ok res s') :
    MemStackOr s s' W :=
  u64_loop_frame (go := fun i x => forLoop i hi body x) (forLoop_lt hi body) (forLoop_ge hi body)
    hBody (fun _ st _ st' hf => by
      obtain ⟨_, hSt⟩ := (pure_ok_iff ..).mp hf
      subst hSt
      exact MemStackOr.refl _ W)
    hLe hok

theorem forLoop_fwd {α : Type} {lo hi : UInt64} {body : UInt64 → α → SolanaM α}
    {Inv : UInt64 → α → SvmState → Prop}
    (hStep : ∀ i a s, i < hi → Inv i a s → ∃ a' s', body i a s = .ok a' s' ∧ Inv (i + 1) a' s')
    (hLe : lo ≤ hi) {a : α} {s : SvmState} (hInit : Inv lo a s) :
    ∃ res s', forLoop lo hi body a s = .ok res s' ∧ Inv hi res s' :=
  u64_loop_fwd (go := fun i x => forLoop i hi body x) (forLoop_lt hi body) (forLoop_ge hi body)
    hStep (fun a st hI => ⟨a, st, (pure_ok_iff ..).mpr ⟨rfl, rfl⟩, hI⟩) hLe hInit

private theorem stackStep_mono {s s' : SvmState} {k1 k2 : Nat}
    (h : StackStep s s' k1) (hle : k1 ≤ k2) : StackStep s s' k2 :=
  ⟨Nat.le_trans (Nat.sub_le_sub_left hle _) h.1, h.2⟩

private theorem u64_ofNat_lt_of_lt {n : UInt64} {i : Nat} (hi : i < n.toNat) :
    UInt64.ofNat i < n := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi n.toNat_lt)]
  exact hi

private theorem u64_ofNat_toNat_n {n : UInt64} {i : Nat} (hi : i < n.toNat) :
    (UInt64.ofNat i).toNat = i := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi n.toNat_lt)]

private theorem u64_ofNat_succ (i : Nat) : UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) := by
  change UInt64.ofNat i + UInt64.ofNat 1 = UInt64.ofNat (i + 1)
  rw [← UInt64.ofNat_add]

/-! #### 5.1 Generic `LoopAuto`-Level `forAll` / `findFirst` / `count` / `fold` -/

/-- Backward safety for any `LoopAuto`-shape validation loop `go : UInt64 → SolanaM Unit`. -/
theorem u64_forAll_spec {n : UInt64} {go body : UInt64 → SolanaM Unit}
    (hLt : ∀ i, i < n → go i = body i >>= fun _ => go (i + 1))
    (hGe : ∀ i, ¬ i < n → go i = pure ())
    (P : Nat → Prop) {s0 s' : SvmState}
    (hStep : ∀ i st st', i < n.toNat → MemStackOr s0 st (fun _ => False) →
      body (UInt64.ofNat i) st = .ok () st' →
      MemStackOr st st' (fun _ => False) ∧ P i)
    (hok : go 0 s0 = .ok () s') :
    MemStackOr s0 s' (fun _ => False) ∧ ∀ i, i < n.toNat → P i :=
  u64_loop_inv (n := n) (go := fun i _ => go i) (body := fun i _ => body i)
    (fin := fun _ _ => pure ()) (a := ())
    (fun i _ hi => hLt i hi) (fun i _ hni => hGe i hni)
    (Inv := fun k _ st => MemStackOr s0 st (fun _ => False) ∧ ∀ j, j < k.toNat → P j)
    (Post := fun _ st => MemStackOr s0 st (fun _ => False) ∧ ∀ j, j < n.toNat → P j)
    (fun i _ st _ st' hlt ⟨hMem, hPrev⟩ hB => by
      have hiN := UInt64.lt_iff_toNat_lt.mp hlt
      have hB' : body (UInt64.ofNat i.toNat) st = .ok () st' := by simpa [UInt64.ofNat_toNat] using hB
      obtain ⟨hM1, hPi⟩ := hStep i.toNat st st' hiN hMem hB'
      refine ⟨hMem.trans_same hM1, fun j hj => ?_⟩
      rw [idx_succ_toNat hlt] at hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt' | rfl
      · exact hPrev j hLt'
      · exact hPi)
    (fun _ _ _ _ hI hf => by
      obtain ⟨_, hSt⟩ := (pure_ok_iff ..).mp hf
      subst hSt
      exact hI)
    UInt64.zero_le
    ⟨MemStackOr.refl s0 _, fun j hj => by simp at hj⟩
    hok

/-- Pure read-only backward safety for `go : UInt64 → SolanaM Unit`. -/
theorem u64_forAll_pure_spec {n : UInt64} {go body : UInt64 → SolanaM Unit}
    (hLt : ∀ i, i < n → go i = body i >>= fun _ => go (i + 1))
    (hGe : ∀ i, ¬ i < n → go i = pure ())
    (P : Nat → Prop) {s0 s' : SvmState}
    (hStep : ∀ i st', i < n.toNat → body (UInt64.ofNat i) s0 = .ok () st' → st' = s0 ∧ P i)
    (hok : go 0 s0 = .ok () s') :
    s' = s0 ∧ ∀ i, i < n.toNat → P i := by
  have hInv := u64_loop_check_zero (n := n) (go := fun i _ => go i)
    (body := fun i _ => body i) (fin := fun _ _ => pure ())
    (fun i _ hi => hLt i hi) (fun i _ hni => hGe i hni)
    s0 (fun j _ => P j.toNat)
    (fun i st' hlt hB => by
      have hiN := UInt64.lt_iff_toNat_lt.mp hlt
      exact hStep i.toNat st' hiN (by simpa [UInt64.ofNat_toNat] using hB))
    (fun st' hf => ((pure_ok_iff ..).mp hf).2)
    hok
  exact ⟨hInv.1, fun i hi => by
    have h := hInv.2 (UInt64.ofNat i) (u64_ofNat_lt_of_lt hi)
    rwa [u64_ofNat_toNat_n hi] at h⟩

/-- Forward constructive execution for any `LoopAuto`-shape validation loop `go`. -/
theorem u64_forAll_constructive {n : UInt64} {go body : UInt64 → SolanaM Unit}
    (hLt : ∀ i, i < n → go i = body i >>= fun _ => go (i + 1))
    (hGe : ∀ i, ¬ i < n → go i = pure ())
    (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    (hAll : ∀ i, i < n.toNat → P i)
    (hRoom : StackRoom s0 (n.toNat * stepStack))
    (hStep : ∀ i st, i < n.toNat → P i →
      MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ st', body (UInt64.ofNat i) st = .ok () st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) :
    ∃ s', go 0 s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (n.toNat * stepStack) := by
  have hFwd := u64_loop_fwd (n := n) (go := fun i _ => go i)
    (body := fun i _ => body i) (fin := fun _ _ => pure ()) (a := ())
    (fun i _ hi => hLt i hi) (fun i _ hni => hGe i hni)
    (Inv := fun i _ st => MemStackOr s0 st (fun _ => False) ∧
      StackStep s0 st (i.toNat * stepStack) ∧
      StackRoom st ((n.toNat - i.toNat) * stepStack))
    (Post := fun _ st => MemStackOr s0 st (fun _ => False) ∧ StackStep s0 st (n.toNat * stepStack))
    (fun i _ st hlt ⟨hMem, hStk, hRm⟩ => by
      have hiN := UInt64.lt_iff_toNat_lt.mp hlt
      have hMul : (n.toNat - i.toNat) * stepStack =
          (n.toNat - (i.toNat + 1)) * stepStack + stepStack := by
        rw [show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have hRm1 : StackRoom st stepStack := hRm.mono (by rw [hMul]; exact Nat.le_add_left _ _)
      obtain ⟨st', hB, hM1, hS1⟩ := hStep i.toNat st hiN (hAll i.toNat hiN) hMem hRm1
      have hB' : body i st = .ok () st' := by simpa [UInt64.ofNat_toNat] using hB
      have hRmNext : StackRoom st' ((n.toNat - (i + 1).toNat) * stepStack) := by
        rw [idx_succ_toNat hlt]
        exact hS1.room_after (by rw [← hMul]; exact hRm)
      have hStkNext : StackStep s0 st' ((i + 1).toNat * stepStack) := by
        rw [idx_succ_toNat hlt, Nat.add_mul, Nat.one_mul]
        exact hStk.trans hS1
      exact ⟨(), st', hB', hMem.trans_same hM1, hStkNext, hRmNext⟩)
    (fun _ st ⟨hMem, hStk, _⟩ => ⟨(), st, (pure_ok_iff ..).mpr ⟨rfl, rfl⟩, hMem, hStk⟩)
    UInt64.zero_le
    ⟨MemStackOr.refl s0 _, by simp [StackStep.refl], by simpa using hRoom⟩
  rcases hFwd with ⟨_, s', hOk, hMem, hStk⟩
  exact ⟨s', hOk, hMem, hStk⟩

/-- Pure read-only forward constructive execution for `go : UInt64 → SolanaM Unit`. -/
theorem u64_forAll_pure_constructive {n : UInt64} {go body : UInt64 → SolanaM Unit}
    (hLt : ∀ i, i < n → go i = body i >>= fun _ => go (i + 1))
    (hGe : ∀ i, ¬ i < n → go i = pure ())
    (P : Nat → Prop) (s0 : SvmState)
    (hAll : ∀ i, i < n.toNat → P i)
    (hStep : ∀ i, i < n.toNat → P i → body (UInt64.ofNat i) s0 = .ok () s0) :
    go 0 s0 = .ok () s0 := by
  have hFwd := u64_loop_fwd_res (n := n) (go := fun i _ => go i)
    (body := fun i _ => body i) (fin := fun _ _ => pure ()) (r0 := ()) (a := ())
    (fun i _ hi => hLt i hi) (fun i _ hni => hGe i hni)
    (Inv := fun _ _ st => st = s0) (Post := fun st => st = s0)
    (fun i _ st hlt hEq => by
      subst st
      have hiN := UInt64.lt_iff_toNat_lt.mp hlt
      exact ⟨(), s0, by simpa [UInt64.ofNat_toNat] using hStep i.toNat hiN (hAll i.toNat hiN), rfl⟩)
    (fun _ st hEq => ⟨st, (pure_ok_iff ..).mpr ⟨rfl, rfl⟩, hEq⟩)
    UInt64.zero_le rfl
  rcases hFwd with ⟨s', hOk, hEq⟩
  subst s'
  exact hOk

/-- Backward safety for any early-exit `findFirst` loop `go : UInt64 → SolanaM UInt64`. -/
theorem u64_findFirst_spec {n : UInt64} {go : UInt64 → SolanaM UInt64}
    (P : Nat → Prop) {s0 s' : SvmState} {idx : UInt64}
    (hGe : ∀ i, ¬ i < n → go i = pure n)
    (hStep : ∀ i st r st', i < n.toNat → MemStackOr s0 st (fun _ => False) →
      go (UInt64.ofNat i) st = .ok r st' →
      (r = UInt64.ofNat i ∧ MemStackOr st st' (fun _ => False) ∧ P i) ∨
      (∃ st1, MemStackOr st st1 (fun _ => False) ∧ ¬ P i ∧
        go (UInt64.ofNat (i + 1)) st1 = .ok r st'))
    (hok : go 0 s0 = .ok idx s') :
    MemStackOr s0 s' (fun _ => False) ∧ idx.toNat ≤ n.toNat ∧
    (idx.toNat < n.toNat → P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j) ∧
    (idx = n → ∀ j, j < n.toNat → ¬ P j) := by
  refine u64_loop_ind (n := n) (go := fun i (_ : Unit) => go i)
    (Inv := fun i _ st => MemStackOr s0 st (fun _ => False) ∧ ∀ j, j < i.toNat → ¬ P j)
    (Post := fun r st => MemStackOr s0 st (fun _ => False) ∧ r.toNat ≤ n.toNat ∧
      (r.toNat < n.toNat → P r.toNat ∧ ∀ j, j < r.toNat → ¬ P j) ∧
      (r = n → ∀ j, j < n.toNat → ¬ P j))
    ?_ ?_ (i := 0) (a := ()) ⟨MemStackOr.refl s0 _, fun j hj => by simp at hj⟩ hok
  · intro i _ st r st' hn ⟨hMem, hPrev⟩ hg
    have hni : ¬ i < n := fun hlt =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hlt) (UInt64.le_iff_toNat_le.mp hn))
    rw [hGe i hni] at hg
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hg
    exact ⟨hMem, Nat.le_refl _, fun hlt => absurd hlt (Nat.lt_irrefl _),
      fun _ j hj => hPrev j (Nat.lt_of_lt_of_le hj (UInt64.le_iff_toNat_le.mp hn))⟩
  · intro i _ st r st' hlt ⟨hMem, hPrev⟩ hg
    have hiN := UInt64.lt_iff_toNat_lt.mp hlt
    have hg' : go (UInt64.ofNat i.toNat) st = .ok r st' := by simpa [UInt64.ofNat_toNat] using hg
    rcases hStep i.toNat st r st' hiN hMem hg' with ⟨rfl, hM1, hPi⟩ | ⟨st1, hM1, hnPi, hNext⟩
    · left
      rw [u64_ofNat_toNat_n hiN]
      exact ⟨hMem.trans_same hM1, Nat.le_of_lt hiN, fun _ => ⟨hPi, hPrev⟩,
        fun hEq => by have hN := congrArg UInt64.toNat hEq; rw [u64_ofNat_toNat_n hiN] at hN; omega⟩
    · right
      refine ⟨(), st1, ⟨hMem.trans_same hM1, fun j hj => ?_⟩, ?_⟩
      · rw [idx_succ_toNat hlt] at hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt | rfl
        · exact hPrev j hLt
        · exact hnPi
      · have hEq : UInt64.ofNat (i.toNat + 1) = i + 1 := by
          apply UInt64.toNat_inj.mp
          rw [idx_succ_toNat hlt, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (by omega) n.toNat_lt)]
        rwa [← hEq]

/-- Backward safety for `findFirst` in `pred i >>= fun ok => if ok then pure i else go (i + 1)` form. -/
theorem u64_findFirst_pred_spec {n : UInt64} {go : UInt64 → SolanaM UInt64}
    {pred : UInt64 → SolanaM Bool}
    (hLt : ∀ i, i < n → go i = pred i >>= fun ok => if ok then pure i else go (i + 1))
    (hGe : ∀ i, ¬ i < n → go i = pure n)
    (P : Nat → Prop) {s0 s' : SvmState} {idx : UInt64}
    (hPred : ∀ i st b st', i < n.toNat → MemStackOr s0 st (fun _ => False) →
      pred (UInt64.ofNat i) st = .ok b st' →
      MemStackOr st st' (fun _ => False) ∧ (b = true ↔ P i))
    (hok : go 0 s0 = .ok idx s') :
    MemStackOr s0 s' (fun _ => False) ∧ idx.toNat ≤ n.toNat ∧
    (idx.toNat < n.toNat → P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j) ∧
    (idx = n → ∀ j, j < n.toNat → ¬ P j) := by
  refine u64_findFirst_spec P hGe (fun i st r st' hi hMem hg => ?_) hok
  have hiU : UInt64.ofNat i < n := u64_ofNat_lt_of_lt hi
  rw [hLt (UInt64.ofNat i) hiU, bind_ok_iff] at hg
  rcases hg with ⟨b, st1, hP, hTail⟩
  obtain ⟨hM1, hIff⟩ := hPred i st b st1 hi hMem hP
  cases b with
  | true =>
    simp only [↓reduceIte] at hTail
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hTail
    exact Or.inl ⟨rfl, hM1, hIff.mp rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hTail
    rw [u64_ofNat_succ] at hTail
    exact Or.inr ⟨st1, hM1, fun hp => Bool.false_ne_true (hIff.mpr hp), hTail⟩

/-- Forward constructive execution for any early-exit `findFirst` loop `go` (finds first match or
    returns sentinel `n` if none matches). -/
theorem u64_findFirst_constructive_all {n : UInt64} {go : UInt64 → SolanaM UInt64}
    (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    (hGe : ∀ i, ¬ i < n → go i = pure n)
    (hStep : ∀ i st, i < n.toNat → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      (P i → ∃ st', go (UInt64.ofNat i) st = .ok (UInt64.ofNat i) st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) ∧
      (¬ P i → ∃ st1, MemStackOr st st1 (fun _ => False) ∧ StackStep st st1 stepStack ∧
        ∀ r st', go (UInt64.ofNat (i + 1)) st1 = .ok r st' → go (UInt64.ofNat i) st = .ok r st'))
    (hRoom : StackRoom s0 (n.toNat * stepStack)) :
    ∃ idx s', go 0 s0 = .ok idx s' ∧ idx.toNat ≤ n.toNat ∧
      (idx.toNat < n.toNat → P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j) ∧
      (idx = n → ∀ j, j < n.toNat → ¬ P j) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (n.toNat * stepStack) := by
  suffices ∀ rem i st, n.toNat - i = rem → i ≤ n.toNat →
      MemStackOr s0 st (fun _ => False) → (∀ j, j < i → ¬ P j) →
      StackRoom st ((n.toNat - i) * stepStack) →
      ∃ idx s', go (UInt64.ofNat i) st = .ok idx s' ∧ idx.toNat ≤ n.toNat ∧
        (idx.toNat < n.toNat → P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j) ∧
        (idx = n → ∀ j, j < n.toNat → ¬ P j) ∧
        MemStackOr st s' (fun _ => False) ∧ StackStep st s' ((n.toNat - i) * stepStack) by
    have hZero : (0 : UInt64) = UInt64.ofNat 0 := rfl
    rw [hZero]
    simpa only [Nat.sub_zero] using
      this n.toNat 0 s0 (Nat.sub_zero _) (Nat.zero_le _) (MemStackOr.refl s0 _)
        (fun j hj => by simp at hj) (by simpa using hRoom)
  intro rem
  induction rem with
  | zero =>
    intro i st hRem hle _ hPrev _
    have hin : i = n.toNat := by omega
    subst hin
    have hiEq : UInt64.ofNat n.toNat = n := UInt64.ofNat_toNat
    have hGeN : go n st = .ok n st := by
      rw [hGe n (fun h => Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.mp h))]
      rfl
    refine ⟨n, st, ?_, Nat.le_refl _, fun hlt => absurd hlt (Nat.lt_irrefl _),
      fun _ => hPrev, MemStackOr.refl st _, ?_⟩
    · simpa [hiEq] using hGeN
    · rw [Nat.sub_self, Nat.zero_mul]; exact StackStep.refl st 0
  | succ m ih =>
    intro i st hRem hle hMem hPrev hRm
    have hi : i < n.toNat := by omega
    have hMul : (n.toNat - i) * stepStack = (n.toNat - (i + 1)) * stepStack + stepStack := by
      rw [show n.toNat - i = (n.toNat - (i + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hRm1 : StackRoom st stepStack := hRm.mono (by rw [hMul]; exact Nat.le_add_left _ _)
    have hSt := hStep i st hi hMem hRm1
    by_cases hPi : P i
    · obtain ⟨st', hGo, hM1, hS1⟩ := hSt.1 hPi
      refine ⟨UInt64.ofNat i, st', hGo, ?_, fun _ => ⟨?_, ?_⟩, fun hEq => ?_, hM1,
        stackStep_mono hS1 (by rw [hMul]; exact Nat.le_add_left _ _)⟩
      · rw [u64_ofNat_toNat_n hi]; exact Nat.le_of_lt hi
      · rwa [u64_ofNat_toNat_n hi]
      · rw [u64_ofNat_toNat_n hi]; exact hPrev
      · have hN := congrArg UInt64.toNat hEq
        rw [u64_ofNat_toNat_n hi] at hN; omega
    · obtain ⟨st1, hM1, hS1, hCont⟩ := hSt.2 hPi
      have hRmNext : StackRoom st1 ((n.toNat - (i + 1)) * stepStack) :=
        hS1.room_after (by rw [← hMul]; exact hRm)
      have hPrevNext : ∀ j, j < i + 1 → ¬ P j := fun j hj =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (hPrev j) (fun hEq => hEq ▸ hPi)
      obtain ⟨idx, s', hGo, hLe, hHit, hMiss, hM2, hS2⟩ :=
        ih (i + 1) st1 (by omega) (by omega) (hMem.trans_same hM1) hPrevNext hRmNext
      exact ⟨idx, s', hCont idx s' hGo, hLe, hHit, hMiss, hM1.trans_same hM2,
        by rw [hMul, Nat.add_comm]; exact hS1.trans hS2⟩

/-- Forward constructive execution for `findFirst` given a witness `k < n.toNat` satisfying `P k`:
    terminates at the first match `idx ≤ k` using only `(k + 1) * stepStack` stack room. -/
theorem u64_findFirst_constructive_hit {n : UInt64} {go : UInt64 → SolanaM UInt64}
    (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    {k : Nat} (hk : k < n.toNat) (hPk : P k)
    (hStep : ∀ i st, i ≤ k → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      (P i → ∃ st', go (UInt64.ofNat i) st = .ok (UInt64.ofNat i) st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) ∧
      (¬ P i → ∃ st1, MemStackOr st st1 (fun _ => False) ∧ StackStep st st1 stepStack ∧
        ∀ r st', go (UInt64.ofNat (i + 1)) st1 = .ok r st' → go (UInt64.ofNat i) st = .ok r st'))
    (hRoom : StackRoom s0 ((k + 1) * stepStack)) :
    ∃ idx s', go 0 s0 = .ok idx s' ∧ idx.toNat ≤ k ∧ idx.toNat < n.toNat ∧
      P idx.toNat ∧ (∀ j, j < idx.toNat → ¬ P j) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' ((k + 1) * stepStack) := by
  suffices ∀ rem i st, k - i = rem → i ≤ k →
      MemStackOr s0 st (fun _ => False) → (∀ j, j < i → ¬ P j) →
      StackRoom st ((k + 1 - i) * stepStack) →
      ∃ idx s', go (UInt64.ofNat i) st = .ok idx s' ∧ idx.toNat ≤ k ∧ idx.toNat < n.toNat ∧
        P idx.toNat ∧ (∀ j, j < idx.toNat → ¬ P j) ∧
        MemStackOr st s' (fun _ => False) ∧ StackStep st s' ((k + 1 - i) * stepStack) by
    have hZero : (0 : UInt64) = UInt64.ofNat 0 := rfl
    rw [hZero]
    simpa only [Nat.sub_zero] using
      this k 0 s0 (Nat.sub_zero _) (Nat.zero_le _) (MemStackOr.refl s0 _)
        (fun j hj => by simp at hj) (by simpa using hRoom)
  intro rem
  induction rem with
  | zero =>
    intro i st hRem hle hMem hPrev hRm
    have hik : i = k := by omega
    subst hik
    have hMul : (i + 1 - i) * stepStack = stepStack := by simp
    obtain ⟨st', hGo, hM1, hS1⟩ := (hStep i st (Nat.le_refl _) hMem (hMul ▸ hRm)).1 hPk
    have hiN : i < n.toNat := hk
    refine ⟨UInt64.ofNat i, st', hGo, ?_, ?_, ?_, ?_, hM1, by rw [show i + 1 - i = 1 by omega, Nat.one_mul]; exact hS1⟩
    · rw [u64_ofNat_toNat_n hiN]; exact Nat.le_refl _
    · rw [u64_ofNat_toNat_n hiN]; exact hiN
    · rwa [u64_ofNat_toNat_n hiN]
    · rw [u64_ofNat_toNat_n hiN]; exact hPrev
  | succ m ih =>
    intro i st hRem hle hMem hPrev hRm
    have hik : i < k := by omega
    have hiN : i < n.toNat := Nat.lt_trans hik hk
    have hMul : (k + 1 - i) * stepStack = (k + 1 - (i + 1)) * stepStack + stepStack := by
      rw [show k + 1 - i = (k + 1 - (i + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have hRm1 : StackRoom st stepStack := hRm.mono (by rw [hMul]; exact Nat.le_add_left _ _)
    have hSt := hStep i st (Nat.le_of_lt hik) hMem hRm1
    by_cases hPi : P i
    · obtain ⟨st', hGo, hM1, hS1⟩ := hSt.1 hPi
      refine ⟨UInt64.ofNat i, st', hGo, ?_, ?_, ?_, ?_, hM1,
        stackStep_mono hS1 (by rw [hMul]; exact Nat.le_add_left _ _)⟩
      · rw [u64_ofNat_toNat_n hiN]; exact Nat.le_of_lt hik
      · rw [u64_ofNat_toNat_n hiN]; exact hiN
      · rwa [u64_ofNat_toNat_n hiN]
      · rw [u64_ofNat_toNat_n hiN]; exact hPrev
    · obtain ⟨st1, hM1, hS1, hCont⟩ := hSt.2 hPi
      have hRmNext : StackRoom st1 ((k + 1 - (i + 1)) * stepStack) :=
        hS1.room_after (by rw [← hMul]; exact hRm)
      have hPrevNext : ∀ j, j < i + 1 → ¬ P j := fun j hj =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (hPrev j) (fun hEq => hEq ▸ hPi)
      obtain ⟨idx, s', hGo, hLe, hLt, hP, hMin, hM2, hS2⟩ :=
        ih (i + 1) st1 (by omega) (by omega) (hMem.trans_same hM1) hPrevNext hRmNext
      exact ⟨idx, s', hCont idx s' hGo, hLe, hLt, hP, hMin, hM1.trans_same hM2,
        by rw [hMul, Nat.add_comm]; exact hS1.trans hS2⟩

private theorem findFirst_pred_step_of_fwd {n : UInt64} {go : UInt64 → SolanaM UInt64}
    {pred : UInt64 → SolanaM Bool}
    (hLt : ∀ i, i < n → go i = pred i >>= fun ok => if ok then pure i else go (i + 1))
    (P : Nat → Prop) (B stepStack : Nat) (hBn : B ≤ n.toNat) (s0 : SvmState)
    (hPred : ∀ i st, i < B → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ b st', pred (UInt64.ofNat i) st = .ok b st' ∧
        (b = true ↔ P i) ∧ MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) :
    ∀ i st, i < B → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      (P i → ∃ st', go (UInt64.ofNat i) st = .ok (UInt64.ofNat i) st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) ∧
      (¬ P i → ∃ st1, MemStackOr st st1 (fun _ => False) ∧ StackStep st st1 stepStack ∧
        ∀ r st', go (UInt64.ofNat (i + 1)) st1 = .ok r st' → go (UInt64.ofNat i) st = .ok r st') := by
  intro i st hi hMem hRm
  have hiU := u64_ofNat_lt_of_lt (Nat.lt_of_lt_of_le hi hBn)
  obtain ⟨b, st1, hP, hIff, hM1, hS1⟩ := hPred i st hi hMem hRm
  constructor
  · intro hPi
    have hb : b = true := hIff.mpr hPi
    subst hb
    refine ⟨st1, ?_, hM1, hS1⟩
    rw [hLt (UInt64.ofNat i) hiU, bind_ok_iff]
    exact ⟨true, st1, hP, by simp⟩
  · intro hnPi
    have hb : b = false := Bool.eq_false_iff.mpr fun ht => hnPi (hIff.mp ht)
    subst hb
    refine ⟨st1, hM1, hS1, fun r st' hNext => ?_⟩
    rw [hLt (UInt64.ofNat i) hiU, bind_ok_iff]
    refine ⟨false, st1, hP, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rwa [u64_ofNat_succ]

theorem u64_findFirst_pred_constructive_all {n : UInt64} {go : UInt64 → SolanaM UInt64}
    {pred : UInt64 → SolanaM Bool}
    (hLt : ∀ i, i < n → go i = pred i >>= fun ok => if ok then pure i else go (i + 1))
    (hGe : ∀ i, ¬ i < n → go i = pure n)
    (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    (hPred : ∀ i st, i < n.toNat → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ b st', pred (UInt64.ofNat i) st = .ok b st' ∧
        (b = true ↔ P i) ∧ MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack)
    (hRoom : StackRoom s0 (n.toNat * stepStack)) :
    ∃ idx s', go 0 s0 = .ok idx s' ∧ idx.toNat ≤ n.toNat ∧
      (idx.toNat < n.toNat → P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j) ∧
      (idx = n → ∀ j, j < n.toNat → ¬ P j) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (n.toNat * stepStack) :=
  u64_findFirst_constructive_all P stepStack s0 hGe
    (findFirst_pred_step_of_fwd hLt P n.toNat stepStack (Nat.le_refl _) s0 hPred) hRoom

theorem u64_findFirst_pred_constructive_hit {n : UInt64} {go : UInt64 → SolanaM UInt64}
    {pred : UInt64 → SolanaM Bool}
    (hLt : ∀ i, i < n → go i = pred i >>= fun ok => if ok then pure i else go (i + 1))
    (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    {k : Nat} (hk : k < n.toNat) (hPk : P k)
    (hPred : ∀ i st, i ≤ k → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ b st', pred (UInt64.ofNat i) st = .ok b st' ∧
        (b = true ↔ P i) ∧ MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack)
    (hRoom : StackRoom s0 ((k + 1) * stepStack)) :
    ∃ idx s', go 0 s0 = .ok idx s' ∧ idx.toNat ≤ k ∧ idx.toNat < n.toNat ∧
      P idx.toNat ∧ (∀ j, j < idx.toNat → ¬ P j) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' ((k + 1) * stepStack) :=
  u64_findFirst_constructive_hit P stepStack s0 hk hPk
    (fun i st hik =>
      findFirst_pred_step_of_fwd hLt P (k + 1) stepStack hk s0
        (fun j st' hj => hPred j st' (Nat.le_of_lt_succ hj)) i st (Nat.lt_succ_of_le hik))
    hRoom

/-- Backward fold specification with invariant for any `LoopAuto`-shape fold loop `go`. -/
theorem u64_fold_inv_spec {β : Type} {n : UInt64} {go body : UInt64 → β → SolanaM β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = pure a)
    (Inv : Nat → β → Prop) (f : Nat → β → β) (init : β) {s0 s' : SvmState} {res : β}
    (hInit : Inv 0 init)
    (hStep : ∀ i a st a' st', i < n.toNat → Inv i a → MemStackOr s0 st (fun _ => False) →
      body (UInt64.ofNat i) a st = .ok a' st' →
      MemStackOr st st' (fun _ => False) ∧ a' = f i a ∧ Inv (i + 1) a')
    (hok : go 0 init s0 = .ok res s') :
    MemStackOr s0 s' (fun _ => False) ∧ res = natFold f n.toNat init ∧ Inv n.toNat res :=
  u64_loop_inv hLt hGe
    (Inv := fun k a st => MemStackOr s0 st (fun _ => False) ∧
      a = natFold f k.toNat init ∧ Inv k.toNat a)
    (Post := fun r st => MemStackOr s0 st (fun _ => False) ∧
      r = natFold f n.toNat init ∧ Inv n.toNat r)
    (fun i a st a' st' hlt ⟨hMem, hAcc, hI⟩ hB => by
      have hiN := UInt64.lt_iff_toNat_lt.mp hlt
      have hB' : body (UInt64.ofNat i.toNat) a st = .ok a' st' := by simpa [UInt64.ofNat_toNat] using hB
      obtain ⟨hM1, hEq, hI1⟩ := hStep i.toNat a st a' st' hiN hI hMem hB'
      refine ⟨hMem.trans_same hM1, ?_, ?_⟩
      · rw [idx_succ_toNat hlt, natFold_succ, hEq, hAcc]
      · rwa [idx_succ_toNat hlt])
    (fun a st r st' hI hf => by
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hf
      exact hI)
    UInt64.zero_le
    ⟨MemStackOr.refl s0 _, by simp [natFold_zero], by simpa using hInit⟩
    hok

/-- Backward fold specification for any `LoopAuto`-shape fold loop `go`. -/
theorem u64_fold_spec {β : Type} {n : UInt64} {go body : UInt64 → β → SolanaM β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = pure a)
    (f : Nat → β → β) (init : β) {s0 s' : SvmState} {res : β}
    (hStep : ∀ i a st a' st', i < n.toNat → MemStackOr s0 st (fun _ => False) →
      body (UInt64.ofNat i) a st = .ok a' st' →
      MemStackOr st st' (fun _ => False) ∧ a' = f i a)
    (hok : go 0 init s0 = .ok res s') :
    MemStackOr s0 s' (fun _ => False) ∧ res = natFold f n.toNat init :=
  let h := u64_fold_inv_spec hLt hGe (fun _ _ => True) f init trivial
    (fun i a st a' st' hi _ hMem hB =>
      let ⟨hM, hE⟩ := hStep i a st a' st' hi hMem hB
      ⟨hM, hE, trivial⟩) hok
  ⟨h.1, h.2.1⟩

/-- Forward constructive execution for any `LoopAuto`-shape fold loop `go`. -/
theorem u64_fold_constructive {β : Type} {n : UInt64} {go body : UInt64 → β → SolanaM β}
    (hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = pure a)
    (Inv : Nat → β → Prop) (f : Nat → β → β) (stepStack : Nat) (init : β) (s0 : SvmState)
    (hInit : Inv 0 init)
    (hRoom : StackRoom s0 (n.toNat * stepStack))
    (hStep : ∀ i a st, i < n.toNat → Inv i a → MemStackOr s0 st (fun _ => False) →
      StackRoom st stepStack →
      ∃ st', body (UInt64.ofNat i) a st = .ok (f i a) st' ∧
        Inv (i + 1) (f i a) ∧ MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) :
    ∃ s', go 0 init s0 = .ok (natFold f n.toNat init) s' ∧
      Inv n.toNat (natFold f n.toNat init) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (n.toNat * stepStack) := by
  have hFwd := u64_loop_fwd hLt hGe (a := init)
    (Inv := fun k a st => MemStackOr s0 st (fun _ => False) ∧
      a = natFold f k.toNat init ∧ Inv k.toNat a ∧
      StackStep s0 st (k.toNat * stepStack) ∧
      StackRoom st ((n.toNat - k.toNat) * stepStack))
    (Post := fun res st => res = natFold f n.toNat init ∧ Inv n.toNat res ∧
      MemStackOr s0 st (fun _ => False) ∧ StackStep s0 st (n.toNat * stepStack))
    (fun i a st hlt ⟨hMem, hAcc, hI, hStk, hRm⟩ => by
      have hiN := UInt64.lt_iff_toNat_lt.mp hlt
      have hMul : (n.toNat - i.toNat) * stepStack =
          (n.toNat - (i.toNat + 1)) * stepStack + stepStack := by
        rw [show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have hRm1 : StackRoom st stepStack := hRm.mono (by rw [hMul]; exact Nat.le_add_left _ _)
      obtain ⟨st', hB, hI1, hM1, hS1⟩ := hStep i.toNat a st hiN hI hMem hRm1
      have hB' : body i a st = .ok (f i.toNat a) st' := by simpa [UInt64.ofNat_toNat] using hB
      refine ⟨f i.toNat a, st', hB', hMem.trans_same hM1, ?_, ?_, ?_, ?_⟩
      · rw [idx_succ_toNat hlt, natFold_succ, hAcc]
      · rw [idx_succ_toNat hlt]; exact hI1
      · rw [idx_succ_toNat hlt, Nat.add_mul, Nat.one_mul]; exact hStk.trans hS1
      · rw [idx_succ_toNat hlt]; exact hS1.room_after (by rw [← hMul]; exact hRm))
    (fun a st ⟨hMem, hAcc, hI, hStk, _⟩ =>
      ⟨natFold f n.toNat init, st,
        by rw [← hAcc]; exact (pure_ok_iff ..).mpr ⟨rfl, rfl⟩,
        rfl, hAcc ▸ hI, hMem, hStk⟩)
    UInt64.zero_le
    ⟨MemStackOr.refl s0 _, rfl, by simpa using hInit,
      by simp [StackStep.refl], by simpa using hRoom⟩
  rcases hFwd with ⟨res, s', hOk, rfl, hInv, hMem, hStk⟩
  exact ⟨s', hOk, hInv, hMem, hStk⟩

/-- Backward safety for any `LoopAuto`-shape count loop `go : UInt64 → UInt64 → SolanaM UInt64`. -/
theorem u64_count_spec {n : UInt64} {go : UInt64 → UInt64 → SolanaM UInt64}
    {pred : UInt64 → SolanaM Bool}
    (hLt : ∀ i a, i < n → go i a =
      (do let ok ← pred i; if ok then pure (a + 1) else pure a) >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = pure a)
    (p : Nat → Bool) {s0 s' : SvmState} {cnt : UInt64}
    (hPred : ∀ i st b st', i < n.toNat → MemStackOr s0 st (fun _ => False) →
      pred (UInt64.ofNat i) st = .ok b st' →
      MemStackOr st st' (fun _ => False) ∧ b = p i)
    (hok : go 0 0 s0 = .ok cnt s') :
    MemStackOr s0 s' (fun _ => False) ∧ cnt.toNat = natCount p n.toNat ∧
    cnt.toNat ≤ n.toNat ∧ cnt = UInt64.ofNat (natCount p n.toNat) := by
  have hInv := u64_fold_inv_spec hLt hGe
    (fun k a => a.toNat = natCount p k) (fun i a => if p i then a + 1 else a) 0
    rfl
    (fun i a st a' st' hi hAcc hMem hB => by
      rw [bind_ok_iff] at hB
      rcases hB with ⟨b, st1, hP, hTail⟩
      obtain ⟨hM1, rfl⟩ := hPred i st b st1 hi hMem hP
      have hLe : a.toNat ≤ i := hAcc ▸ natCount_le p i
      have h1 : (1 : UInt64).toNat = 1 := rfl
      cases hp : p i
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hTail
        exact ⟨hM1, rfl, by rw [natCount_succ, hp]; simpa using hAcc⟩
      · simp only [hp, ↓reduceIte] at hTail ⊢
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hTail
        have hNoWrap : a.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) n.toNat_lt
        have hAdd : (a + 1).toNat = natCount p i + 1 := by
          rw [u64_add_toNat_noWrap (by rw [h1]; exact hNoWrap), h1, hAcc]
        exact ⟨hM1, rfl, by rw [natCount_succ, hp]; simpa using hAdd⟩)
    hok
  rcases hInv with ⟨hMem, _, hCnt⟩
  have hLe : cnt.toNat ≤ n.toNat := hCnt ▸ natCount_le p n.toNat
  have hLt : natCount p n.toNat < 2 ^ 64 := hCnt ▸ Nat.lt_of_le_of_lt hLe n.toNat_lt
  have hEq : cnt = UInt64.ofNat (natCount p n.toNat) :=
    UInt64.toNat_inj.mp (by rw [hCnt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt])
  exact ⟨hMem, hCnt, hLe, hEq⟩

/-- Forward constructive execution for any `LoopAuto`-shape count loop `go`. -/
theorem u64_count_constructive {n : UInt64} {go : UInt64 → UInt64 → SolanaM UInt64}
    {pred : UInt64 → SolanaM Bool}
    (hLt : ∀ i a, i < n → go i a =
      (do let ok ← pred i; if ok then pure (a + 1) else pure a) >>= fun a' => go (i + 1) a')
    (hGe : ∀ i a, ¬ i < n → go i a = pure a)
    (p : Nat → Bool) (stepStack : Nat) (s0 : SvmState)
    (hPred : ∀ i st, i < n.toNat → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ st', pred (UInt64.ofNat i) st = .ok (p i) st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack)
    (hRoom : StackRoom s0 (n.toNat * stepStack)) :
    ∃ cnt s', go 0 0 s0 = .ok cnt s' ∧ cnt.toNat = natCount p n.toNat ∧
      cnt.toNat ≤ n.toNat ∧ cnt = UInt64.ofNat (natCount p n.toNat) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (n.toNat * stepStack) := by
  have hFwd := u64_fold_constructive hLt hGe
    (fun k (a : UInt64) => a.toNat = natCount p k) (fun i a => if p i then a + 1 else a)
    stepStack (0 : UInt64) s0 rfl hRoom
    (fun i a st hi hAcc hMem hRm => by
      obtain ⟨st', hP, hM1, hS1⟩ := hPred i st hi hMem hRm
      have hLe : a.toNat ≤ i := hAcc ▸ natCount_le p i
      have h1 : (1 : UInt64).toNat = 1 := rfl
      refine ⟨st', ?_, ?_, hM1, hS1⟩
      · rw [bind_ok_iff]
        refine ⟨p i, st', hP, ?_⟩
        cases hp : p i <;> simp
      · cases hp : p i
        · simp only [hp, Bool.false_eq_true, ↓reduceIte, natCount_succ]; simpa using hAcc
        · simp only [hp, ↓reduceIte, natCount_succ]
          have hNoWrap : a.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) n.toNat_lt
          rw [u64_add_toNat_noWrap (by rw [h1]; exact hNoWrap), h1, hAcc])
  rcases hFwd with ⟨s', hOk, hCnt, hMem, hStk⟩
  have hLe : (natFold (fun i (a : UInt64) => if p i then a + 1 else a) n.toNat 0).toNat ≤ n.toNat :=
    hCnt ▸ natCount_le p n.toNat
  have hLt : natCount p n.toNat < 2 ^ 64 := hCnt ▸ Nat.lt_of_le_of_lt hLe n.toNat_lt
  have hEq : natFold (fun i (a : UInt64) => if p i then a + 1 else a) n.toNat 0 =
      UInt64.ofNat (natCount p n.toNat) :=
    UInt64.toNat_inj.mp (by rw [hCnt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt])
  exact ⟨_, s', hOk, hCnt, hLe, hEq, hMem, hStk⟩

/-! #### 5.2 `ArrayLayout` Scan Combinators (`arrayForAll`, `arrayFindFirst`, `arrayCount`, `arrayFold`) -/

/-- Check every element `0 .. L.cap - 1` using `forLoop`. -/
def arrayForAll (L : ArrayLayout) (base : Ptr) (check : UInt64 → Ptr → SolanaM Unit) :
    SolanaM Unit :=
  forLoop 0 L.capU64 (fun idx _ => check idx (L.elemPtr base idx.toNat)) ()

/-- Find the first index `0 .. L.cap - 1` where `pred` returns `true` (early exit),
    or return sentinel `L.capU64` if none matches. -/
def arrayFindFirstFrom (L : ArrayLayout) (base : Ptr)
    (pred : UInt64 → Ptr → SolanaM Bool) (lo : UInt64) : SolanaM UInt64 :=
  if h : lo < L.capU64 then do
    let ok ← pred lo (L.elemPtr base lo.toNat)
    if ok then pure lo
    else arrayFindFirstFrom L base pred (lo + 1)
  else pure L.capU64
termination_by L.capU64.toNat - lo.toNat
decreasing_by
  rw [idx_succ_toNat h]
  have := UInt64.lt_iff_toNat_lt.mp h
  omega

/-- Find the first index `0 .. L.cap - 1` matching `pred`, or return `L.capU64`. -/
@[inline] def arrayFindFirst (L : ArrayLayout) (base : Ptr)
    (pred : UInt64 → Ptr → SolanaM Bool) : SolanaM UInt64 :=
  arrayFindFirstFrom L base pred 0

/-- Find the first index `0 .. L.cap - 1` matching `pred`, or fail with `err`. -/
@[inline] def arrayFindFirstOrFail (L : ArrayLayout) (base : Ptr)
    (pred : UInt64 → Ptr → SolanaM Bool) (err : UInt64) : SolanaM UInt64 := do
  let idx ← arrayFindFirst L base pred
  SolanaM.require (idx < L.capU64) err
  return idx

/-- Count elements `0 .. L.cap - 1` satisfying `pred` using `forLoop`. -/
def arrayCount (L : ArrayLayout) (base : Ptr) (pred : UInt64 → Ptr → SolanaM Bool) :
    SolanaM UInt64 :=
  forLoop 0 L.capU64 (fun idx acc => do
    let ok ← pred idx (L.elemPtr base idx.toNat)
    if ok then pure (acc + 1) else pure acc) 0

/-- Bounded fold over elements `0 .. L.cap - 1` using `forLoop`. -/
def arrayFold {β : Type} (L : ArrayLayout) (base : Ptr)
    (step : UInt64 → Ptr → β → SolanaM β) (init : β) : SolanaM β :=
  forLoop 0 L.capU64 (fun idx acc => step idx (L.elemPtr base idx.toNat) acc) init

private theorem arrayFindFirstFrom_lt (L : ArrayLayout) (base : Ptr)
    (pred : UInt64 → Ptr → SolanaM Bool) :
    ∀ lo, lo < L.capU64 → arrayFindFirstFrom L base pred lo =
      pred lo (L.elemPtr base lo.toNat) >>= fun ok =>
        if ok then pure lo else arrayFindFirstFrom L base pred (lo + 1) := by
  intro lo hlt
  rw [arrayFindFirstFrom]
  simp only [hlt, ↓reduceDIte]

private theorem arrayFindFirstFrom_ge (L : ArrayLayout) (base : Ptr)
    (pred : UInt64 → Ptr → SolanaM Bool) :
    ∀ lo, ¬ lo < L.capU64 → arrayFindFirstFrom L base pred lo = pure L.capU64 := by
  intro lo hge
  rw [arrayFindFirstFrom]
  simp only [hge, ↓reduceDIte]

private theorem arrayElem_ofNat_eq {L : ArrayLayout} {i : Nat} (hi : i < L.cap) :
    (UInt64.ofNat i).toNat = i :=
  L.ofNat_toNat_of_lt hi

/-! #### 5.3 `forLoop` & `arrayForAll` Backward + Constructive Specs -/

theorem forLoop_forAll_spec {n : UInt64} {body : UInt64 → SolanaM Unit}
    (P : Nat → Prop) {s0 s' : SvmState}
    (hStep : ∀ i st st', i < n.toNat → MemStackOr s0 st (fun _ => False) →
      body (UInt64.ofNat i) st = .ok () st' →
      MemStackOr st st' (fun _ => False) ∧ P i)
    (hok : forLoop 0 n (fun idx _ => body idx) () s0 = .ok () s') :
    MemStackOr s0 s' (fun _ => False) ∧ ∀ i, i < n.toNat → P i :=
  u64_forAll_spec
    (go := fun i => forLoop i n (fun idx _ => body idx) ()) (body := body)
    (fun i hi => forLoop_lt n _ i () hi)
    (fun i hni => forLoop_ge n _ i () hni)
    P hStep hok

theorem forLoop_forAll_constructive {n : UInt64} {body : UInt64 → SolanaM Unit}
    (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    (hAll : ∀ i, i < n.toNat → P i)
    (hRoom : StackRoom s0 (n.toNat * stepStack))
    (hStep : ∀ i st, i < n.toNat → P i →
      MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ st', body (UInt64.ofNat i) st = .ok () st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) :
    ∃ s', forLoop 0 n (fun idx _ => body idx) () s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (n.toNat * stepStack) :=
  u64_forAll_constructive
    (go := fun i => forLoop i n (fun idx _ => body idx) ()) (body := body)
    (fun i hi => forLoop_lt n _ i () hi)
    (fun i hni => forLoop_ge n _ i () hni)
    P stepStack s0 hAll hRoom hStep

/-- Backward safety of `arrayForAll`: if it returns `.ok ()`, `∀ i < L.cap, P i` and account
    memory is untouched (`MemStackOr s0 s' (fun _ => False)`). -/
theorem array_forAll_spec {L : ArrayLayout} {base : Ptr} {check : UInt64 → Ptr → SolanaM Unit}
    (P : Nat → Prop) {s0 s' : SvmState}
    (hStep : ∀ i st st', i < L.cap → MemStackOr s0 st (fun _ => False) →
      check (UInt64.ofNat i) (L.elemPtr base i) st = .ok () st' →
      MemStackOr st st' (fun _ => False) ∧ P i)
    (hok : arrayForAll L base check s0 = .ok () s') :
    MemStackOr s0 s' (fun _ => False) ∧ ∀ i, i < L.cap → P i := by
  have h := forLoop_forAll_spec (n := L.capU64) (body := fun idx => check idx (L.elemPtr base idx.toNat))
    P (fun i st st' hi hMem hB =>
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      hStep i st st' hi' hMem (by simpa [arrayElem_ofNat_eq hi'] using hB))
    hok
  exact ⟨h.1, fun i hi => h.2 i (by rwa [L.capU64_toNat])⟩

/-- Pure read-only backward safety of `arrayForAll`. -/
theorem array_forAll_pure_spec {L : ArrayLayout} {base : Ptr} {check : UInt64 → Ptr → SolanaM Unit}
    (P : Nat → Prop) {s0 s' : SvmState}
    (hStep : ∀ i st', i < L.cap → check (UInt64.ofNat i) (L.elemPtr base i) s0 = .ok () st' →
      st' = s0 ∧ P i)
    (hok : arrayForAll L base check s0 = .ok () s') :
    s' = s0 ∧ ∀ i, i < L.cap → P i := by
  have h := u64_forAll_pure_spec (n := L.capU64)
    (go := fun i => forLoop i L.capU64 (fun idx _ => check idx (L.elemPtr base idx.toNat)) ())
    (body := fun idx => check idx (L.elemPtr base idx.toNat))
    (fun i hi => forLoop_lt L.capU64 _ i () hi)
    (fun i hni => forLoop_ge L.capU64 _ i () hni)
    P (fun i st' hi hB =>
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      hStep i st' hi' (by simpa [arrayElem_ofNat_eq hi'] using hB))
    hok
  exact ⟨h.1, fun i hi => h.2 i (by rwa [L.capU64_toNat])⟩

/-- `StructArrayLens` backward safety for `arrayForAll` over element predicate `P : Nat → α → Prop`. -/
theorem array_forAll_spec_lens {α : Type} {L : ArrayLayout} {readElem : SvmState → Ptr → α}
    (lens : StructArrayLens L readElem) {base : Ptr} (hv : L.Valid base)
    {check : UInt64 → Ptr → SolanaM Unit} (P : Nat → α → Prop) {s0 s' : SvmState}
    (hStep : ∀ i st st', i < L.cap →
      check (UInt64.ofNat i) (L.elemPtr base i) st = .ok () st' →
      MemStackOr st st' (fun _ => False) ∧ P i (readElem st (L.elemPtr base i)))
    (hok : arrayForAll L base check s0 = .ok () s') :
    MemStackOr s0 s' (fun _ => False) ∧ ∀ i, i < L.cap → P i (readElem s0 (L.elemPtr base i)) :=
  array_forAll_spec (fun i => P i (readElem s0 (L.elemPtr base i)))
    (fun i st st' hi hMem hB => by
      obtain ⟨hM1, hP⟩ := hStep i st st' hi hB
      rw [lens.readElem_eq_of_memStackOr_empty hv hi hMem] at hP
      exact ⟨hM1, hP⟩)
    hok

/-- Forward constructive execution of `arrayForAll` with `StackRoom` budget. -/
theorem array_forAll_constructive {L : ArrayLayout} {base : Ptr}
    {check : UInt64 → Ptr → SolanaM Unit}
    (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    (hAll : ∀ i, i < L.cap → P i)
    (hRoom : StackRoom s0 (L.cap * stepStack))
    (hStep : ∀ i st, i < L.cap → P i →
      MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ st', check (UInt64.ofNat i) (L.elemPtr base i) st = .ok () st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) :
    ∃ s', arrayForAll L base check s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (L.cap * stepStack) := by
  have h := forLoop_forAll_constructive (n := L.capU64)
    (body := fun idx => check idx (L.elemPtr base idx.toNat)) P stepStack s0
    (fun i hi => hAll i (by rwa [L.capU64_toNat] at hi))
    (by rwa [L.capU64_toNat])
    (fun i st hi hP hMem hRm => by
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      obtain ⟨st', hC, hM, hS⟩ := hStep i st hi' hP hMem hRm
      exact ⟨st', by simpa [arrayElem_ofNat_eq hi'] using hC, hM, hS⟩)
  rw [L.capU64_toNat] at h
  exact h

/-- Pure read-only forward constructive execution of `arrayForAll`. -/
theorem array_forAll_pure_constructive {L : ArrayLayout} {base : Ptr}
    {check : UInt64 → Ptr → SolanaM Unit} (P : Nat → Prop) (s0 : SvmState)
    (hAll : ∀ i, i < L.cap → P i)
    (hStep : ∀ i, i < L.cap → P i → check (UInt64.ofNat i) (L.elemPtr base i) s0 = .ok () s0) :
    arrayForAll L base check s0 = .ok () s0 :=
  u64_forAll_pure_constructive (n := L.capU64)
    (go := fun i => forLoop i L.capU64 (fun idx _ => check idx (L.elemPtr base idx.toNat)) ())
    (body := fun idx => check idx (L.elemPtr base idx.toNat))
    (fun i hi => forLoop_lt L.capU64 _ i () hi)
    (fun i hni => forLoop_ge L.capU64 _ i () hni)
    P s0
    (fun i hi => hAll i (by rwa [L.capU64_toNat] at hi))
    (fun i hi hP => by
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      simpa [arrayElem_ofNat_eq hi'] using hStep i hi' hP)

/-- `StructArrayLens` forward constructive execution of `arrayForAll`. -/
theorem array_forAll_constructive_lens {α : Type} {L : ArrayLayout}
    {readElem : SvmState → Ptr → α} (lens : StructArrayLens L readElem)
    {base : Ptr} (hv : L.Valid base) {check : UInt64 → Ptr → SolanaM Unit}
    (P : Nat → α → Prop) (stepStack : Nat) (s0 : SvmState)
    (hAll : ∀ i, i < L.cap → P i (readElem s0 (L.elemPtr base i)))
    (hRoom : StackRoom s0 (L.cap * stepStack))
    (hStep : ∀ i st, i < L.cap → P i (readElem st (L.elemPtr base i)) →
      StackRoom st stepStack →
      ∃ st', check (UInt64.ofNat i) (L.elemPtr base i) st = .ok () st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) :
    ∃ s', arrayForAll L base check s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (L.cap * stepStack) :=
  array_forAll_constructive (fun i => P i (readElem s0 (L.elemPtr base i))) stepStack s0 hAll hRoom
    (fun i st hi hP hMem hRm =>
      hStep i st hi (by rwa [lens.readElem_eq_of_memStackOr_empty hv hi hMem]) hRm)

/-! #### 5.4 `arrayFindFirst` & `arrayFindFirstOrFail` Backward + Constructive Specs -/

/-- Backward safety of `arrayFindFirst`: returns `idx ≤ L.cap`, where `idx < L.cap` means first
    match at `idx` (`P idx` and `∀ j < idx, ¬ P j`), and `idx = L.capU64` means `∀ j < L.cap, ¬ P j`. -/
theorem array_findFirst_spec {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} (P : Nat → Prop) {s0 s' : SvmState} {idx : UInt64}
    (hPred : ∀ i st b st', i < L.cap → MemStackOr s0 st (fun _ => False) →
      pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' →
      MemStackOr st st' (fun _ => False) ∧ (b = true ↔ P i))
    (hok : arrayFindFirst L base pred s0 = .ok idx s') :
    MemStackOr s0 s' (fun _ => False) ∧ idx.toNat ≤ L.cap ∧
    (idx.toNat < L.cap → P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j) ∧
    (idx = L.capU64 → ∀ j, j < L.cap → ¬ P j) := by
  have h := u64_findFirst_pred_spec
    (arrayFindFirstFrom_lt L base pred) (arrayFindFirstFrom_ge L base pred) P
    (fun i st b st' hi hMem hP => by
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      exact hPred i st b st' hi' hMem (by simpa [arrayElem_ofNat_eq hi'] using hP))
    hok
  simpa only [L.capU64_toNat] using h

/-- Pure read-only backward safety of `arrayFindFirst`. -/
theorem array_findFirst_pure_spec {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} (P : Nat → Prop) {s0 s' : SvmState} {idx : UInt64}
    (hPred : ∀ i st b st', i < L.cap →
      pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' → st' = st ∧ (b = true ↔ P i))
    (hok : arrayFindFirst L base pred s0 = .ok idx s') :
    s' = s0 ∧ idx.toNat ≤ L.cap ∧
    (idx.toNat < L.cap → P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j) ∧
    (idx = L.capU64 → ∀ j, j < L.cap → ¬ P j) := by
  have hSpec := u64_loop_ind (n := L.capU64) (go := fun i (_ : Unit) => arrayFindFirstFrom L base pred i)
    (Inv := fun i _ st => st = s0 ∧ ∀ j, j < i.toNat → ¬ P j)
    (Post := fun r st => st = s0 ∧ r.toNat ≤ L.cap ∧
      (r.toNat < L.cap → P r.toNat ∧ ∀ j, j < r.toNat → ¬ P j) ∧
      (r = L.capU64 → ∀ j, j < L.cap → ¬ P j))
    (fun i _ st r st' hn ⟨hSt, hPrev⟩ hg => by
      have hni : ¬ i < L.capU64 := fun hlt =>
        Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hlt) (UInt64.le_iff_toNat_le.mp hn))
      rw [arrayFindFirstFrom_ge L base pred i hni] at hg
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hg
      have hGeN : L.cap ≤ i.toNat := by simpa [L.capU64_toNat] using UInt64.le_iff_toNat_le.mp hn
      exact ⟨hSt, by rw [L.capU64_toNat]; exact Nat.le_refl _,
        fun hlt => by rw [L.capU64_toNat] at hlt; exact absurd hlt (Nat.lt_irrefl _),
        fun _ j hj => hPrev j (Nat.lt_of_lt_of_le hj hGeN)⟩)
    (fun i _ st r st' hlt ⟨hSt, hPrev⟩ hg => by
      subst hSt
      have hiN : i.toNat < L.cap := by simpa [L.capU64_toNat] using UInt64.lt_iff_toNat_lt.mp hlt
      rw [arrayFindFirstFrom_lt L base pred i hlt, bind_ok_iff] at hg
      rcases hg with ⟨b, st1, hP, hTail⟩
      obtain ⟨rfl, hIff⟩ := hPred i.toNat st b st1 hiN (by simpa [UInt64.ofNat_toNat] using hP)
      cases b with
      | true =>
        simp only [↓reduceIte] at hTail
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hTail
        exact Or.inl ⟨rfl, Nat.le_of_lt hiN, fun _ => ⟨hIff.mp rfl, hPrev⟩,
          fun hEq => by have h := congrArg UInt64.toNat hEq; rw [L.capU64_toNat] at h; omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hTail
        refine Or.inr ⟨(), st1, ⟨rfl, fun j hj => ?_⟩, hTail⟩
        rw [idx_succ_toNat hlt] at hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt | rfl
        · exact hPrev j hLt
        · exact fun hp => Bool.false_ne_true (hIff.mpr hp))
    (i := 0) (a := ()) ⟨rfl, fun j hj => by simp at hj⟩ hok
  exact hSpec

theorem array_findFirst_spec_lens {α : Type} {L : ArrayLayout} {readElem : SvmState → Ptr → α}
    (lens : StructArrayLens L readElem) {base : Ptr} (hv : L.Valid base)
    {pred : UInt64 → Ptr → SolanaM Bool} (P : Nat → α → Prop) {s0 s' : SvmState} {idx : UInt64}
    (hPred : ∀ i st b st', i < L.cap →
      pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' →
      MemStackOr st st' (fun _ => False) ∧ (b = true ↔ P i (readElem st (L.elemPtr base i))))
    (hok : arrayFindFirst L base pred s0 = .ok idx s') :
    MemStackOr s0 s' (fun _ => False) ∧ idx.toNat ≤ L.cap ∧
    (idx.toNat < L.cap →
      P idx.toNat (readElem s0 (L.elemPtr base idx.toNat)) ∧
      ∀ j, j < idx.toNat → ¬ P j (readElem s0 (L.elemPtr base j))) ∧
    (idx = L.capU64 → ∀ j, j < L.cap → ¬ P j (readElem s0 (L.elemPtr base j))) :=
  array_findFirst_spec (fun i => P i (readElem s0 (L.elemPtr base i)))
    (fun i st b st' hi hMem hP => by
      obtain ⟨hM1, hIff⟩ := hPred i st b st' hi hP
      rw [lens.readElem_eq_of_memStackOr_empty hv hi hMem] at hIff
      exact ⟨hM1, hIff⟩)
    hok

/-- Forward constructive execution of `arrayFindFirst` given witness `k < L.cap` with `P k`:
    succeeds and returns the first match `idx ≤ k`. -/
theorem array_findFirst_constructive {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    {k : Nat} (hk : k < L.cap) (hPk : P k)
    (hPred : ∀ i st, i ≤ k → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ b st', pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' ∧
        (b = true ↔ P i) ∧ MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack)
    (hRoom : StackRoom s0 ((k + 1) * stepStack)) :
    ∃ idx s', arrayFindFirst L base pred s0 = .ok idx s' ∧ idx.toNat ≤ k ∧ idx.toNat < L.cap ∧
      P idx.toNat ∧ (∀ j, j < idx.toNat → ¬ P j) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' ((k + 1) * stepStack) := by
  have hk' : k < L.capU64.toNat := by rwa [L.capU64_toNat]
  have h := u64_findFirst_pred_constructive_hit
    (arrayFindFirstFrom_lt L base pred) P stepStack s0 hk' hPk
    (fun i st hik hMem hRm => by
      have hi : i < L.cap := Nat.lt_of_le_of_lt hik hk
      obtain ⟨b, st', hP, hIff, hM, hS⟩ := hPred i st hik hMem hRm
      exact ⟨b, st', by simpa [arrayElem_ofNat_eq hi] using hP, hIff, hM, hS⟩)
    hRoom
  simpa only [arrayFindFirst, L.capU64_toNat] using h

/-- Forward constructive execution of `arrayFindFirst` across all `0 .. L.cap - 1`:
    succeeds returning either the first match `< L.cap` or sentinel `L.capU64` if none matches. -/
theorem array_findFirst_constructive_all {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} (P : Nat → Prop) (stepStack : Nat) (s0 : SvmState)
    (hPred : ∀ i st, i < L.cap → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ b st', pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' ∧
        (b = true ↔ P i) ∧ MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack)
    (hRoom : StackRoom s0 (L.cap * stepStack)) :
    ∃ idx s', arrayFindFirst L base pred s0 = .ok idx s' ∧ idx.toNat ≤ L.cap ∧
      (idx.toNat < L.cap → P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j) ∧
      (idx = L.capU64 → ∀ j, j < L.cap → ¬ P j) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (L.cap * stepStack) := by
  have h := u64_findFirst_pred_constructive_all
    (arrayFindFirstFrom_lt L base pred) (arrayFindFirstFrom_ge L base pred) P stepStack s0
    (fun i st hi hMem hRm => by
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      obtain ⟨b, st', hP, hIff, hM, hS⟩ := hPred i st hi' hMem hRm
      exact ⟨b, st', by simpa [arrayElem_ofNat_eq hi'] using hP, hIff, hM, hS⟩)
    (by rwa [L.capU64_toNat])
  simpa only [arrayFindFirst, L.capU64_toNat] using h

/-- Pure read-only forward constructive execution of `arrayFindFirst` given witness `k < L.cap`. -/
theorem array_findFirst_pure_constructive {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} (P : Nat → Prop) (s0 : SvmState)
    {k : Nat} (hk : k < L.cap) (hPk : P k)
    (hPred : ∀ i, i ≤ k → ∃ b, pred (UInt64.ofNat i) (L.elemPtr base i) s0 = .ok b s0 ∧
      (b = true ↔ P i)) :
    ∃ idx, arrayFindFirst L base pred s0 = .ok idx s0 ∧ idx.toNat ≤ k ∧ idx.toNat < L.cap ∧
      P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j := by
  suffices ∀ rem i, k - i = rem → i ≤ k → (∀ j, j < i → ¬ P j) →
      ∃ idx, arrayFindFirstFrom L base pred (UInt64.ofNat i) s0 = .ok idx s0 ∧
        idx.toNat ≤ k ∧ idx.toNat < L.cap ∧ P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j by
    have hZero : (0 : UInt64) = UInt64.ofNat 0 := rfl
    unfold arrayFindFirst
    rw [hZero]
    exact this k 0 (Nat.sub_zero _) (Nat.zero_le _) (fun j hj => by simp at hj)
  intro rem
  induction rem with
  | zero =>
    intro i hRem hle hPrev
    have hik : i = k := by omega
    subst hik
    have hiU : UInt64.ofNat i < L.capU64 :=
      u64_ofNat_lt_of_lt (by rw [L.capU64_toNat]; exact hk)
    obtain ⟨b, hP, hIff⟩ := hPred i (Nat.le_refl _)
    have hb : b = true := hIff.mpr hPk
    subst hb
    refine ⟨UInt64.ofNat i, ?_, ?_, ?_, ?_, ?_⟩
    · rw [arrayFindFirstFrom_lt L base pred _ hiU, bind_ok_iff]
      exact ⟨true, s0, by simpa [arrayElem_ofNat_eq hk] using hP, by simp⟩
    · rw [L.ofNat_toNat_of_lt hk]; exact Nat.le_refl _
    · rw [L.ofNat_toNat_of_lt hk]; exact hk
    · rwa [L.ofNat_toNat_of_lt hk]
    · rw [L.ofNat_toNat_of_lt hk]; exact hPrev
  | succ m ih =>
    intro i hRem hle hPrev
    have hik : i < k := by omega
    have hiN : i < L.cap := Nat.lt_trans hik hk
    have hiU : UInt64.ofNat i < L.capU64 :=
      u64_ofNat_lt_of_lt (by rw [L.capU64_toNat]; exact hiN)
    obtain ⟨b, hP, hIff⟩ := hPred i (Nat.le_of_lt hik)
    cases b with
    | true =>
      refine ⟨UInt64.ofNat i, ?_, ?_, ?_, ?_, ?_⟩
      · rw [arrayFindFirstFrom_lt L base pred _ hiU, bind_ok_iff]
        exact ⟨true, s0, by simpa [arrayElem_ofNat_eq hiN] using hP, by simp⟩
      · rw [L.ofNat_toNat_of_lt hiN]; exact Nat.le_of_lt hik
      · rw [L.ofNat_toNat_of_lt hiN]; exact hiN
      · rw [L.ofNat_toNat_of_lt hiN]; exact hIff.mp rfl
      · rw [L.ofNat_toNat_of_lt hiN]; exact hPrev
    | false =>
      have hnPi : ¬ P i := fun hp => Bool.false_ne_true (hIff.mpr hp)
      have hPrevNext : ∀ j, j < i + 1 → ¬ P j := fun j hj =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim (hPrev j) (fun hEq => hEq ▸ hnPi)
      obtain ⟨idx, hGo, hLe, hLt, hPi, hMin⟩ := ih (i + 1) (by omega) (by omega) hPrevNext
      refine ⟨idx, ?_, hLe, hLt, hPi, hMin⟩
      rw [arrayFindFirstFrom_lt L base pred _ hiU, bind_ok_iff]
      refine ⟨false, s0, by simpa [arrayElem_ofNat_eq hiN] using hP, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rwa [u64_ofNat_succ]

/-- `StructArrayLens` forward constructive execution of `arrayFindFirst` given witness `k < L.cap`. -/
theorem array_findFirst_constructive_lens {α : Type} {L : ArrayLayout}
    {readElem : SvmState → Ptr → α} (lens : StructArrayLens L readElem)
    {base : Ptr} (hv : L.Valid base) {pred : UInt64 → Ptr → SolanaM Bool}
    (P : Nat → α → Prop) (stepStack : Nat) (s0 : SvmState)
    {k : Nat} (hk : k < L.cap) (hPk : P k (readElem s0 (L.elemPtr base k)))
    (hPred : ∀ i st, i ≤ k → StackRoom st stepStack →
      ∃ b st', pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' ∧
        (b = true ↔ P i (readElem st (L.elemPtr base i))) ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack)
    (hRoom : StackRoom s0 ((k + 1) * stepStack)) :
    ∃ idx s', arrayFindFirst L base pred s0 = .ok idx s' ∧ idx.toNat ≤ k ∧ idx.toNat < L.cap ∧
      P idx.toNat (readElem s0 (L.elemPtr base idx.toNat)) ∧
      (∀ j, j < idx.toNat → ¬ P j (readElem s0 (L.elemPtr base j))) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' ((k + 1) * stepStack) :=
  array_findFirst_constructive (fun i => P i (readElem s0 (L.elemPtr base i)))
    stepStack s0 hk hPk
    (fun i st hik hMem hRm => by
      obtain ⟨b, st', hP, hIff, hM, hS⟩ := hPred i st hik hRm
      rw [lens.readElem_eq_of_memStackOr_empty hv (Nat.lt_of_le_of_lt hik hk) hMem] at hIff
      exact ⟨b, st', hP, hIff, hM, hS⟩)
    hRoom

theorem array_findFirstOrFail_spec {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} {err : UInt64} (P : Nat → Prop)
    {s0 s' : SvmState} {idx : UInt64}
    (hPred : ∀ i st b st', i < L.cap → MemStackOr s0 st (fun _ => False) →
      pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' →
      MemStackOr st st' (fun _ => False) ∧ (b = true ↔ P i))
    (hok : arrayFindFirstOrFail L base pred err s0 = .ok idx s') :
    MemStackOr s0 s' (fun _ => False) ∧ idx.toNat < L.cap ∧
    P idx.toNat ∧ ∀ j, j < idx.toNat → ¬ P j := by
  unfold arrayFindFirstOrFail at hok
  rw [bind_ok_iff] at hok
  rcases hok with ⟨r, s1, hFind, hTail⟩
  rw [bind_ok_iff] at hTail
  rcases hTail with ⟨_, s2, hReq, hRet⟩
  obtain ⟨hc, rfl⟩ := (require_ok_iff ..).mp hReq
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hRet
  obtain ⟨hMem, _, hHit, _⟩ := array_findFirst_spec P hPred hFind
  have hlt : idx.toNat < L.cap := by
    have := UInt64.lt_iff_toNat_lt.mp (by simpa using hc)
    rwa [L.capU64_toNat] at this
  exact ⟨hMem, hlt, hHit hlt⟩

theorem array_findFirstOrFail_constructive {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} {err : UInt64} (P : Nat → Prop)
    (stepStack : Nat) (s0 : SvmState) {k : Nat} (hk : k < L.cap) (hPk : P k)
    (hPred : ∀ i st, i ≤ k → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ b st', pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' ∧
        (b = true ↔ P i) ∧ MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack)
    (hRoom : StackRoom s0 ((k + 1) * stepStack)) :
    ∃ idx s', arrayFindFirstOrFail L base pred err s0 = .ok idx s' ∧
      idx.toNat ≤ k ∧ idx.toNat < L.cap ∧
      P idx.toNat ∧ (∀ j, j < idx.toNat → ¬ P j) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' ((k + 1) * stepStack) := by
  obtain ⟨idx, s', hFind, hLe, hLt, hP, hMin, hMem, hStk⟩ :=
    array_findFirst_constructive P stepStack s0 hk hPk hPred hRoom
  refine ⟨idx, s', ?_, hLe, hLt, hP, hMin, hMem, hStk⟩
  unfold arrayFindFirstOrFail
  rw [bind_ok_iff]
  refine ⟨idx, s', hFind, ?_⟩
  rw [bind_ok_iff]
  exact ⟨(), s', (require_ok_iff ..).mpr ⟨by simpa [UInt64.lt_iff_toNat_lt, L.capU64_toNat] using hLt, rfl⟩,
    by simp⟩

/-! #### 5.5 `arrayCount` & `arrayFold` Backward + Constructive Specs -/

theorem array_count_spec {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} (p : Nat → Bool) {s0 s' : SvmState} {cnt : UInt64}
    (hPred : ∀ i st b st', i < L.cap → MemStackOr s0 st (fun _ => False) →
      pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok b st' →
      MemStackOr st st' (fun _ => False) ∧ b = p i)
    (hok : arrayCount L base pred s0 = .ok cnt s') :
    MemStackOr s0 s' (fun _ => False) ∧ cnt.toNat = natCount p L.cap ∧
    cnt.toNat ≤ L.cap ∧ cnt = UInt64.ofNat (natCount p L.cap) := by
  have h := u64_count_spec (n := L.capU64)
    (go := fun i a => forLoop i L.capU64 (fun idx acc => do
      let ok ← pred idx (L.elemPtr base idx.toNat)
      if ok then pure (acc + 1) else pure acc) a)
    (pred := fun idx => pred idx (L.elemPtr base idx.toNat))
    (fun i a hi => forLoop_lt L.capU64 _ i a hi)
    (fun i a hni => forLoop_ge L.capU64 _ i a hni)
    p
    (fun i st b st' hi hMem hP => by
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      exact hPred i st b st' hi' hMem (by simpa [arrayElem_ofNat_eq hi'] using hP))
    hok
  simpa only [L.capU64_toNat] using h

theorem array_count_constructive {L : ArrayLayout} {base : Ptr}
    {pred : UInt64 → Ptr → SolanaM Bool} (p : Nat → Bool) (stepStack : Nat) (s0 : SvmState)
    (hPred : ∀ i st, i < L.cap → MemStackOr s0 st (fun _ => False) → StackRoom st stepStack →
      ∃ st', pred (UInt64.ofNat i) (L.elemPtr base i) st = .ok (p i) st' ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack)
    (hRoom : StackRoom s0 (L.cap * stepStack)) :
    ∃ cnt s', arrayCount L base pred s0 = .ok cnt s' ∧ cnt.toNat = natCount p L.cap ∧
      cnt.toNat ≤ L.cap ∧ cnt = UInt64.ofNat (natCount p L.cap) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (L.cap * stepStack) := by
  have h := u64_count_constructive (n := L.capU64)
    (go := fun i a => forLoop i L.capU64 (fun idx acc => do
      let ok ← pred idx (L.elemPtr base idx.toNat)
      if ok then pure (acc + 1) else pure acc) a)
    (pred := fun idx => pred idx (L.elemPtr base idx.toNat))
    (fun i a hi => forLoop_lt L.capU64 _ i a hi)
    (fun i a hni => forLoop_ge L.capU64 _ i a hni)
    p stepStack s0
    (fun i st hi hMem hRm => by
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      obtain ⟨st', hP, hM, hS⟩ := hPred i st hi' hMem hRm
      exact ⟨st', by simpa [arrayElem_ofNat_eq hi'] using hP, hM, hS⟩)
    (by rwa [L.capU64_toNat])
  simpa only [arrayCount, L.capU64_toNat] using h

theorem array_fold_inv_spec {β : Type} {L : ArrayLayout} {base : Ptr}
    {step : UInt64 → Ptr → β → SolanaM β}
    (Inv : Nat → β → Prop) (f : Nat → β → β) (init : β) {s0 s' : SvmState} {res : β}
    (hInit : Inv 0 init)
    (hStep : ∀ i a st a' st', i < L.cap → Inv i a → MemStackOr s0 st (fun _ => False) →
      step (UInt64.ofNat i) (L.elemPtr base i) a st = .ok a' st' →
      MemStackOr st st' (fun _ => False) ∧ a' = f i a ∧ Inv (i + 1) a')
    (hok : arrayFold L base step init s0 = .ok res s') :
    MemStackOr s0 s' (fun _ => False) ∧ res = natFold f L.cap init ∧ Inv L.cap res := by
  have h := u64_fold_inv_spec (n := L.capU64)
    (go := fun i a => forLoop i L.capU64 (fun idx acc => step idx (L.elemPtr base idx.toNat) acc) a)
    (body := fun idx acc => step idx (L.elemPtr base idx.toNat) acc)
    (fun i a hi => forLoop_lt L.capU64 _ i a hi)
    (fun i a hni => forLoop_ge L.capU64 _ i a hni)
    Inv f init hInit
    (fun i a st a' st' hi hI hMem hB => by
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      exact hStep i a st a' st' hi' hI hMem (by simpa [arrayElem_ofNat_eq hi'] using hB))
    hok
  simpa only [L.capU64_toNat] using h

theorem array_fold_spec {β : Type} {L : ArrayLayout} {base : Ptr}
    {step : UInt64 → Ptr → β → SolanaM β}
    (f : Nat → β → β) (init : β) {s0 s' : SvmState} {res : β}
    (hStep : ∀ i a st a' st', i < L.cap → MemStackOr s0 st (fun _ => False) →
      step (UInt64.ofNat i) (L.elemPtr base i) a st = .ok a' st' →
      MemStackOr st st' (fun _ => False) ∧ a' = f i a)
    (hok : arrayFold L base step init s0 = .ok res s') :
    MemStackOr s0 s' (fun _ => False) ∧ res = natFold f L.cap init :=
  let h := array_fold_inv_spec (fun _ _ => True) f init trivial
    (fun i a st a' st' hi _ hMem hB =>
      let ⟨hM, hE⟩ := hStep i a st a' st' hi hMem hB
      ⟨hM, hE, trivial⟩) hok
  ⟨h.1, h.2.1⟩

theorem array_fold_constructive {β : Type} {L : ArrayLayout} {base : Ptr}
    {step : UInt64 → Ptr → β → SolanaM β}
    (Inv : Nat → β → Prop) (f : Nat → β → β) (stepStack : Nat) (init : β) (s0 : SvmState)
    (hInit : Inv 0 init)
    (hRoom : StackRoom s0 (L.cap * stepStack))
    (hStep : ∀ i a st, i < L.cap → Inv i a → MemStackOr s0 st (fun _ => False) →
      StackRoom st stepStack →
      ∃ st', step (UInt64.ofNat i) (L.elemPtr base i) a st = .ok (f i a) st' ∧
        Inv (i + 1) (f i a) ∧ MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) :
    ∃ s', arrayFold L base step init s0 = .ok (natFold f L.cap init) s' ∧
      Inv L.cap (natFold f L.cap init) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (L.cap * stepStack) := by
  have h := u64_fold_constructive (n := L.capU64)
    (go := fun i a => forLoop i L.capU64 (fun idx acc => step idx (L.elemPtr base idx.toNat) acc) a)
    (body := fun idx acc => step idx (L.elemPtr base idx.toNat) acc)
    (fun i a hi => forLoop_lt L.capU64 _ i a hi)
    (fun i a hni => forLoop_ge L.capU64 _ i a hni)
    Inv f stepStack init s0 hInit
    (by rwa [L.capU64_toNat])
    (fun i a st hi hI hMem hRm => by
      have hi' : i < L.cap := by rwa [L.capU64_toNat] at hi
      obtain ⟨st', hB, hI1, hM1, hS1⟩ := hStep i a st hi' hI hMem hRm
      exact ⟨st', by simpa [arrayElem_ofNat_eq hi'] using hB, hI1, hM1, hS1⟩)
  simpa only [arrayFold, L.capU64_toNat] using h

theorem array_fold_spec_lens {α β : Type} {L : ArrayLayout} {readElem : SvmState → Ptr → α}
    (lens : StructArrayLens L readElem) {base : Ptr} (hv : L.Valid base)
    {step : UInt64 → Ptr → β → SolanaM β}
    (f : Nat → α → β → β) (init : β) {s0 s' : SvmState} {res : β}
    (hStep : ∀ i a st a' st', i < L.cap →
      step (UInt64.ofNat i) (L.elemPtr base i) a st = .ok a' st' →
      MemStackOr st st' (fun _ => False) ∧ a' = f i (readElem st (L.elemPtr base i)) a)
    (hok : arrayFold L base step init s0 = .ok res s') :
    MemStackOr s0 s' (fun _ => False) ∧
    res = natFold (fun i acc => f i (readElem s0 (L.elemPtr base i)) acc) L.cap init :=
  array_fold_spec (fun i acc => f i (readElem s0 (L.elemPtr base i)) acc) init
    (fun i a st a' st' hi hMem hB => by
      obtain ⟨hM1, hEq⟩ := hStep i a st a' st' hi hB
      rw [lens.readElem_eq_of_memStackOr_empty hv hi hMem] at hEq
      exact ⟨hM1, hEq⟩)
    hok

theorem array_fold_constructive_lens {α β : Type} {L : ArrayLayout}
    {readElem : SvmState → Ptr → α} (lens : StructArrayLens L readElem)
    {base : Ptr} (hv : L.Valid base) {step : UInt64 → Ptr → β → SolanaM β}
    (Inv : Nat → β → Prop) (f : Nat → α → β → β) (stepStack : Nat) (init : β) (s0 : SvmState)
    (hInit : Inv 0 init)
    (hRoom : StackRoom s0 (L.cap * stepStack))
    (hStep : ∀ i a st, i < L.cap → Inv i a → StackRoom st stepStack →
      ∃ st', step (UInt64.ofNat i) (L.elemPtr base i) a st =
          .ok (f i (readElem st (L.elemPtr base i)) a) st' ∧
        Inv (i + 1) (f i (readElem st (L.elemPtr base i)) a) ∧
        MemStackOr st st' (fun _ => False) ∧ StackStep st st' stepStack) :
    ∃ s', arrayFold L base step init s0 =
        .ok (natFold (fun i acc => f i (readElem s0 (L.elemPtr base i)) acc) L.cap init) s' ∧
      Inv L.cap (natFold (fun i acc => f i (readElem s0 (L.elemPtr base i)) acc) L.cap init) ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' (L.cap * stepStack) :=
  array_fold_constructive Inv (fun i acc => f i (readElem s0 (L.elemPtr base i)) acc)
    stepStack init s0 hInit hRoom
    (fun i a st hi hI hMem hRm => by
      obtain ⟨st', hB, hI1, hM1, hS1⟩ := hStep i a st hi hI hRm
      rw [lens.readElem_eq_of_memStackOr_empty hv hi hMem] at hB hI1
      exact ⟨st', hB, hI1, hM1, hS1⟩)

/-! ### 6. Tactic Front-End for First-Order Array Loops (`svm_array_loop_eqs`) -/

/-- Closes `hLt` (`i < n → ...`) and `hGe` (`¬ i < n → ...`) for first-order `UInt64` loops
    written with either `if i < n` or `if i >= n` branching. -/
macro "svm_array_loop_eqs " g:ident : tactic =>
  `(tactic| (intros
             conv => lhs; unfold $g:ident
             first
               | (simp [*, UInt64.not_le.mpr, UInt64.not_lt.mp]; done)
               | (simp [*, UInt64.not_le.mpr, UInt64.not_lt.mp, bind_assoc, pure_bind]; done)))

/-! ### 7. Benchmarks: 8-Element `svm_struct` Array (64B Header + 8 × 64B Elements, `< 2,500` hb) -/

namespace Bench

open Lean Elab Tactic in
local elab "check_array_budget " label:str limit:num proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ limit.getNat * 1000 then
    throwError "{label.getString} used {used / 1000} heartbeats (limit {limit.getNat})"
  logInfo m!"{label.getString}: {used / 1000} heartbeats"

svm_struct BookHdr where
  | magic       : u32    @ 0
  | flags       : u32    @ 4
  | admin       : pubkey @ 8
  | totalQty    : u64    @ 40
  | totalMargin : u64    @ 48
  | activeCount : u64    @ 56

svm_struct OrderSlot where
  | owner  : pubkey @ 0
  | qty    : u64    @ 32
  | margin : u64    @ 40
  | slotId : u64    @ 48
  | active : u8     @ 56
  | side   : u8     @ 57
  | pad    : u16    @ 58
  | tag    : u32    @ 60

def orderLayout : ArrayLayout where
  hdrSize := BookHdr.size.toNat
  stride  := OrderSlot.size.toNat
  cap     := 8
  hStride := by decide
  hTotal  := by decide

theorem orderSlot_lens : StructArrayLens orderLayout OrderSlot.read :=
  StructArrayLens.ofStruct orderLayout OrderSlot.size (by decide) (by decide) OrderSlot.read_congr

private def checkSlotTagValid (_idx p : Ptr) : SolanaM Unit := do
  let t ← OrderSlot.get_tag p
  SolanaM.require (t == 1) 7

private def matchOrderId (targetId : UInt64) (_idx p : Ptr) : SolanaM Bool := do
  let act ← OrderSlot.get_active p
  if act == 0 then
    pure false
  else
    let sid ← OrderSlot.get_slotId p
    pure (sid == targetId)

private def isSlotActive (_idx p : Ptr) : SolanaM Bool := do
  let act ← OrderSlot.get_active p
  pure (act == 1)

private def sumActiveMargin (_idx p acc : UInt64) : SolanaM UInt64 := do
  let act ← OrderSlot.get_active p
  if act == 1 then
    let m ← OrderSlot.get_margin p
    checkedAdd64 acc m
  else
    pure acc

private def findEmptyGe (base : Ptr) (idx : UInt64) : SolanaM UInt64 :=
  if h : idx >= 8 then pure 8
  else do
    let act ← OrderSlot.get_active (orderLayout.elemPtr base idx.toNat)
    if act == 0 then pure idx
    else findEmptyGe base (idx + 1)
termination_by 8 - idx.toNat
decreasing_by
  have hlt : idx < 8 := UInt64.not_le.mp h
  rw [idx_succ_toNat hlt]
  have hLt := UInt64.lt_iff_toNat_lt.mp hlt
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

private def writeSlotQtyMargin (base : Ptr) (i : Nat) (newQty newMargin : UInt64) :
    SolanaM Unit := do
  let lp := orderLayout.elemPtr base i
  OrderSlot.set_qty lp newQty
  OrderSlot.set_margin lp newMargin

private theorem orderLayout_elem_valid {base : Ptr} (hv : orderLayout.Valid base) {i : Nat}
    (hi : i < 8) : SpanValid (orderLayout.elemPtr base i) OrderSlot.size :=
  orderLayout.elemSpan_valid hv hi

private theorem checkSlotTagValid_ok_iff (p : Ptr) (s st' : SvmState) :
    checkSlotTagValid 0 p s = .ok () st' ↔
      st' = s ∧ (OrderSlot.read s p).tag = 1 := by
  unfold checkSlotTagValid
  rw [bind_ok_iff]
  constructor
  · rintro ⟨t, s1, hG, hR⟩
    obtain ⟨ht, rfl⟩ := (OrderSlot.get_tag_ok_iff p t s s1).mp hG
    obtain ⟨hEq, rfl⟩ := (require_ok_iff (t == 1) 7 () s1 st').mp hR
    exact ⟨rfl, ht ▸ beq_iff_eq.mp hEq⟩
  · rintro ⟨rfl, hTag⟩
    exact ⟨1, st', (OrderSlot.get_tag_ok_iff p 1 st' st').mpr ⟨hTag.symm, rfl⟩,
      (require_ok_iff (1 == (1 : UInt32)) 7 () st' st').mpr ⟨rfl, rfl⟩⟩

private theorem isSlotActive_ok_iff (p : Ptr) (s : SvmState) (b : Bool) (st' : SvmState) :
    isSlotActive 0 p s = .ok b st' ↔
      st' = s ∧ b = ((OrderSlot.read s p).active == 1) := by
  unfold isSlotActive
  rw [bind_ok_iff]
  constructor
  · rintro ⟨act, s1, hG, hP⟩
    obtain ⟨hAct, rfl⟩ := (OrderSlot.get_active_ok_iff p act s s1).mp hG
    obtain ⟨hb, rfl⟩ := (pure_ok_iff (act == 1) b s1 st').mp hP
    exact ⟨rfl, by rw [hb, hAct]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, st', (OrderSlot.get_active_ok_iff p _ st' st').mpr ⟨rfl, rfl⟩,
      (pure_ok_iff _ _ st' st').mpr ⟨rfl, rfl⟩⟩

private theorem matchOrderId_ok_iff (targetId p : Ptr) (s : SvmState) (b : Bool) (st' : SvmState) :
    matchOrderId targetId 0 p s = .ok b st' ↔
      st' = s ∧ (b = true ↔
        (OrderSlot.read s p).active ≠ 0 ∧ (OrderSlot.read s p).slotId = targetId) := by
  unfold matchOrderId
  rw [bind_ok_iff]
  by_cases hAct : (OrderSlot.read s p).active = 0
  · constructor
    · rintro ⟨act, s1, hG, hTail⟩
      obtain ⟨hA, hS1⟩ := (OrderSlot.get_active_ok_iff p act s s1).mp hG
      subst s1
      simp only [hA, beq_iff_eq, hAct, ↓reduceIte] at hTail
      obtain ⟨hb, hSt⟩ := (pure_ok_iff false b s st').mp hTail
      subst st'
      exact ⟨rfl, ⟨fun h => absurd (hb ▸ h) Bool.false_ne_true, fun ⟨hne, _⟩ => absurd hAct hne⟩⟩
    · rintro ⟨rfl, hIff⟩
      have hb : b = false := Bool.eq_false_iff.mpr fun ht => (hIff.mp ht).1 hAct
      subst hb
      refine ⟨0, st', (OrderSlot.get_active_ok_iff p 0 st' st').mpr ⟨hAct.symm, rfl⟩, ?_⟩
      simp only [beq_iff_eq, ↓reduceIte]
      exact (pure_ok_iff false false st' st').mpr ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨act, s1, hG, hTail⟩
      obtain ⟨hA, hS1⟩ := (OrderSlot.get_active_ok_iff p act s s1).mp hG
      subst s1
      simp only [hA, beq_iff_eq, hAct, ↓reduceIte] at hTail
      rw [bind_ok_iff] at hTail
      rcases hTail with ⟨sid, s2, hSid, hRet⟩
      obtain ⟨hS, hS2⟩ := (OrderSlot.get_slotId_ok_iff p sid s s2).mp hSid
      subst s2
      obtain ⟨hb, hSt⟩ := (pure_ok_iff (sid == targetId) b s st').mp hRet
      subst st'
      exact ⟨rfl, ⟨fun hEq => ⟨hAct, hS ▸ beq_iff_eq.mp (hb ▸ hEq)⟩,
        fun h => hb ▸ beq_iff_eq.mpr (hS.symm ▸ h.2)⟩⟩
    · rintro ⟨rfl, hIff⟩
      refine ⟨(OrderSlot.read st' p).active, st',
        (OrderSlot.get_active_ok_iff p _ st' st').mpr ⟨rfl, rfl⟩, ?_⟩
      simp only [beq_iff_eq, hAct, ↓reduceIte]
      rw [bind_ok_iff]
      refine ⟨(OrderSlot.read st' p).slotId, st',
        (OrderSlot.get_slotId_ok_iff p _ st' st').mpr ⟨rfl, rfl⟩, ?_⟩
      have hBool : ((OrderSlot.read st' p).slotId == targetId) = b := by
        cases b with
        | true => exact beq_iff_eq.mpr (hIff.mp rfl).2
        | false =>
          apply Bool.eq_false_iff.mpr
          intro hEq
          exact Bool.false_ne_true (hIff.mpr ⟨hAct, beq_iff_eq.mp hEq⟩)
      exact (pure_ok_iff _ b st' st').mpr ⟨hBool.symm, rfl⟩

private theorem sumActiveMargin_ok_iff (p acc r : UInt64) (s st' : SvmState) :
    sumActiveMargin 0 p acc s = .ok r st' ↔
      st' = s ∧
      r.toNat = acc.toNat +
        (if (OrderSlot.read s p).active == 1 then (OrderSlot.read s p).margin.toNat else 0) ∧
      acc.toNat +
        (if (OrderSlot.read s p).active == 1 then (OrderSlot.read s p).margin.toNat else 0) < 2 ^ 64 := by
  unfold sumActiveMargin
  rw [bind_ok_iff]
  by_cases hAct : (OrderSlot.read s p).active = 1
  · have hBeq : ((OrderSlot.read s p).active == 1) = true := beq_iff_eq.mpr hAct
    constructor
    · rintro ⟨act, s1, hG, hTail⟩
      obtain ⟨hA, hS1⟩ := (OrderSlot.get_active_ok_iff p act s s1).mp hG
      subst s1
      simp only [hA, hBeq, ↓reduceIte] at hTail
      rw [bind_ok_iff] at hTail
      rcases hTail with ⟨m, s2, hM, hAdd⟩
      obtain ⟨hm, hS2⟩ := (OrderSlot.get_margin_ok_iff p m s s2).mp hM
      subst s2
      obtain ⟨hLt, _, hNat, hSt⟩ := (checkedAdd64_ok_iff acc m r s st').mp hAdd
      subst st'
      exact ⟨rfl, by simp only [hBeq, ↓reduceIte, hm, hNat], by simpa only [hBeq, ↓reduceIte, hm] using hLt⟩
    · rintro ⟨rfl, hNat, hLt⟩
      simp only [hBeq, ↓reduceIte] at hNat hLt
      refine ⟨1, st', (OrderSlot.get_active_ok_iff p 1 st' st').mpr ⟨hAct.symm, rfl⟩, ?_⟩
      simp only [beq_iff_eq, ↓reduceIte]
      rw [bind_ok_iff]
      refine ⟨(OrderSlot.read st' p).margin, st',
        (OrderSlot.get_margin_ok_iff p _ st' st').mpr ⟨rfl, rfl⟩, ?_⟩
      have hr : r = acc + (OrderSlot.read st' p).margin :=
        UInt64.toNat_inj.mp (by rw [u64_add_toNat_noWrap hLt, hNat])
      rw [hr]
      exact checkedAdd64_succeeds acc _ st' hLt
  · have hBeq : ((OrderSlot.read s p).active == 1) = false :=
      Bool.eq_false_iff.mpr fun ht => hAct (beq_iff_eq.mp ht)
    constructor
    · rintro ⟨act, s1, hG, hTail⟩
      obtain ⟨hA, hS1⟩ := (OrderSlot.get_active_ok_iff p act s s1).mp hG
      subst s1
      simp only [hA, hBeq, Bool.false_eq_true, ↓reduceIte] at hTail
      obtain ⟨hr, hSt⟩ := (pure_ok_iff acc r s st').mp hTail
      subst st'
      exact ⟨rfl, by simp only [hBeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hr],
        by simp only [hBeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact acc.toNat_lt⟩
    · rintro ⟨rfl, hNat, _⟩
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hNat
      have hr : r = acc := UInt64.toNat_inj.mp hNat
      subst hr
      refine ⟨(OrderSlot.read st' p).active, st',
        (OrderSlot.get_active_ok_iff p _ st' st').mpr ⟨rfl, rfl⟩, ?_⟩
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      exact (pure_ok_iff r r st' st').mpr ⟨rfl, rfl⟩

private theorem writeSlot_frame (base : Ptr) (hv : orderLayout.Valid base) {i : Nat}
    (hi : i < 8) (newQty newMargin : UInt64) {s s' : SvmState}
    (h : writeSlotQtyMargin base i newQty newMargin s = .ok () s') :
    MemStackOr s s' (inSpan (orderLayout.elemPtr base i) orderLayout.strideU64) ∧
    OrderSlot.read s' (orderLayout.elemPtr base i) =
      { OrderSlot.read s (orderLayout.elemPtr base i) with qty := newQty, margin := newMargin } := by
  have hvI := orderLayout_elem_valid hv hi
  unfold writeSlotQtyMargin at h
  rw [bind_ok_iff] at h
  rcases h with ⟨_, s1, h1, h2⟩
  have hr1 := OrderSlot.set_qty_read (orderLayout.elemPtr base i) newQty hvI h1
  have hr2 := OrderSlot.set_margin_read (orderLayout.elemPtr base i) newMargin hvI h2
  have hm1 := OrderSlot.set_qty_memStackOr_struct (orderLayout.elemPtr base i) newQty s s1 hvI h1
  have hm2 := OrderSlot.set_margin_memStackOr_struct (orderLayout.elemPtr base i) newMargin s1 s' hvI h2
  exact ⟨hm1.trans_same hm2, by rw [hr2, hr1]⟩

private theorem bench_write_preserves_other_and_hdr (base : Ptr) (hv : orderLayout.Valid base)
    {i : Nat} (hi : i < 8) (newQty newMargin : UInt64) {s s' : SvmState}
    (h : writeSlotQtyMargin base i newQty newMargin s = .ok () s') :
    OrderSlot.read s' (orderLayout.elemPtr base i) =
      { OrderSlot.read s (orderLayout.elemPtr base i) with qty := newQty, margin := newMargin } ∧
    (∀ j : Nat, j < 8 → j ≠ i →
      OrderSlot.read s' (orderLayout.elemPtr base j) =
        OrderSlot.read s (orderLayout.elemPtr base j)) ∧
    BookHdr.read s' base = BookHdr.read s base := by
  check_array_budget "8x64B elem write + all-other-elem & header preservation" 2500
    obtain ⟨hMem, hRead⟩ := writeSlot_frame base hv hi newQty newMargin h
    exact ⟨hRead,
      fun j hj hne => orderSlot_lens.readElem_eq_of_other_elem_write hv hi hj hne.symm hMem,
      BookHdr.read_eq_of_mem_agree (orderLayout.hdrSpan_valid hv)
        (elem_memStackOr_preserves_hdr hv hi hMem)⟩

private theorem bench_forAll_backward (base : Ptr) (hv : orderLayout.Valid base)
    {s0 s' : SvmState} (h : arrayForAll orderLayout base checkSlotTagValid s0 = .ok () s') :
    MemStackOr s0 s' (fun _ => False) ∧
    ∀ i, i < 8 → (OrderSlot.read s0 (orderLayout.elemPtr base i)).tag = 1 := by
  check_array_budget "8x64B arrayForAll backward" 2500
    exact array_forAll_spec_lens orderSlot_lens hv (fun _ slot => slot.tag = 1)
      (fun i st st' _ hB => by
        obtain ⟨rfl, hTag⟩ := (checkSlotTagValid_ok_iff _ st st').mp hB
        exact ⟨MemStackOr.refl _ _, hTag⟩)
      h

private theorem bench_forAll_constructive (base : Ptr) (hv : orderLayout.Valid base) (s0 : SvmState)
    (hAll : ∀ i, i < 8 → (OrderSlot.read s0 (orderLayout.elemPtr base i)).tag = 1)
    (hRm : StackRoom s0 0) :
    ∃ s', arrayForAll orderLayout base checkSlotTagValid s0 = .ok () s' ∧
      MemStackOr s0 s' (fun _ => False) ∧ StackStep s0 s' 0 := by
  check_array_budget "8x64B arrayForAll constructive" 2500
    exact array_forAll_constructive_lens orderSlot_lens hv
      (fun _ slot => slot.tag = 1) 0 s0 hAll hRm
      (fun i st _ hTag _ => ⟨st, (checkSlotTagValid_ok_iff _ st st).mpr ⟨rfl, hTag⟩,
        MemStackOr.refl _ _, StackStep.refl _ 0⟩)

private theorem bench_findFirst_backward (base targetId : Ptr) (hv : orderLayout.Valid base)
    {s0 s' : SvmState} {idx : UInt64}
    (h : arrayFindFirst orderLayout base (matchOrderId targetId) s0 = .ok idx s') :
    MemStackOr s0 s' (fun _ => False) ∧ idx.toNat ≤ 8 ∧
    (idx.toNat < 8 →
      ((OrderSlot.read s0 (orderLayout.elemPtr base idx.toNat)).active ≠ 0 ∧
       (OrderSlot.read s0 (orderLayout.elemPtr base idx.toNat)).slotId = targetId) ∧
      ∀ j, j < idx.toNat →
        ¬ ((OrderSlot.read s0 (orderLayout.elemPtr base j)).active ≠ 0 ∧
           (OrderSlot.read s0 (orderLayout.elemPtr base j)).slotId = targetId)) ∧
    (idx = 8 → ∀ j, j < 8 →
      ¬ ((OrderSlot.read s0 (orderLayout.elemPtr base j)).active ≠ 0 ∧
         (OrderSlot.read s0 (orderLayout.elemPtr base j)).slotId = targetId)) := by
  check_array_budget "8x64B arrayFindFirst backward" 2500
    exact array_findFirst_spec_lens orderSlot_lens hv
      (fun _ slot => slot.active ≠ 0 ∧ slot.slotId = targetId)
      (fun i st b st' _ hP => by
        obtain ⟨rfl, hIff⟩ := (matchOrderId_ok_iff targetId _ st b st').mp hP
        exact ⟨MemStackOr.refl _ _, hIff⟩)
      h

private theorem bench_findFirst_constructive (base targetId : Ptr) (hv : orderLayout.Valid base)
    (s0 : SvmState) {k : Nat} (hk : k < 8)
    (hAct : (OrderSlot.read s0 (orderLayout.elemPtr base k)).active ≠ 0)
    (hId : (OrderSlot.read s0 (orderLayout.elemPtr base k)).slotId = targetId)
    (hRm : StackRoom s0 0) :
    ∃ idx s', arrayFindFirst orderLayout base (matchOrderId targetId) s0 = .ok idx s' ∧
      idx.toNat ≤ k ∧ idx.toNat < 8 ∧
      (OrderSlot.read s0 (orderLayout.elemPtr base idx.toNat)).active ≠ 0 ∧
      (OrderSlot.read s0 (orderLayout.elemPtr base idx.toNat)).slotId = targetId ∧
      (∀ j, j < idx.toNat →
        ¬ ((OrderSlot.read s0 (orderLayout.elemPtr base j)).active ≠ 0 ∧
           (OrderSlot.read s0 (orderLayout.elemPtr base j)).slotId = targetId)) ∧
      MemStackOr s0 s' (fun _ => False) := by
  check_array_budget "8x64B arrayFindFirst constructive" 2500
    obtain ⟨idx, s', hOk, hLe, hLt, ⟨hA, hI⟩, hMin, hMem, _⟩ :=
      array_findFirst_constructive_lens orderSlot_lens hv
        (pred := matchOrderId targetId)
        (fun _ slot => slot.active ≠ 0 ∧ slot.slotId = targetId) 0 s0 hk ⟨hAct, hId⟩
        (fun i st _ _ =>
          let cond :=
            decide ((OrderSlot.read st (orderLayout.elemPtr base i)).active ≠ 0 ∧
              (OrderSlot.read st (orderLayout.elemPtr base i)).slotId = targetId)
          ⟨cond, st, (matchOrderId_ok_iff targetId (orderLayout.elemPtr base i) st cond st).mpr
            ⟨rfl, by rw [decide_eq_true_iff]⟩,
            by rw [decide_eq_true_iff], MemStackOr.refl _ _, StackStep.refl _ 0⟩)
        hRm
    exact ⟨idx, s', hOk, hLe, hLt, hA, hI, hMin, hMem⟩

private theorem bench_count_backward (base : Ptr) (hv : orderLayout.Valid base)
    {s0 s' : SvmState} {cnt : UInt64}
    (h : arrayCount orderLayout base isSlotActive s0 = .ok cnt s') :
    MemStackOr s0 s' (fun _ => False) ∧
    cnt.toNat = natCount (fun j => (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1) 8 ∧
    cnt.toNat ≤ 8 := by
  check_array_budget "8x64B arrayCount backward" 2500
    obtain ⟨hMem, hCnt, hLe, _⟩ := array_count_spec
      (fun j => (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1)
      (fun i st b st' hi hMem hP => by
        obtain ⟨rfl, rfl⟩ := (isSlotActive_ok_iff _ st b st').mp hP
        rw [orderSlot_lens.readElem_eq_of_memStackOr_empty hv hi hMem]
        exact ⟨MemStackOr.refl _ _, rfl⟩)
      h
    exact ⟨hMem, hCnt, hLe⟩

private theorem bench_count_constructive (base : Ptr) (hv : orderLayout.Valid base)
    (s0 : SvmState) (hRm : StackRoom s0 0) :
    ∃ cnt s', arrayCount orderLayout base isSlotActive s0 = .ok cnt s' ∧
      cnt.toNat = natCount (fun j => (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1) 8 ∧
      MemStackOr s0 s' (fun _ => False) := by
  check_array_budget "8x64B arrayCount constructive" 2500
    obtain ⟨cnt, s', hOk, hCnt, _, _, hMem, _⟩ := array_count_constructive
      (L := orderLayout) (base := base) (pred := isSlotActive)
      (fun j => (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1) 0 s0
      (fun i st hi hMem _ => by
        refine ⟨st, (isSlotActive_ok_iff _ st _ st).mpr ⟨rfl, ?_⟩,
          MemStackOr.refl _ _, StackStep.refl _ 0⟩
        rw [orderSlot_lens.readElem_eq_of_memStackOr_empty hv hi hMem])
      hRm
    exact ⟨cnt, s', hOk, hCnt, hMem⟩

private theorem bench_fold_backward (base : Ptr) (hv : orderLayout.Valid base)
    {s0 s' : SvmState} {tot : UInt64}
    (h : arrayFold orderLayout base sumActiveMargin 0 s0 = .ok tot s') :
    MemStackOr s0 s' (fun _ => False) ∧
    tot.toNat = natSum (fun j =>
      if (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1
      then (OrderSlot.read s0 (orderLayout.elemPtr base j)).margin.toNat else 0) 8 := by
  check_array_budget "8x64B arrayFold sum backward" 2500
    let g := fun j =>
      if (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1
      then (OrderSlot.read s0 (orderLayout.elemPtr base j)).margin.toNat else 0
    have hInv := array_fold_inv_spec (L := orderLayout) (base := base) (step := sumActiveMargin)
      (fun k a => a.toNat = natSum g k) (fun i a => a + UInt64.ofNat (g i)) 0 rfl
      (fun i a st a' st' hi hAcc hMem hS => by
        obtain ⟨rfl, hNat, _⟩ := (sumActiveMargin_ok_iff _ a a' st st').mp hS
        rw [orderSlot_lens.readElem_eq_of_memStackOr_empty hv hi hMem] at hNat
        have hNoOv : a.toNat + g i < 2 ^ 64 := by
          have := a'.toNat_lt
          dsimp [g]
          omega
        have hGLt : g i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hNoOv
        have hGU : (UInt64.ofNat (g i)).toNat = g i := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hGLt]
        have hEqA : a' = a + UInt64.ofNat (g i) := UInt64.toNat_inj.mp (by
          rw [u64_add_toNat_noWrap (by rw [hGU]; exact hNoOv), hGU, hNat])
        refine ⟨MemStackOr.refl _ _, hEqA, ?_⟩
        rw [hEqA, natSum_succ, u64_add_toNat_noWrap (by rw [hGU]; exact hNoOv), hGU, hAcc])
      h
    exact ⟨hInv.1, hInv.2.2⟩

private theorem bench_fold_constructive (base : Ptr) (hv : orderLayout.Valid base) (s0 : SvmState)
    (hFit : natSum (fun j =>
      if (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1
      then (OrderSlot.read s0 (orderLayout.elemPtr base j)).margin.toNat else 0) 8 < 2 ^ 64)
    (hRm : StackRoom s0 0) :
    ∃ tot s', arrayFold orderLayout base sumActiveMargin 0 s0 = .ok tot s' ∧
      tot.toNat = natSum (fun j =>
        if (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1
        then (OrderSlot.read s0 (orderLayout.elemPtr base j)).margin.toNat else 0) 8 ∧
      MemStackOr s0 s' (fun _ => False) := by
  check_array_budget "8x64B arrayFold sum constructive" 2500
    let g := fun j =>
      if (OrderSlot.read s0 (orderLayout.elemPtr base j)).active == 1
      then (OrderSlot.read s0 (orderLayout.elemPtr base j)).margin.toNat else 0
    have hFwd := array_fold_constructive (L := orderLayout) (base := base) (step := sumActiveMargin)
      (fun k a => a.toNat = natSum g k) (fun i a => a + UInt64.ofNat (g i)) 0 0 s0 rfl hRm
      (fun i a st hi hAcc hMem _ => by
        have hi8 : i < 8 := hi
        have hSumLe : natSum g (i + 1) ≤ natSum g 8 := natSum_mono_prefix g (by omega)
        rw [natSum_succ] at hSumLe
        have hNoOv : a.toNat + g i < 2 ^ 64 := by rw [hAcc]; exact Nat.lt_of_le_of_lt hSumLe hFit
        have hGU : (UInt64.ofNat (g i)).toNat = g i := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hNoOv)]
        refine ⟨st, (sumActiveMargin_ok_iff _ a _ st st).mpr ⟨rfl, ?_, ?_⟩, ?_,
          MemStackOr.refl _ _, StackStep.refl _ 0⟩
        · rw [orderSlot_lens.readElem_eq_of_memStackOr_empty hv hi hMem]
          rw [u64_add_toNat_noWrap (by rw [hGU]; exact hNoOv), hGU]
        · rw [orderSlot_lens.readElem_eq_of_memStackOr_empty hv hi hMem]; exact hNoOv
        · rw [natSum_succ, u64_add_toNat_noWrap (by rw [hGU]; exact hNoOv), hGU, hAcc])
    rcases hFwd with ⟨s', hOk, hTot, hMem, _⟩
    exact ⟨_, s', hOk, hTot, hMem⟩

private theorem findEmptyGe_lt (base : Ptr) : ∀ i, i < (8 : UInt64) →
    findEmptyGe base i =
      (OrderSlot.get_active (orderLayout.elemPtr base i.toNat) >>= fun act =>
        pure (act == 0)) >>= fun ok => if ok then pure i else findEmptyGe base (i + 1) := by
  svm_array_loop_eqs findEmptyGe

private theorem findEmptyGe_ge (base : Ptr) : ∀ i, ¬ i < (8 : UInt64) →
    findEmptyGe base i = pure 8 := by
  svm_array_loop_eqs findEmptyGe

private theorem bench_firstOrder_loop (base : Ptr) (hv : orderLayout.Valid base)
    {s0 s' : SvmState} {idx : UInt64}
    (h : findEmptyGe base 0 s0 = .ok idx s') :
    MemStackOr s0 s' (fun _ => False) ∧ idx.toNat ≤ 8 ∧
    (idx.toNat < 8 →
      (OrderSlot.read s0 (orderLayout.elemPtr base idx.toNat)).active = 0 ∧
      ∀ j, j < idx.toNat → (OrderSlot.read s0 (orderLayout.elemPtr base j)).active ≠ 0) := by
  check_array_budget "8x64B first-order if>=8 findFirst loop" 2500
    obtain ⟨hMem, hLe, hHit, _⟩ := u64_findFirst_pred_spec (findEmptyGe_lt base) (findEmptyGe_ge base)
      (fun i => (OrderSlot.read s0 (orderLayout.elemPtr base i)).active = 0)
      (fun i st b st' hi hM hP => by
        rw [bind_ok_iff] at hP
        rcases hP with ⟨act, s1, hG, hPure⟩
        obtain ⟨rfl, rfl⟩ := (OrderSlot.get_active_ok_iff _ act st s1).mp hG
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ b s1 st').mp hPure
        have hi8 : i < 8 := by simpa using hi
        rw [orderLayout.ofNat_toNat_of_lt hi8, orderSlot_lens.readElem_eq_of_memStackOr_empty hv hi8 hM]
        exact ⟨MemStackOr.refl _ _, beq_iff_eq⟩)
      h
    exact ⟨hMem, hLe, hHit⟩

/-- Combined end-to-end 8-element benchmark (write preserving all 7 other elements + header,
    `forAll` backward & constructive, `findFirst` backward & constructive) inline `< 2,500` hb. -/
private theorem bench_combined_8x64B (base targetId newQty newMargin : UInt64)
    (hv : orderLayout.Valid base) {i k : Nat} (hi : i < 8) (hk : k < 8)
    {s0 s1 s2 s3 : SvmState} {found : UInt64}
    (hWrite : writeSlotQtyMargin base i newQty newMargin s0 = .ok () s1)
    (hTags : arrayForAll orderLayout base checkSlotTagValid s1 = .ok () s2)
    (hFind : arrayFindFirst orderLayout base (matchOrderId targetId) s1 = .ok found s3)
    (hHitAct : (OrderSlot.read s1 (orderLayout.elemPtr base k)).active ≠ 0)
    (hHitId : (OrderSlot.read s1 (orderLayout.elemPtr base k)).slotId = targetId)
    (hRm : StackRoom s1 0) :
    (∀ j : Nat, j < 8 → j ≠ i →
      OrderSlot.read s1 (orderLayout.elemPtr base j) =
        OrderSlot.read s0 (orderLayout.elemPtr base j)) ∧
    BookHdr.read s1 base = BookHdr.read s0 base ∧
    (∀ j, j < 8 → (OrderSlot.read s1 (orderLayout.elemPtr base j)).tag = 1) ∧
    (found.toNat < 8 →
      (OrderSlot.read s1 (orderLayout.elemPtr base found.toNat)).active ≠ 0 ∧
      (OrderSlot.read s1 (orderLayout.elemPtr base found.toNat)).slotId = targetId) ∧
    (∃ s2', arrayForAll orderLayout base checkSlotTagValid s1 = .ok () s2' ∧
      MemStackOr s1 s2' (fun _ => False)) ∧
    (∃ idx s3', arrayFindFirst orderLayout base (matchOrderId targetId) s1 = .ok idx s3' ∧
      idx.toNat ≤ k ∧ (OrderSlot.read s1 (orderLayout.elemPtr base idx.toNat)).slotId = targetId) := by
  check_array_budget "combined 8x64B write+forAll+findFirst (backward+constructive)" 2500
    obtain ⟨hMemW, _⟩ := writeSlot_frame base hv hi newQty newMargin hWrite
    obtain ⟨_, hTagsB⟩ := array_forAll_spec_lens orderSlot_lens hv (check := checkSlotTagValid)
      (fun _ slot => slot.tag = 1)
      (fun _ st st' _ hB => by
        obtain ⟨rfl, hT⟩ := (checkSlotTagValid_ok_iff _ st st').mp hB
        exact ⟨MemStackOr.refl _ _, hT⟩)
      hTags
    obtain ⟨s2', hTagsF, hMemF, _⟩ := array_forAll_constructive_lens orderSlot_lens hv
      (check := checkSlotTagValid) (fun _ slot => slot.tag = 1) 0 s1 hTagsB hRm
      (fun j st _ hTag _ => ⟨st, (checkSlotTagValid_ok_iff _ st st).mpr ⟨rfl, hTag⟩,
        MemStackOr.refl _ _, StackStep.refl _ 0⟩)
    obtain ⟨_, _, hFindB, _⟩ := array_findFirst_spec_lens orderSlot_lens hv
      (pred := matchOrderId targetId) (fun _ slot => slot.active ≠ 0 ∧ slot.slotId = targetId)
      (fun _ st b st' _ hP => by
        obtain ⟨rfl, hIff⟩ := (matchOrderId_ok_iff targetId _ st b st').mp hP
        exact ⟨MemStackOr.refl _ _, hIff⟩)
      hFind
    obtain ⟨idx, s3', hFindF, hLe, _, ⟨_, hId⟩, _, _, _⟩ :=
      array_findFirst_constructive_lens orderSlot_lens hv
        (pred := matchOrderId targetId)
        (fun _ slot => slot.active ≠ 0 ∧ slot.slotId = targetId) 0 s1 hk ⟨hHitAct, hHitId⟩
        (fun j st _ _ =>
          let cond :=
            decide ((OrderSlot.read st (orderLayout.elemPtr base j)).active ≠ 0 ∧
              (OrderSlot.read st (orderLayout.elemPtr base j)).slotId = targetId)
          ⟨cond, st, (matchOrderId_ok_iff targetId (orderLayout.elemPtr base j) st cond st).mpr
            ⟨rfl, by rw [decide_eq_true_iff]⟩,
            by rw [decide_eq_true_iff], MemStackOr.refl _ _, StackStep.refl _ 0⟩)
        hRm
    exact ⟨fun j hj hne => orderSlot_lens.readElem_eq_of_other_elem_write hv hi hj hne.symm hMemW,
      BookHdr.read_eq_of_mem_agree (orderLayout.hdrSpan_valid hv)
        (elem_memStackOr_preserves_hdr hv hi hMemW),
      hTagsB, fun hlt => (hFindB hlt).1, ⟨s2', hTagsF, hMemF⟩, ⟨idx, s3', hFindF, hLe, hId⟩⟩

end Bench

end LeanSVM.Verify.TypedArrayAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.TypedArrayAuto."

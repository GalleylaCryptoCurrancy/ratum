/-
  LeanSVM.Verify.TypedArrayExt
  Extended Typed Array Verification & Zero-Wipe Initialization Kit (Gaps 4.2, 4.3, 7):
    1. In-place single-field slot mutation (`updateSlotField`, `updateSlotFieldU8/16/32/64`,
       `addSlotFieldU64`, `subSlotFieldU64`, `copySlotFieldPubkey`):
       - `slotFieldWrite_preserves_other_slot` / `slotFieldWrite_preserves_other_slots`
       - `slotFieldWrite_preserves_other_fields` + `readU8/16/32/64/Pubkey` disjoint-field lemmas
       - `slotFieldWrite_preserves_outside` / `slotFieldWrite_memStackOr_array`
       - `arrayView_after_slotFieldWrite` / `arraySnapshot_after_slotFieldWrite`
    2. True early-exit `findFirstSlotEarly` (Gap 4.3):
       - Zero-overhead recursive `findFirstSlotEarly` returning `i` on first match or `count`
       - `findFirstSlotEarly_pureM`, `_memStackOr`, `_cpiPres`, `_metaPres`, `_spec`
    3. Zero-wipe / `zeroWords` verification bridge (Gap 7):
       - `@[inline] zeroWordsRun` wrapping `CPI.zeroWords base 0 nWords`
       - `zeroWords_metaPres`, `zeroWords_cpiPres`, `zeroWords_structMemWrites`, `zeroWords_spec`
       - `zeroInit_all_zero_fields` / `zeroInit_all_zero_fields_div8` for any `svm_struct` with
         `size % 8 = 0`.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.TypedArray
import LeanSVM.Verify.TypedStruct

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. In-Place Single-Field Slot Mutation (Gap 4.2) -/

/-- Execute a single-field mutation `op` on slot `idx` of a zero-header fixed-stride array. -/
@[inline] def updateSlotField {α : Type} (base idx stride : UInt64)
    (op : Ptr → SolanaM α) : SolanaM α :=
  op (slotAddr base idx stride)

/-- Store a `UInt8` at field offset `off` inside slot `idx`. -/
@[inline] def updateSlotFieldU8 (base idx stride off : UInt64) (v : UInt8) : SolanaM Unit :=
  storeU8 (slotAddr base idx stride) off v

/-- Store a `UInt16` at field offset `off` inside slot `idx`. -/
@[inline] def updateSlotFieldU16 (base idx stride off : UInt64) (v : UInt16) : SolanaM Unit :=
  storeU16 (slotAddr base idx stride) off v

/-- Store a `UInt32` at field offset `off` inside slot `idx`. -/
@[inline] def updateSlotFieldU32 (base idx stride off : UInt64) (v : UInt32) : SolanaM Unit :=
  storeU32 (slotAddr base idx stride) off v

/-- Store a `UInt64` at field offset `off` inside slot `idx`. -/
@[inline] def updateSlotFieldU64 (base idx stride off v : UInt64) : SolanaM Unit :=
  storeU64 (slotAddr base idx stride) off v

/-- Checked in-place addition on a `UInt64` field at `off` inside slot `idx`. -/
@[inline] def addSlotFieldU64 (base idx stride off delta : UInt64) : SolanaM UInt64 :=
  addU64At (slotAddr base idx stride) off delta

/-- Checked in-place subtraction on a `UInt64` field at `off` inside slot `idx`. -/
@[inline] def subSlotFieldU64 (base idx stride off delta : UInt64)
    (err : UInt64 := Err.arithmeticOverflow) : SolanaM UInt64 :=
  subU64At (slotAddr base idx stride) off delta err

/-- Copy a 32-byte `Pubkey` from `src` into field offset `off` inside slot `idx`. -/
@[inline] def copySlotFieldPubkey (base idx stride off src : UInt64) : SolanaM Unit :=
  pubkeyCopy (slotAddr base idx stride + off) src

private theorem u64_ofNat_toNat_lt_ext {i : Nat} {count : UInt64} (hi : i < count.toNat) :
    (UInt64.ofNat i).toNat < count.toNat := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi count.toNat_lt)]
  exact hi

private theorem u64_ofNat_ne_of_lt_ext {i j : Nat} {count : UInt64}
    (hi : i < count.toNat) (hj : j < count.toNat) (hne : j ≠ i) :
    UInt64.ofNat i ≠ UInt64.ofNat j := by
  intro hEq
  have h1 : (UInt64.ofNat i).toNat = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi count.toNat_lt)]
  have h2 : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj count.toNat_lt)]
  have := congrArg UInt64.toNat hEq
  omega

/-- Lift a single-field `StructMemWrites` on slot `i` to `MemStackOr` over slot `i`'s `stride`-byte span. -/
theorem slotFieldWrite_to_slotMemStackOr {base stride count i fOff fLen : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    MemStackOr s1 s2 (inSpan (slotAddr base i stride) stride) :=
  MemStackOr.weaken
    (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact (hf.slotAddr_spanValid hi).inSpan_sub hFit hx)
    hW

/-- Lift a single-field `StructMemWrites` on slot `i` to `MemStackOr` over the entire array `[base, base + count * stride)`. -/
theorem slotFieldWrite_memStackOr_array {base stride count i fOff fLen : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    MemStackOr s1 s2 (inSpan base (count * stride)) :=
  slotMemStackOr_weaken_array hf hi (slotFieldWrite_to_slotMemStackOr hf hi hFit hW)

/-- Writing one field inside slot `i < count` leaves a specific slot `j ≠ i` (`j < count`) byte-for-byte unchanged. -/
theorem slotFieldWrite_preserves_other_slot {base stride count i j fOff fLen : UInt64}
    (hf : ArraySlotFrame base 0 stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    AccMemUnchanged s1 s2 (slotAddr base j stride) stride :=
  slotMemStackOr_preserves_other_slot hf hi hj hne (slotFieldWrite_to_slotMemStackOr hf hi hFit hW)

/-- Writing one field inside slot `i < count` leaves EVERY other slot `j ≠ i` (`j < count`) byte-for-byte unchanged. -/
theorem slotFieldWrite_preserves_other_slots {base stride count i fOff fLen : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    ∀ j : UInt64, j.toNat < count.toNat → j ≠ i →
      AccMemUnchanged s1 s2 (slotAddr base j stride) stride :=
  fun _ hj hne => slotFieldWrite_preserves_other_slot hf hi hj hne.symm hFit hW

/-- Writing one field inside slot `i` leaves every disjoint field `⟨rOff, rLen⟩` inside slot `i` unchanged. -/
theorem slotFieldWrite_preserves_other_fields {base stride count i fOff fLen rOff rLen : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFitW : fOff.toNat + fLen.toNat ≤ stride.toNat)
    (hFitR : rOff.toNat + rLen.toNat ≤ stride.toNat)
    (hDisj : FieldSpan.disjoint ⟨rOff, rLen⟩ ⟨fOff, fLen⟩ = true)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    AccMemUnchanged s1 s2 (slotAddr base i stride + rOff) rLen := by
  have hd : ∀ g ∈ ([⟨fOff, fLen⟩] : List FieldSpan),
      rOff.toNat + rLen.toNat ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ rOff.toNat := by
    intro g hg; cases List.mem_singleton.mp hg
    unfold FieldSpan.disjoint at hDisj
    rwa [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hDisj
  have hFitA : ∀ g ∈ ([⟨fOff, fLen⟩] : List FieldSpan), g.off.toNat + g.size.toNat ≤ stride.toNat :=
    fun _ hg => by cases List.mem_singleton.mp hg; exact hFitW
  exact memEqRange_symm (StructMemWrites.memEqRange_of_disj hW (hf.slotAddr_spanValid hi) hFitR hFitA hd)

theorem slotFieldWrite_preserves_field_readU8 {base stride count i fOff fLen rOff : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFitW : fOff.toNat + fLen.toNat ≤ stride.toNat)
    (hFitR : rOff.toNat + 1 ≤ stride.toNat)
    (hDisj : FieldSpan.disjoint ⟨rOff, 1⟩ ⟨fOff, fLen⟩ = true)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    s2.readU8 (slotAddr base i stride + rOff) = s1.readU8 (slotAddr base i stride + rOff) :=
  readU8_after_write hW (hf.slotAddr_spanValid hi) hFitR hFitW hDisj

theorem slotFieldWrite_preserves_field_readU16 {base stride count i fOff fLen rOff : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFitW : fOff.toNat + fLen.toNat ≤ stride.toNat)
    (hFitR : rOff.toNat + 2 ≤ stride.toNat)
    (hDisj : FieldSpan.disjoint ⟨rOff, 2⟩ ⟨fOff, fLen⟩ = true)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    s2.readU16 (slotAddr base i stride + rOff) = s1.readU16 (slotAddr base i stride + rOff) :=
  readU16_after_write hW (hf.slotAddr_spanValid hi) hFitR hFitW hDisj

theorem slotFieldWrite_preserves_field_readU32 {base stride count i fOff fLen rOff : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFitW : fOff.toNat + fLen.toNat ≤ stride.toNat)
    (hFitR : rOff.toNat + 4 ≤ stride.toNat)
    (hDisj : FieldSpan.disjoint ⟨rOff, 4⟩ ⟨fOff, fLen⟩ = true)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    s2.readU32 (slotAddr base i stride + rOff) = s1.readU32 (slotAddr base i stride + rOff) :=
  readU32_after_write hW (hf.slotAddr_spanValid hi) hFitR hFitW hDisj

theorem slotFieldWrite_preserves_field_readU64 {base stride count i fOff fLen rOff : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFitW : fOff.toNat + fLen.toNat ≤ stride.toNat)
    (hFitR : rOff.toNat + 8 ≤ stride.toNat)
    (hDisj : FieldSpan.disjoint ⟨rOff, 8⟩ ⟨fOff, fLen⟩ = true)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    s2.readU64 (slotAddr base i stride + rOff) = s1.readU64 (slotAddr base i stride + rOff) :=
  readU64_after_write hW (hf.slotAddr_spanValid hi) hFitR hFitW hDisj

theorem slotFieldWrite_preserves_field_readPubkey {base stride count i fOff fLen rOff : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFitW : fOff.toNat + fLen.toNat ≤ stride.toNat)
    (hFitR : rOff.toNat + 32 ≤ stride.toNat)
    (hDisj : FieldSpan.disjoint ⟨rOff, 32⟩ ⟨fOff, fLen⟩ = true)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    readPubkey s2 (slotAddr base i stride + rOff) = readPubkey s1 (slotAddr base i stride + rOff) :=
  readPubkey_after_write hW (hf.slotAddr_spanValid hi) hFitR hFitW hDisj

/-- Writing one field inside slot `i` leaves all account memory outside `[base, base + count * stride)` untouched. -/
theorem slotFieldWrite_preserves_outside {base stride count i fOff fLen : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan base (count * stride) x →
      s2.mem x = s1.mem x := by
  intro x hAcc hNot
  exact (slotFieldWrite_memStackOr_array hf hi hFit hW) x
    (fun hor => hor.elim (fun hSt => by omega) hNot)

/-- Any `SpanValid` span disjoint from `[base, base + count * stride)` is `AccMemUnchanged` across a slot-field write. -/
theorem slotFieldWrite_preserves_disj_span {base stride count i fOff fLen otherBase otherSz : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    (hvO : SpanValid otherBase otherSz) (hDisj : spansDisjoint base (count * stride) otherBase otherSz)
    {s1 s2 : SvmState} (hW : StructMemWrites (slotAddr base i stride) [⟨fOff, fLen⟩] s1 s2) :
    AccMemUnchanged s1 s2 otherBase otherSz :=
  (slotFieldWrite_memStackOr_array hf hi hFit hW).accMemUnchanged hvO
    (fun _ hx => not_inSpan_of_spansDisjoint hDisj hx)

/-- `arrayView` updates ONLY index `i` after a single-field write inside slot `i`. -/
theorem arrayView_after_slotFieldWrite {α : Type}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {i : Nat} (hi : i < count.toNat) {fOff fLen : UInt64}
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {s1 s2 : SvmState}
    (hW : StructMemWrites (slotAddr base (UInt64.ofNat i) stride) [⟨fOff, fLen⟩] s1 s2) :
    arrayView s2 base count.toNat stride decodeElem =
      ArrayView.set (arrayView s1 base count.toNat stride decodeElem) ⟨i, hi⟩
        (decodeElem s2 (slotAddr base (UInt64.ofNat i) stride)) := by
  funext j
  unfold arrayView ArrayView.set
  by_cases heq : j = ⟨i, hi⟩
  · subst heq; simp
  · have hne : j.val ≠ i := fun h => heq (Fin.ext h)
    simp only [heq, ↓reduceIte]
    exact hLocal (hf.slotAddr_spanValid (u64_ofNat_toNat_lt_ext j.isLt))
      (memEqRange_symm (slotFieldWrite_preserves_other_slot hf (u64_ofNat_toNat_lt_ext hi)
        (u64_ofNat_toNat_lt_ext j.isLt) (u64_ofNat_ne_of_lt_ext hi j.isLt hne) hFit hW))

/-- Functional update corollary of `arrayView_after_slotFieldWrite` given a slot-level transform `upd`. -/
theorem arrayView_after_slotFieldWrite_upd {α : Type}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {i : Nat} (hi : i < count.toNat) {fOff fLen : UInt64}
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {s1 s2 : SvmState}
    (hW : StructMemWrites (slotAddr base (UInt64.ofNat i) stride) [⟨fOff, fLen⟩] s1 s2)
    (upd : α → α)
    (hUpd : decodeElem s2 (slotAddr base (UInt64.ofNat i) stride) =
      upd (decodeElem s1 (slotAddr base (UInt64.ofNat i) stride))) :
    arrayView s2 base count.toNat stride decodeElem =
      ArrayView.set (arrayView s1 base count.toNat stride decodeElem) ⟨i, hi⟩
        (upd (arrayView s1 base count.toNat stride decodeElem ⟨i, hi⟩)) := by
  rw [arrayView_after_slotFieldWrite hf decodeElem hLocal hi hFit hW, hUpd]
  rfl

/-- `arraySnapshot` updates ONLY index `i` (`List.set i ...`) after a single-field write inside slot `i`. -/
theorem arraySnapshot_after_slotFieldWrite {α : Type}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {i : Nat} (hi : i < count.toNat) {fOff fLen : UInt64}
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {s1 s2 : SvmState}
    (hW : StructMemWrites (slotAddr base (UInt64.ofNat i) stride) [⟨fOff, fLen⟩] s1 s2) :
    arraySnapshot s2 base count.toNat stride decodeElem =
      (arraySnapshot s1 base count.toNat stride decodeElem).set i
        (decodeElem s2 (slotAddr base (UInt64.ofNat i) stride)) := by
  apply List.ext_getElem
  · simp [arraySnapshot_length]
  · intro j hj1 _
    have hj : j < count.toNat := by simpa [arraySnapshot_length] using hj1
    rw [arraySnapshot_getElem _ _ _ _ _ hj, List.getElem_set]
    by_cases heq : i = j
    · subst heq; simp
    · have hne : j ≠ i := fun h => heq h.symm
      simp only [heq, ↓reduceIte]
      rw [arraySnapshot_getElem _ _ _ _ _ hj]
      exact hLocal (hf.slotAddr_spanValid (u64_ofNat_toNat_lt_ext hj))
        (memEqRange_symm (slotFieldWrite_preserves_other_slot hf (u64_ofNat_toNat_lt_ext hi)
          (u64_ofNat_toNat_lt_ext hj) (u64_ofNat_ne_of_lt_ext hi hj hne) hFit hW))

/-- One-call specification for `updateSlotField` producing `MemStackOr`, other-slot preservation,
    outside-array preservation, and updated `arrayView` / `arraySnapshot`. -/
theorem updateSlotField_spec {α β : Type}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {i : Nat} (hi : i < count.toNat) {fOff fLen : UInt64}
    (hFit : fOff.toNat + fLen.toNat ≤ stride.toNat)
    {op : Ptr → SolanaM β}
    (hOp : ∀ s1 r s2, op (slotAddr base (UInt64.ofNat i) stride) s1 = .ok r s2 →
      StructMemWrites (slotAddr base (UInt64.ofNat i) stride) [⟨fOff, fLen⟩] s1 s2)
    {s1 s2 : SvmState} {res : β}
    (hOk : updateSlotField base (UInt64.ofNat i) stride op s1 = .ok res s2) :
    MemStackOr s1 s2 (inSpan base (count * stride)) ∧
    (∀ j : UInt64, j.toNat < count.toNat → j ≠ UInt64.ofNat i →
      AccMemUnchanged s1 s2 (slotAddr base j stride) stride) ∧
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan base (count * stride) x →
      s2.mem x = s1.mem x) ∧
    arrayView s2 base count.toNat stride decodeElem =
      ArrayView.set (arrayView s1 base count.toNat stride decodeElem) ⟨i, hi⟩
        (decodeElem s2 (slotAddr base (UInt64.ofNat i) stride)) ∧
    arraySnapshot s2 base count.toNat stride decodeElem =
      (arraySnapshot s1 base count.toNat stride decodeElem).set i
        (decodeElem s2 (slotAddr base (UInt64.ofNat i) stride)) :=
  have hW := hOp s1 res s2 hOk
  ⟨slotFieldWrite_memStackOr_array hf (u64_ofNat_toNat_lt_ext hi) hFit hW,
   slotFieldWrite_preserves_other_slots hf (u64_ofNat_toNat_lt_ext hi) hFit hW,
   slotFieldWrite_preserves_outside hf (u64_ofNat_toNat_lt_ext hi) hFit hW,
   arrayView_after_slotFieldWrite hf decodeElem hLocal hi hFit hW,
   arraySnapshot_after_slotFieldWrite hf decodeElem hLocal hi hFit hW⟩

/-! ### 2. True Early-Exit `findFirstSlotEarly` (Gap 4.3) -/

/-- Zero-overhead recursive first-match scan over slots `[i, count)` with true early exit:
    returns `i` immediately upon the first `pred (slotAddr base i stride) = true`,
    or `count` if no slot matches. -/
def findFirstSlotEarly (base stride count : UInt64) (pred : Ptr → SolanaM Bool)
    (i : UInt64 := 0) (fuel : Nat := count.toNat) : SolanaM UInt64 :=
  match fuel with
  | 0 => return count
  | fuel' + 1 =>
    if i >= count then return count
    else do
      let ok ← pred (slotAddr base i stride)
      if ok then return i
      else findFirstSlotEarly base stride count pred (i + 1) fuel'

/-- Generic invariant induction for `findFirstSlotEarly` (handles early return, step, and fallthrough). -/
theorem findFirstSlotEarly_invariant {base stride count : UInt64} {pred : Ptr → SolanaM Bool}
    (Inv : Nat → SvmState → Prop) (Post : UInt64 → SvmState → Prop)
    (hBase : ∀ (i : UInt64) (st : SvmState), i.toNat = count.toNat → Inv i.toNat st → Post count st)
    (hMatch : ∀ (i : UInt64) (st st1 : SvmState), i.toNat < count.toNat → Inv i.toNat st →
      pred (slotAddr base i stride) st = .ok true st1 → Post i st1)
    (hStep : ∀ (i : UInt64) (st st1 : SvmState), i.toNat < count.toNat → Inv i.toNat st →
      pred (slotAddr base i stride) st = .ok false st1 → Inv (i.toNat + 1) st1) :
    ∀ (fuel : Nat) (i : UInt64) (s s' : SvmState) (r : UInt64),
      i.toNat + fuel = count.toNat → Inv i.toNat s →
      findFirstSlotEarly base stride count pred i fuel s = .ok r s' → Post r s' := by
  intro fuel
  induction fuel with
  | zero =>
    intro i s s' r hSum hInv hok
    unfold findFirstSlotEarly at hok
    rw [pure_ok_iff] at hok; rcases hok with ⟨hr, hs⟩
    rw [hr, hs]
    exact hBase i s (by omega) hInv
  | succ k ih =>
    intro i s s' r hSum hInv hok
    unfold findFirstSlotEarly at hok
    have hNotGe : ¬ (i ≥ count) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    simp only [hNotGe, ↓reduceIte] at hok
    rcases (bind_ok_iff ..).mp hok with ⟨b, s1, hPred, hTail⟩
    have hiLt : i.toNat < count.toNat := by omega
    by_cases hb : b = true
    · subst hb
      simp only [↓reduceIte, pure_ok_iff] at hTail
      rcases hTail with ⟨hr, hs⟩; rw [hr, hs]
      exact hMatch i s s1 hiLt hInv hPred
    · have hbF : b = false := Bool.eq_false_iff.mpr hb
      subst hbF
      simp only [Bool.false_eq_true, ↓reduceIte] at hTail
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hNext : (i + 1).toNat = i.toNat + 1 :=
        u64_add_toNat_noWrap (by rw [h1]; exact Nat.lt_of_le_of_lt (by omega) count.toNat_lt)
      exact ih (i + 1) s1 s' r (by rw [hNext]; omega)
        (by rw [hNext]; exact hStep i s s1 hiLt hInv hPred) hTail

theorem findFirstSlotEarly_pureM {base stride count : UInt64}
    {pred : Ptr → SolanaM Bool} (hp : ∀ p, PureM (pred p))
    (i : UInt64) (fuel : Nat) :
    PureM (findFirstSlotEarly base stride count pred i fuel) := by
  induction fuel generalizing i with
  | zero => exact PureM.pure count
  | succ k ih =>
    unfold findFirstSlotEarly
    refine PureM.ite (i ≥ count) (fun _ => PureM.pure count) fun _ => ?_
    refine PureM.bind (hp (slotAddr base i stride)) fun ok => ?_
    by_cases h : ok = true <;> simp [h, PureM.pure, ih (i + 1)]

theorem findFirstSlotEarly_memStackOr {base stride count : UInt64}
    {W : Ptr → Prop} {pred : Ptr → SolanaM Bool}
    (hp : ∀ (j : Nat) (s1 : SvmState) (b : Bool) (s2 : SvmState),
      j < count.toNat → pred (slotAddr base (UInt64.ofNat j) stride) s1 = .ok b s2 → MemStackOr s1 s2 W)
    {s s' : SvmState} {r : UInt64}
    (hok : findFirstSlotEarly base stride count pred 0 count.toNat s = .ok r s') :
    MemStackOr s s' W :=
  findFirstSlotEarly_invariant (base := base) (stride := stride) (count := count) (pred := pred)
    (fun _ st => MemStackOr s st W) (fun _ st => MemStackOr s st W)
    (fun _ _ _ hM => hM)
    (fun i st st1 hi hM hP => hM.trans_same (hp i.toNat st true st1 hi (by simpa [UInt64.ofNat_toNat] using hP)))
    (fun i st st1 hi hM hP => hM.trans_same (hp i.toNat st false st1 hi (by simpa [UInt64.ofNat_toNat] using hP)))
    count.toNat 0 s s' r (by simp) (MemStackOr.refl s W) hok

theorem findFirstSlotEarly_cpiPres {base stride count : UInt64}
    {pred : Ptr → SolanaM Bool}
    (hp : ∀ j, j < count.toNat → SvmCpiPres (pred (slotAddr base (UInt64.ofNat j) stride))) :
    SvmCpiPres (findFirstSlotEarly base stride count pred) := fun s r s' hok =>
  findFirstSlotEarly_invariant (base := base) (stride := stride) (count := count) (pred := pred)
    (fun _ st => st.cpiHandler = s.cpiHandler) (fun _ st => st.cpiHandler = s.cpiHandler)
    (fun _ _ _ hC => hC)
    (fun i st st1 hi hC hP => ((hp i.toNat hi st true st1 (by simpa [UInt64.ofNat_toNat] using hP))).trans hC)
    (fun i st st1 hi hC hP => ((hp i.toNat hi st false st1 (by simpa [UInt64.ofNat_toNat] using hP))).trans hC)
    count.toNat 0 s s' r (by simp) rfl hok

private theorem metaPres_trans {s0 s1 s2 : SvmState}
    (h1 : s1.slot = s0.slot ∧ s1.epochStartTimestamp = s0.epochStartTimestamp ∧
          s1.epoch = s0.epoch ∧ s1.leaderScheduleEpoch = s0.leaderScheduleEpoch ∧
          s1.unixTimestamp = s0.unixTimestamp ∧ s1.rent = s0.rent ∧
          s1.callerProgramId = s0.callerProgramId ∧ s1.cpiHandler = s0.cpiHandler)
    (h2 : s2.slot = s1.slot ∧ s2.epochStartTimestamp = s1.epochStartTimestamp ∧
          s2.epoch = s1.epoch ∧ s2.leaderScheduleEpoch = s1.leaderScheduleEpoch ∧
          s2.unixTimestamp = s1.unixTimestamp ∧ s2.rent = s1.rent ∧
          s2.callerProgramId = s1.callerProgramId ∧ s2.cpiHandler = s1.cpiHandler) :
    s2.slot = s0.slot ∧ s2.epochStartTimestamp = s0.epochStartTimestamp ∧
    s2.epoch = s0.epoch ∧ s2.leaderScheduleEpoch = s0.leaderScheduleEpoch ∧
    s2.unixTimestamp = s0.unixTimestamp ∧ s2.rent = s0.rent ∧
    s2.callerProgramId = s0.callerProgramId ∧ s2.cpiHandler = s0.cpiHandler :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

theorem findFirstSlotEarly_metaPres {base stride count : UInt64}
    {pred : Ptr → SolanaM Bool}
    (hp : ∀ j, j < count.toNat → SvmMetaPres (pred (slotAddr base (UInt64.ofNat j) stride))) :
    SvmMetaPres (findFirstSlotEarly base stride count pred) := fun s r s' hok =>
  findFirstSlotEarly_invariant (base := base) (stride := stride) (count := count) (pred := pred)
    (fun _ st => st.slot = s.slot ∧ st.epochStartTimestamp = s.epochStartTimestamp ∧
      st.epoch = s.epoch ∧ st.leaderScheduleEpoch = s.leaderScheduleEpoch ∧
      st.unixTimestamp = s.unixTimestamp ∧ st.rent = s.rent ∧
      st.callerProgramId = s.callerProgramId ∧ st.cpiHandler = s.cpiHandler)
    (fun _ st => st.slot = s.slot ∧ st.epochStartTimestamp = s.epochStartTimestamp ∧
      st.epoch = s.epoch ∧ st.leaderScheduleEpoch = s.leaderScheduleEpoch ∧
      st.unixTimestamp = s.unixTimestamp ∧ st.rent = s.rent ∧
      st.callerProgramId = s.callerProgramId ∧ st.cpiHandler = s.cpiHandler)
    (fun _ _ _ hM => hM)
    (fun i st st1 hi hM hP => metaPres_trans hM (hp i.toNat hi st true st1 (by simpa [UInt64.ofNat_toNat] using hP)))
    (fun i st st1 hi hM hP => metaPres_trans hM (hp i.toNat hi st false st1 (by simpa [UInt64.ofNat_toNat] using hP)))
    count.toNat 0 s s' r (by simp) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hok

/-- Stateful `MemStackOr` specification of `findFirstSlotEarly`: handles predicates that may
    scratch within `W` (e.g., stack memory) while testing pure predicate `P` on `s`. -/
theorem findFirstSlotEarly_memStackOr_spec {base stride count : UInt64}
    {W : Ptr → Prop} {pred : Ptr → SolanaM Bool}
    (P : UInt64 → Ptr → SvmState → Prop) (s : SvmState)
    (hp : ∀ (j : Nat) (st : SvmState) (b : Bool) (st' : SvmState), j < count.toNat →
      MemStackOr s st W →
      pred (slotAddr base (UInt64.ofNat j) stride) st = .ok b st' →
      MemStackOr st st' W ∧ (b = true ↔ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s))
    {s' : SvmState} {r : UInt64}
    (hok : findFirstSlotEarly base stride count pred 0 count.toNat s = .ok r s') :
    MemStackOr s s' W ∧
    r.toNat ≤ count.toNat ∧
    (r < count →
      P r (slotAddr base r stride) s ∧
      ∀ j : Nat, j < r.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) ∧
    (r = count →
      ∀ j : Nat, j < count.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) :=
  findFirstSlotEarly_invariant (base := base) (stride := stride) (count := count) (pred := pred)
    (fun k st => MemStackOr s st W ∧
      ∀ j : Nat, j < k → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s)
    (fun res st => MemStackOr s st W ∧ res.toNat ≤ count.toNat ∧
      (res < count → P res (slotAddr base res stride) s ∧
        ∀ j : Nat, j < res.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) ∧
      (res = count →
        ∀ j : Nat, j < count.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s))
    (fun i st hi ⟨hM, hPrev⟩ =>
      ⟨hM, Nat.le_refl _, fun hlt => absurd hlt (by simp), fun _ j hj => hPrev j (by omega)⟩)
    (fun i st st1 hi ⟨hM, hPrev⟩ hP => by
      rcases hp i.toNat st true st1 hi hM (by simpa [UInt64.ofNat_toNat] using hP) with ⟨hM1, hIff⟩
      exact ⟨hM.trans_same hM1, Nat.le_of_lt hi,
        fun _ => ⟨by simpa [UInt64.ofNat_toNat] using hIff.mp rfl, hPrev⟩,
        fun hEq => by subst hEq; exact absurd hi (Nat.lt_irrefl _)⟩)
    (fun i st st1 hi ⟨hM, hPrev⟩ hP => by
      rcases hp i.toNat st false st1 hi hM (by simpa [UInt64.ofNat_toNat] using hP) with ⟨hM1, hIff⟩
      refine ⟨hM.trans_same hM1, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt | rfl
      · exact hPrev j hLt
      · intro hPJ; exact Bool.false_ne_true (hIff.mpr hPJ))
    count.toNat 0 s s' r (by simp) ⟨MemStackOr.refl s W, fun _ hj => by simp at hj⟩ hok

/-- Complete early-exit specification of `findFirstSlotEarly` for a read-only predicate `pred`
    matching pure predicate `P` (`s' = s`, exact index bounds & first-match characterization). -/
theorem findFirstSlotEarly_spec {base stride count : UInt64}
    {pred : Ptr → SolanaM Bool} (P : UInt64 → Ptr → SvmState → Prop)
    (hp : ∀ (j : Nat) (st : SvmState) (b : Bool) (st' : SvmState), j < count.toNat →
      pred (slotAddr base (UInt64.ofNat j) stride) st = .ok b st' →
      st' = st ∧ (b = true ↔ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) st))
    {s s' : SvmState} {r : UInt64}
    (hok : findFirstSlotEarly base stride count pred 0 count.toNat s = .ok r s') :
    s' = s ∧
    r.toNat ≤ count.toNat ∧
    (r < count →
      P r (slotAddr base r stride) s ∧
      ∀ j : Nat, j < r.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) ∧
    (r = count →
      ∀ j : Nat, j < count.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) :=
  findFirstSlotEarly_invariant (base := base) (stride := stride) (count := count) (pred := pred)
    (fun k st => st = s ∧
      ∀ j : Nat, j < k → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s)
    (fun res st => st = s ∧ res.toNat ≤ count.toNat ∧
      (res < count → P res (slotAddr base res stride) s ∧
        ∀ j : Nat, j < res.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) ∧
      (res = count →
        ∀ j : Nat, j < count.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s))
    (fun i st hi ⟨hSt, hPrev⟩ =>
      ⟨hSt, Nat.le_refl _, fun hlt => absurd hlt (by simp), fun _ j hj => hPrev j (by omega)⟩)
    (fun i st st1 hi ⟨hSt, hPrev⟩ hP => by
      subst hSt
      rcases hp i.toNat st true st1 hi (by simpa [UInt64.ofNat_toNat] using hP) with ⟨rfl, hIff⟩
      exact ⟨rfl, Nat.le_of_lt hi,
        fun _ => ⟨by simpa [UInt64.ofNat_toNat] using hIff.mp rfl, hPrev⟩,
        fun hEq => by subst hEq; exact absurd hi (Nat.lt_irrefl _)⟩)
    (fun i st st1 hi ⟨hSt, hPrev⟩ hP => by
      subst hSt
      rcases hp i.toNat st false st1 hi (by simpa [UInt64.ofNat_toNat] using hP) with ⟨rfl, hIff⟩
      refine ⟨rfl, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt | rfl
      · exact hPrev j hLt
      · intro hPJ; exact Bool.false_ne_true (hIff.mpr hPJ))
    count.toNat 0 s s' r (by simp) ⟨rfl, fun _ hj => by simp at hj⟩ hok

/-! ### 3. Zero-Wipe / `zeroWords` Specification & `svm_struct` Bridge (Gap 7) -/

/-- Zero-initialize `nWords` consecutive 8-byte words starting at `base` via `CPI.zeroWords`. -/
@[inline] def zeroWordsRun (base nWords : UInt64) : SolanaM Unit :=
  CPI.zeroWords base 0 nWords

theorem zeroWords_metaPres (base off nWords : UInt64) :
    SvmMetaPres (CPI.zeroWords base off nWords) := by
  suffices ∀ (n : Nat) (o nw : UInt64), nw.toNat = n →
      SvmMetaPres (CPI.zeroWords base o nw) from
    this nWords.toNat off nWords rfl
  intro n
  induction n with
  | zero =>
    intro o nw hn
    have h0 : nw = 0 := UInt64.toNat_inj.mp (by rw [hn]; rfl)
    subst h0
    intro s r s' hok
    rw [CPI.zeroWords.eq_def] at hok
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro o nw hn
    have hne : (nw == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hn; exact Nat.noConfusion hn
    intro s r s' hok
    rw [CPI.zeroWords.eq_def] at hok
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hok
    rcases (bind_ok_iff ..).mp hok with ⟨u, s1, hSt, hRec⟩
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hSub : (nw - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (by omega), h1, hn]; omega
    have m1 := SvmMetaPres.storeU64 base o 0 s u s1 hSt
    have m2 := ih (o + 8) (nw - 1) hSub s1 r s' hRec
    exact ⟨m2.1.trans m1.1, m2.2.1.trans m1.2.1, m2.2.2.1.trans m1.2.2.1,
      m2.2.2.2.1.trans m1.2.2.2.1, m2.2.2.2.2.1.trans m1.2.2.2.2.1,
      m2.2.2.2.2.2.1.trans m1.2.2.2.2.2.1, m2.2.2.2.2.2.2.1.trans m1.2.2.2.2.2.2.1,
      m2.2.2.2.2.2.2.2.trans m1.2.2.2.2.2.2.2⟩

theorem zeroWords_cpiPres (base off nWords : UInt64) :
    SvmCpiPres (CPI.zeroWords base off nWords) :=
  (zeroWords_metaPres base off nWords).to_cpiPres

theorem zeroWordsRun_metaPres (base nWords : UInt64) :
    SvmMetaPres (zeroWordsRun base nWords) :=
  zeroWords_metaPres base 0 nWords

theorem zeroWordsRun_cpiPres (base nWords : UInt64) :
    SvmCpiPres (zeroWordsRun base nWords) :=
  zeroWords_cpiPres base 0 nWords

private theorem readU8_zero_of_mem_zero {s : SvmState} {p : Ptr} (h : s.mem p = 0) :
    s.readU8 p = 0 := h

private theorem readU16_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (hNW : p.toNat + 2 ≤ 2 ^ 64)
    (hz : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 2 → s.mem x = 0) :
    s.readU16 p = 0 := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have e0 : s.mem p = 0 := hz p (Nat.le_refl _) (by omega)
  have e1 : s.mem (p + 1) = 0 := hz (p + 1)
    (by rw [u64_add_toNat_noWrap (by omega), h1]; omega)
    (by rw [u64_add_toNat_noWrap (by omega), h1]; omega)
  unfold SvmState.readU16; simp only [e0, e1]; rfl

private theorem readU32_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (hz : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 4 → s.mem x = 0) :
    s.readU32 p = 0 := by
  have hb : ∀ k : UInt64, k.toNat < 4 → s.mem (p + k) = 0 := fun k hk =>
    hz (p + k) (by rw [u64_add_toNat_noWrap (by omega)]; omega)
      (by rw [u64_add_toNat_noWrap (by omega)]; omega)
  have p21 : p + 2 + 1 = p + 3 := u64_add_assoc p 2 1
  have p0 : p + 0 = p := u64_add_0 p
  have e0 := hb 0 (by decide); rw [p0] at e0
  have e1 := hb 1 (by decide)
  have e2 := hb 2 (by decide)
  have e3 := hb 3 (by decide)
  unfold SvmState.readU32; simp only [e0, e1, e2, e3]; rfl

private theorem readU64_zero_of_mem_zero' {s : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hz : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s.mem x = 0) :
    s.readU64 p = 0 := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hp4 : (p + 4).toNat = p.toNat + 4 := by rw [u64_add_toNat_noWrap (by omega), h4]
  have hLo : s.readU32 p = 0 := readU32_zero_of_mem_zero (by omega) (fun x h1 h2 => hz x h1 (by omega))
  have hHi : s.readU32 (p + 4) = 0 := readU32_zero_of_mem_zero (by rw [hp4]; omega)
    (fun x h1 h2 => hz x (by rw [hp4] at h1; omega) (by rw [hp4] at h2; omega))
  unfold SvmState.readU64; rw [hLo, hHi]; rfl

private theorem readPubkey_zero_of_mem_zero {s : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (hz : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → s.mem x = 0) :
    readPubkey s p = Pubkey.zero := by
  have h8  : (8  : UInt64).toNat = 8  := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hp8  : (p + 8).toNat  = p.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hp16 : (p + 16).toNat = p.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hp24 : (p + 24).toNat = p.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have w0 : s.readU64 p = 0 := readU64_zero_of_mem_zero' (by omega) (fun x h1 h2 => hz x h1 (by omega))
  have w1 : s.readU64 (p + 8) = 0 := readU64_zero_of_mem_zero' (by rw [hp8]; omega)
    (fun x h1 h2 => hz x (by rw [hp8] at h1; omega) (by rw [hp8] at h2; omega))
  have w2 : s.readU64 (p + 16) = 0 := readU64_zero_of_mem_zero' (by rw [hp16]; omega)
    (fun x h1 h2 => hz x (by rw [hp16] at h1; omega) (by rw [hp16] at h2; omega))
  have w3 : s.readU64 (p + 24) = 0 := readU64_zero_of_mem_zero' (by rw [hp24]; omega)
    (fun x h1 h2 => hz x (by rw [hp24] at h1; omega) (by rw [hp24] at h2; omega))
  unfold readPubkey Pubkey.zero; rw [w0, w1, w2, w3]

/-- Complete specification of `zeroWordsRun base nWords`:
    - `StructMemWrites base [⟨0, nWords * 8⟩] s s'`,
    - `s'.stackSp = s.stackSp`,
    - `SvmMetaPres` & `SvmCpiPres`,
    - `∀ k < nWords, s'.readU64 (base + k * 8) = 0`,
    - every `readU8`, `readU16`, `readU32`, `readU64` inside `[base, base + nWords * 8)` is `0`,
    - every `readPubkey` inside `[base, base + nWords * 8)` is `Pubkey.zero`. -/
theorem zeroWords_spec (base nWords : UInt64) (s s' : SvmState)
    (hNW : base.toNat + nWords.toNat * 8 < 2 ^ 64)
    (h : zeroWordsRun base nWords s = .ok () s') :
    StructMemWrites base [⟨0, nWords * 8⟩] s s' ∧
    s'.stackSp = s.stackSp ∧
    SvmMetaPres (zeroWordsRun base nWords) ∧
    SvmCpiPres (zeroWordsRun base nWords) ∧
    (∀ k : UInt64, k.toNat < nWords.toNat → s'.readU64 (base + k * 8) = 0) ∧
    (∀ off : UInt64, off.toNat + 1 ≤ nWords.toNat * 8 → s'.readU8 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 2 ≤ nWords.toNat * 8 → s'.readU16 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 4 ≤ nWords.toNat * 8 → s'.readU32 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ nWords.toNat * 8 → s'.readU64 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 32 ≤ nWords.toNat * 8 → readPubkey s' (base + off) = Pubkey.zero) := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hEx := CPI.zeroWords_exact base 0 nWords s s' (by rw [h0, Nat.add_zero]; exact hNW) h
  rcases hEx with ⟨hSp, hZero, hOut⟩
  have hMul : (nWords * 8).toNat = nWords.toNat * 8 := by
    rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
  have hW : StructMemWrites base [⟨0, nWords * 8⟩] s s' := by
    intro x hx
    apply hOut x
    have hNotIn : ¬ inFieldSpans base [⟨0, nWords * 8⟩] x := fun h => hx (Or.inr h)
    by_cases hLt : x.toNat < base.toNat
    · exact Or.inl (by omega)
    · right
      suffices ¬ (base.toNat + nWords.toNat * 8 ≤ x.toNat) → False by
        by_cases hGe : base.toNat + nWords.toNat * 8 ≤ x.toNat
        · rw [h0]; omega
        · exact False.elim (this hGe)
      intro hNotGe
      apply hNotIn
      refine ⟨⟨0, nWords * 8⟩, List.mem_singleton.mpr rfl, ?_⟩
      unfold inFieldSpan inSpan
      rw [u64_add_0, hMul]
      omega
  have hOffAdd : ∀ off : UInt64, off.toNat ≤ nWords.toNat * 8 →
      (base + off).toNat = base.toNat + off.toNat := fun off ho =>
    u64_add_toNat_noWrap (by omega)
  have hR8 : ∀ off : UInt64, off.toNat + 1 ≤ nWords.toNat * 8 → s'.readU8 (base + off) = 0 := by
    intro off ho
    have hbo := hOffAdd off (by omega)
    exact readU8_zero_of_mem_zero (hZero (base + off) (by rw [hbo]; omega) (by rw [hbo]; omega))
  have hR16 : ∀ off : UInt64, off.toNat + 2 ≤ nWords.toNat * 8 → s'.readU16 (base + off) = 0 := by
    intro off ho
    have hbo := hOffAdd off (by omega)
    exact readU16_zero_of_mem_zero (by rw [hbo]; omega)
      (fun x hx1 hx2 => hZero x (by rw [hbo] at hx1; omega) (by rw [hbo] at hx2; omega))
  have hR32 : ∀ off : UInt64, off.toNat + 4 ≤ nWords.toNat * 8 → s'.readU32 (base + off) = 0 := by
    intro off ho
    have hbo := hOffAdd off (by omega)
    exact readU32_zero_of_mem_zero (by rw [hbo]; omega)
      (fun x hx1 hx2 => hZero x (by rw [hbo] at hx1; omega) (by rw [hbo] at hx2; omega))
  have hR64 : ∀ off : UInt64, off.toNat + 8 ≤ nWords.toNat * 8 → s'.readU64 (base + off) = 0 := by
    intro off ho
    have hbo := hOffAdd off (by omega)
    exact readU64_zero_of_mem_zero' (by rw [hbo]; omega)
      (fun x hx1 hx2 => hZero x (by rw [hbo] at hx1; omega) (by rw [hbo] at hx2; omega))
  have hRPk : ∀ off : UInt64, off.toNat + 32 ≤ nWords.toNat * 8 → readPubkey s' (base + off) = Pubkey.zero := by
    intro off ho
    have hbo := hOffAdd off (by omega)
    exact readPubkey_zero_of_mem_zero (by rw [hbo]; omega)
      (fun x hx1 hx2 => hZero x (by rw [hbo] at hx1; omega) (by rw [hbo] at hx2; omega))
  have hWords : ∀ k : UInt64, k.toNat < nWords.toNat → s'.readU64 (base + k * 8) = 0 := by
    intro k hk
    have hkMul : (k * 8).toNat = k.toNat * 8 := by
      rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by omega)]
    exact hR64 (k * 8) (by rw [hkMul]; omega)
  exact ⟨hW, hSp, zeroWordsRun_metaPres base nWords, zeroWordsRun_cpiPres base nWords,
    hWords, hR8, hR16, hR32, hR64, hRPk⟩

theorem u64_shr3_mul8_of_mod8 {sz : UInt64} (hMod : sz.toNat % 8 = 0) :
    (sz >>> 3).toNat * 8 = sz.toNat := by
  have h3 : (3 : UInt64).toNat = 3 := rfl
  rw [UInt64.toNat_shiftRight, h3]
  change (sz.toNat >>> 3) * 8 = sz.toNat
  rw [Nat.shiftRight_eq_div_pow]
  change (sz.toNat / 8) * 8 = sz.toNat
  omega

theorem u64_div8_mul8_of_mod8 {sz : UInt64} (hMod : sz.toNat % 8 = 0) :
    (sz / 8).toNat * 8 = sz.toNat := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rw [UInt64.toNat_div, h8]
  omega

/-- Generic bridge for any `svm_struct` with `size % 8 = 0`:
    running `zeroWordsRun base (sz >>> 3)` (i.e. `CPI.zeroWords base 0 (sz >>> 3)`)
    leaves writes strictly inside `[base, base + sz)`, preserves metadata/CPI, and
    initializes EVERY `UInt8`, `UInt16`, `UInt32`, `UInt64` field to `0` and EVERY `Pubkey` field to `Pubkey.zero`. -/
theorem zeroInit_all_zero_fields (base sz : UInt64)
    (hv : SpanValid base sz) (hMod : sz.toNat % 8 = 0) {s s' : SvmState}
    (h : zeroWordsRun base (sz >>> 3) s = .ok () s') :
    StructMemWrites base [⟨0, sz⟩] s s' ∧
    s'.stackSp = s.stackSp ∧
    SvmMetaPres (zeroWordsRun base (sz >>> 3)) ∧
    SvmCpiPres (zeroWordsRun base (sz >>> 3)) ∧
    (∀ off : UInt64, off.toNat + 1 ≤ sz.toNat → s'.readU8 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 2 ≤ sz.toNat → s'.readU16 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 4 ≤ sz.toNat → s'.readU32 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ sz.toNat → s'.readU64 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 32 ≤ sz.toNat → readPubkey s' (base + off) = Pubkey.zero) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hMul := u64_shr3_mul8_of_mod8 hMod
  have hNW : base.toNat + (sz >>> 3).toNat * 8 < 2 ^ 64 := by rw [hMul]; exact hv.2
  have ⟨hW, hSp, hMeta, hCpi, _, hR8, hR16, hR32, hR64, hRPk⟩ :=
    zeroWords_spec base (sz >>> 3) s s' hNW h
  have hSzEq : (sz >>> 3) * 8 = sz := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_mul, h8, Nat.mod_eq_of_lt (by have := hv.2; omega)]; exact hMul)
  rw [hSzEq] at hW
  rw [hMul] at hR8 hR16 hR32 hR64 hRPk
  exact ⟨hW, hSp, hMeta, hCpi, hR8, hR16, hR32, hR64, hRPk⟩

/-- Division (`sz / 8`) variant of `zeroInit_all_zero_fields`. -/
theorem zeroInit_all_zero_fields_div8 (base sz : UInt64)
    (hv : SpanValid base sz) (hMod : sz.toNat % 8 = 0) {s s' : SvmState}
    (h : zeroWordsRun base (sz / 8) s = .ok () s') :
    StructMemWrites base [⟨0, sz⟩] s s' ∧
    s'.stackSp = s.stackSp ∧
    SvmMetaPres (zeroWordsRun base (sz / 8)) ∧
    SvmCpiPres (zeroWordsRun base (sz / 8)) ∧
    (∀ off : UInt64, off.toNat + 1 ≤ sz.toNat → s'.readU8 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 2 ≤ sz.toNat → s'.readU16 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 4 ≤ sz.toNat → s'.readU32 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 8 ≤ sz.toNat → s'.readU64 (base + off) = 0) ∧
    (∀ off : UInt64, off.toNat + 32 ≤ sz.toNat → readPubkey s' (base + off) = Pubkey.zero) := by
  have hDivEq : sz / (8 : UInt64) = sz >>> 3 := by
    apply UInt64.toNat_inj.mp
    have h1 := u64_div8_mul8_of_mod8 hMod
    have h2 := u64_shr3_mul8_of_mod8 hMod
    omega
  rw [hDivEq] at h ⊢
  exact zeroInit_all_zero_fields base sz hv hMod h

/-! ### 4. Smoke Test: `TestOrder` (`size = 48`), Zero-Init, Single-Field Write, & Early-Exit Scan -/

svm_struct TestOrder where
  owner  : Pubkey
  qty    : UInt64
  tag    : UInt32
  flags  : UInt16
  active : UInt8
  pad    : UInt8

private def isOrderActive (p : Ptr) : SolanaM Bool := do
  let act ← TestOrder.get_active p
  return (act == 1)

private theorem testOrder_zeroInit_smoke (base : Ptr) (hv : SpanValid base TestOrder.size)
    {s s' : SvmState} (h : zeroWordsRun base (TestOrder.size >>> 3) s = .ok () s') :
    TestOrder.read s' base =
      ⟨Pubkey.zero, 0, 0, 0, 0, 0⟩ ∧
    StructMemWrites base [⟨0, TestOrder.size⟩] s s' ∧
    SvmCpiPres (zeroWordsRun base (TestOrder.size >>> 3)) := by
  have ⟨hW, _, _, hCpi, h8, h16, h32, h64, hPk⟩ :=
    zeroInit_all_zero_fields base TestOrder.size hv (by decide) h
  refine ⟨?_, hW, hCpi⟩
  unfold TestOrder.read
  rw [hPk _ (by decide), h64 _ (by decide), h32 _ (by decide),
      h16 _ (by decide), h8 _ (by decide), h8 _ (by decide)]

private theorem testOrder_decode_local {s1 s2 : SvmState} {p : Ptr}
    (hv : SpanValid p TestOrder.size) (h : memEqRange s1.mem s2.mem p TestOrder.size) :
    TestOrder.read s1 p = TestOrder.read s2 p :=
  (TestOrder.read_eq_of_mem_agree hv h).symm

theorem smoke_typedArrayExt_endToEnd (base newQty : UInt64)
    (hf : ArraySlotFrame base 0 TestOrder.size 8)
    {s0 s1 s2 s3 : SvmState} {found : UInt64}
    (hZero : zeroWordsRun (slotAddr base 3 TestOrder.size) (TestOrder.size >>> 3) s0 = .ok () s1)
    (hSet : updateSlotField base 3 TestOrder.size (fun p => TestOrder.set_qty p newQty) s1 = .ok () s2)
    (hScan : findFirstSlotEarly base TestOrder.size 8 isOrderActive 0 8 s2 = .ok found s3) :
    TestOrder.read s1 (slotAddr base 3 TestOrder.size) = ⟨Pubkey.zero, 0, 0, 0, 0, 0⟩ ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ 3 →
      AccMemUnchanged s1 s2 (slotAddr base j TestOrder.size) TestOrder.size) ∧
    s2.readU8 (slotAddr base 3 TestOrder.size + TestOrder.activeOff) =
      s1.readU8 (slotAddr base 3 TestOrder.size + TestOrder.activeOff) ∧
    arrayView s2 base 8 TestOrder.size TestOrder.read =
      ArrayView.set (arrayView s1 base 8 TestOrder.size TestOrder.read) ⟨3, by decide⟩
        ⟨Pubkey.zero, newQty, 0, 0, 0, 0⟩ ∧
    s3 = s2 ∧
    found.toNat ≤ 8 ∧
    (found < 8 →
      (TestOrder.read s2 (slotAddr base found TestOrder.size)).active = 1 ∧
      ∀ j : Nat, j < found.toNat →
        (TestOrder.read s2 (slotAddr base (UInt64.ofNat j) TestOrder.size)).active ≠ 1) := by
  have hv3 := hf.slotAddr_spanValid (idx := 3) (by decide)
  have hZ := testOrder_zeroInit_smoke (slotAddr base 3 TestOrder.size) hv3 hZero
  have ⟨hRead3, hSetW⟩ := TestOrder.read_after_set_qty (slotAddr base 3 TestOrder.size) newQty s1 s2 hv3 hSet
  have hUpd := updateSlotField_spec hf TestOrder.read testOrder_decode_local (i := 3) (by decide)
    (fOff := TestOrder.qtyOff) (fLen := 8) (by decide)
    (fun _ _ _ hOk => (TestOrder.read_after_set_qty _ newQty _ _ hv3 hOk).2) hSet
  have hActUnch := slotFieldWrite_preserves_field_readU8 hf (i := 3) (by decide)
    (fOff := TestOrder.qtyOff) (fLen := 8) (rOff := TestOrder.activeOff)
    (by decide) (by decide) (by decide) hSetW
  have hScanSpec := findFirstSlotEarly_spec
    (fun _ p st => (TestOrder.read st p).active = 1)
    (fun j st b st' _ hP => by
      unfold isOrderActive at hP
      rcases (bind_ok_iff ..).mp hP with ⟨act, st1, hG, hRet⟩
      rw [TestOrder.get_active_ok_iff] at hG
      rcases hG with ⟨rfl, rfl⟩
      rw [pure_ok_iff] at hRet
      rcases hRet with ⟨rfl, rfl⟩
      simp)
    hScan
  refine ⟨hZ.1, hUpd.2.1, hActUnch, ?_, hScanSpec.1, hScanSpec.2.1, fun hlt => ?_⟩
  · have hV := hUpd.2.2.2.1
    rw [show UInt64.ofNat 3 = (3 : UInt64) from rfl] at hV
    rw [hRead3, hZ.1] at hV
    exact hV
  · exact (hScanSpec.2.2.1 hlt)

end LeanSVM.Verify

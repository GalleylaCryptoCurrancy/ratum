/-
  LeanSVM.Verify.TypedArray
  Fixed-Stride Typed Array Verification & Loop DSL (`TypedArraySlot`, `ArrayView`,
  `arraySnapshot`, `readElem`/`writeElem`, `forEachSlot`, `findFirstSlot`, `foldSlots`):
    1. Fixed-stride slot addressing (`slotAddr base idx stride`) & `ArraySlotFrame` bridge.
    2. Typed slot codec (`TypedArraySlot α`), `readElem`/`writeElem`, pure `Fin n → α`
       view (`ArrayView`, `arrayView`), and `List α` snapshot (`arraySnapshot`).
    3. Automatic non-interference & framing theorems:
       - Writing to slot `i < count` leaves every slot `j ≠ i` byte-for-byte identical
         and leaves all memory outside `[base, base + count * stride)` untouched.
       - `readElem_writeElem_self`, `readElem_writeElem_ne`, `arrayView_writeElem`,
         and `arraySnapshot_writeElem` (`List.set` correspondence).
    4. Bounded typed loop combinators (`foldSlots`, `forEachSlot`, `findFirstSlot`) built
       on `LoopFrame` / `forRange` with invariant, `MemStackOr`/`WritesWithin`,
       `SvmCpiPres`/`SvmMetaPres`, and functional `arraySnapshot` / `findFirst` specs.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.StructFrame
import LeanSVM.Verify.LoopFrame

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Fixed-Stride Addressing & `ArraySlotFrame` Geometry -/

/-- Address of slot `idx` in a zero-header fixed-stride array `[base, base + count * stride)`. -/
def slotAddr (base idx stride : UInt64) : Ptr :=
  base + idx * stride

theorem slotAddr_eq_arraySlotPtr (base idx stride : UInt64) :
    slotAddr base idx stride = arraySlotPtr base 0 stride idx := by
  unfold slotAddr arraySlotPtr
  rw [u64_add_0]

namespace ArraySlotFrame

/-- Drop a leading `hdrSz`-byte header from `ArraySlotFrame base hdrSz stride count`
    to obtain a zero-header `ArraySlotFrame (base + hdrSz) 0 stride count`. -/
theorem tailFrame {base hdrSz stride count : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) :
    ArraySlotFrame (base + hdrSz) 0 stride count := by
  have hnw := hf.noWrap
  have hBH : (base + hdrSz).toNat = base.toNat + hdrSz.toNat := u64_add_toNat_noWrap (by omega)
  exact ⟨by have := hf.aboveStack; omega, by rw [hBH]; change base.toNat + hdrSz.toNat + 0 + _ < _; omega⟩

theorem slotAddr_toNat {base stride count idx : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : idx.toNat < count.toNat) :
    (slotAddr base idx stride).toNat = base.toNat + idx.toNat * stride.toNat := by
  rw [slotAddr_eq_arraySlotPtr, hf.slotPtr_toNat hi]; rfl

theorem slotAddr_spanValid {base stride count idx : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : idx.toNat < count.toNat) :
    SpanValid (slotAddr base idx stride) stride := by
  rw [slotAddr_eq_arraySlotPtr]; exact hf.arraySlot_spanValid hi

theorem slotAddr_disj {base stride count i j : UInt64}
    (hf : ArraySlotFrame base 0 stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j) :
    spansDisjoint (slotAddr base i stride) stride (slotAddr base j stride) stride := by
  rw [slotAddr_eq_arraySlotPtr, slotAddr_eq_arraySlotPtr]; exact hf.arraySlot_disj_other hi hj hne

theorem totalBytes_toNat {base stride count : UInt64}
    (hf : ArraySlotFrame base 0 stride count) :
    (count * stride).toNat = count.toNat * stride.toNat := by
  have hnw := hf.noWrap
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]

theorem array_spanValid {base stride count : UInt64}
    (hf : ArraySlotFrame base 0 stride count) :
    SpanValid base (count * stride) := by
  have hnw := hf.noWrap
  unfold SpanValid; rw [totalBytes_toNat hf]
  exact ⟨hf.aboveStack, by omega⟩

theorem inSpan_slotAddr_sub {base stride count idx x : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : idx.toNat < count.toNat)
    (hx : inSpan (slotAddr base idx stride) stride x) :
    inSpan base (count * stride) x := by
  have hpi := hf.slotAddr_toNat hi
  have hTot := hf.totalBytes_toNat
  have hStep : (idx.toNat + 1) * stride.toNat ≤ count.toNat * stride.toNat :=
    Nat.mul_le_mul_right stride.toNat hi
  rw [Nat.add_mul, Nat.one_mul] at hStep
  unfold inSpan at hx ⊢
  rw [hpi] at hx; rw [hTot]
  exact ⟨by omega, by omega⟩

end ArraySlotFrame

/-! ### 2. Typed Array Slot Codec (`TypedArraySlot`), `ArrayView`, & `arraySnapshot` -/

/-- Typed element codec for a fixed-stride array of `α` values in `SvmState` memory.
    `decodeLocal` guarantees decoding depends only on the `stride`-byte slot span;
    `writeFrame` and `writeRead` certify write locality and round-trip readback. -/
structure TypedArraySlot (α : Type) where
  stride      : UInt64
  decode      : SvmState → Ptr → α
  write       : Ptr → α → SolanaM Unit
  decodeLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
    SpanValid p stride → memEqRange s1.mem s2.mem p stride → decode s1 p = decode s2 p
  writeFrame  : ∀ {p : Ptr} {v : α},
    SpanValid p stride → WritesWithin (inSpan p stride) (write p v)
  writeRead   : ∀ {p : Ptr} {v : α} {s s' : SvmState},
    SpanValid p stride → write p v s = .ok () s' → decode s' p = v

/-- Read typed element `idx` from `s` at `base`. -/
def readElem {α : Type} (slot : TypedArraySlot α) (s : SvmState) (base idx : UInt64) : α :=
  slot.decode s (slotAddr base idx slot.stride)

/-- Write typed element `v` at index `idx` of `base` in `SolanaM`. -/
def writeElem {α : Type} (slot : TypedArraySlot α) (base idx : UInt64) (v : α) : SolanaM Unit :=
  slot.write (slotAddr base idx slot.stride) v

/-- Pure function-level array view `Fin n → α` over `SvmState` memory. -/
abbrev ArrayView (α : Type) (n : Nat) := Fin n → α

/-- Pointwise function update on `ArrayView α n`. -/
def ArrayView.set {α : Type} {n : Nat} (view : ArrayView α n) (idx : Fin n) (v : α) : ArrayView α n :=
  fun j => if j = idx then v else view j

/-- Snapshot a fixed-stride array `[base, base + n * stride)` as a pure `ArrayView α n`. -/
def arrayView {α : Type} (s : SvmState) (base : Ptr) (n : Nat) (stride : UInt64)
    (decodeElem : SvmState → Ptr → α) : ArrayView α n :=
  fun i => decodeElem s (slotAddr base (UInt64.ofNat i.val) stride)

/-- Snapshot a fixed-stride array `[base, base + n * stride)` as a pure `List α`. -/
def arraySnapshot {α : Type} (s : SvmState) (base : Ptr) (n : Nat) (stride : UInt64)
    (decodeElem : SvmState → Ptr → α) : List α :=
  List.ofFn (arrayView s base n stride decodeElem)

theorem arraySnapshot_length {α : Type} (s : SvmState) (base : Ptr) (n : Nat) (stride : UInt64)
    (decodeElem : SvmState → Ptr → α) :
    (arraySnapshot s base n stride decodeElem).length = n := by
  unfold arraySnapshot
  exact List.length_ofFn

theorem arraySnapshot_getElem {α : Type} (s : SvmState) (base : Ptr) (n : Nat) (stride : UInt64)
    (decodeElem : SvmState → Ptr → α) {i : Nat} (hi : i < n) :
    (arraySnapshot s base n stride decodeElem)[i]'(by rw [arraySnapshot_length]; exact hi) =
      decodeElem s (slotAddr base (UInt64.ofNat i) stride) := by
  unfold arraySnapshot arrayView
  simp

/-! ### 3. Automatic Non-Interference & Framing Theorems -/

/-- Any `SolanaM` write confined to slot `i` leaves every slot `j ≠ i` byte-for-byte identical. -/
theorem slotWrite_preserves_other_slot {β : Type} {base stride count i j : UInt64}
    (hf : ArraySlotFrame base 0 stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {m : SolanaM β} (hw : WritesWithin (inSpan (slotAddr base i stride) stride) m)
    {s s' : SvmState} {r : β} (hok : m s = .ok r s') :
    AccMemUnchanged s s' (slotAddr base j stride) stride :=
  fun x hx => ((hw s r s' hok) x (not_inSpan_of_spansDisjoint (hf.slotAddr_disj hi hj hne) hx)).symm

/-- Any `SolanaM` write confined to slot `i` leaves all memory outside `[base, base + count * stride)` untouched. -/
theorem slotWrite_preserves_outside {β : Type} {base stride count i : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    {m : SolanaM β} (hw : WritesWithin (inSpan (slotAddr base i stride) stride) m)
    {s s' : SvmState} {r : β} (hok : m s = .ok r s') :
    memEqOutside s'.mem s.mem (inSpan base (count * stride)) :=
  memEqOutside_weaken (hw s r s' hok) (fun _ hx => hf.inSpan_slotAddr_sub hi hx)

/-- Any `MemStackOr` write confined to slot `i` (e.g. `StructMemWrites`) preserves every slot `j ≠ i`. -/
theorem slotMemStackOr_preserves_other_slot {base stride count i j : UInt64}
    (hf : ArraySlotFrame base 0 stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {s s' : SvmState} (hMem : MemStackOr s s' (inSpan (slotAddr base i stride) stride)) :
    AccMemUnchanged s s' (slotAddr base j stride) stride :=
  hMem.accMemUnchanged (hf.slotAddr_spanValid hj)
    (fun _ hx => not_inSpan_of_spansDisjoint (hf.slotAddr_disj hi hj hne) hx)

/-- Any `MemStackOr` write confined to slot `i` lifts to `MemStackOr` on the full array span. -/
theorem slotMemStackOr_weaken_array {base stride count i : UInt64}
    (hf : ArraySlotFrame base 0 stride count) (hi : i.toNat < count.toNat)
    {s s' : SvmState} (hMem : MemStackOr s s' (inSpan (slotAddr base i stride) stride)) :
    MemStackOr s s' (inSpan base (count * stride)) :=
  hMem.weaken (fun _ hx => hf.inSpan_slotAddr_sub hi hx)

/-- Writing to typed slot `i < count` leaves every slot `j ≠ i` (`j < count`) byte-for-byte identical. -/
theorem writeElem_preserves_other_slot {α : Type} (slot : TypedArraySlot α)
    {base count i j : UInt64} (hf : ArraySlotFrame base 0 slot.stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {v : α} {s s' : SvmState} (hOk : writeElem slot base i v s = .ok () s') :
    AccMemUnchanged s s' (slotAddr base j slot.stride) slot.stride :=
  slotWrite_preserves_other_slot hf hi hj hne (slot.writeFrame (hf.slotAddr_spanValid hi)) hOk

/-- Writing to typed slot `i < count` leaves all memory outside `[base, base + count * stride)` untouched. -/
theorem writeElem_preserves_outside {α : Type} (slot : TypedArraySlot α)
    {base count i : UInt64} (hf : ArraySlotFrame base 0 slot.stride count)
    (hi : i.toNat < count.toNat) {v : α} {s s' : SvmState}
    (hOk : writeElem slot base i v s = .ok () s') :
    memEqOutside s'.mem s.mem (inSpan base (count * slot.stride)) :=
  slotWrite_preserves_outside hf hi (slot.writeFrame (hf.slotAddr_spanValid hi)) hOk

theorem readElem_writeElem_self {α : Type} (slot : TypedArraySlot α)
    {base count i : UInt64} (hf : ArraySlotFrame base 0 slot.stride count)
    (hi : i.toNat < count.toNat) {v : α} {s s' : SvmState}
    (hOk : writeElem slot base i v s = .ok () s') :
    readElem slot s' base i = v :=
  slot.writeRead (hf.slotAddr_spanValid hi) hOk

theorem readElem_writeElem_ne {α : Type} (slot : TypedArraySlot α)
    {base count i j : UInt64} (hf : ArraySlotFrame base 0 slot.stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {v : α} {s s' : SvmState} (hOk : writeElem slot base i v s = .ok () s') :
    readElem slot s' base j = readElem slot s base j :=
  slot.decodeLocal (hf.slotAddr_spanValid hj) (memEqRange_symm (writeElem_preserves_other_slot slot hf hi hj hne hOk))

private theorem u64_ofNat_ne_of_lt {i j : Nat} {count : UInt64}
    (hi : i < count.toNat) (hj : j < count.toNat) (hne : j ≠ i) :
    UInt64.ofNat i ≠ UInt64.ofNat j := by
  intro hEq
  have h1 : (UInt64.ofNat i).toNat = i := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi count.toNat_lt)]
  have h2 : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj count.toNat_lt)]
  have := congrArg UInt64.toNat hEq
  omega

private theorem u64_ofNat_toNat_lt {i : Nat} {count : UInt64} (hi : i < count.toNat) :
    (UInt64.ofNat i).toNat < count.toNat := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi count.toNat_lt)]
  exact hi

theorem arrayView_writeElem_at {α : Type} (slot : TypedArraySlot α)
    {base count : UInt64} (hf : ArraySlotFrame base 0 slot.stride count)
    {i : Nat} (hi : i < count.toNat) {v : α} {s s' : SvmState}
    (hOk : writeElem slot base (UInt64.ofNat i) v s = .ok () s')
    (j : Fin count.toNat) :
    arrayView s' base count.toNat slot.stride slot.decode j =
      if j.val = i then v else arrayView s base count.toNat slot.stride slot.decode j := by
  unfold arrayView
  by_cases heq : j.val = i
  · simp only [heq, ↓reduceIte]
    exact readElem_writeElem_self slot hf (u64_ofNat_toNat_lt hi) hOk
  · simp only [heq, ↓reduceIte]
    exact readElem_writeElem_ne slot hf (u64_ofNat_toNat_lt hi) (u64_ofNat_toNat_lt j.isLt)
      (u64_ofNat_ne_of_lt hi j.isLt heq) hOk

theorem arrayView_writeElem {α : Type} (slot : TypedArraySlot α)
    {base count : UInt64} (hf : ArraySlotFrame base 0 slot.stride count)
    {i : Nat} (hi : i < count.toNat) {v : α} {s s' : SvmState}
    (hOk : writeElem slot base (UInt64.ofNat i) v s = .ok () s') :
    arrayView s' base count.toNat slot.stride slot.decode =
      ArrayView.set (arrayView s base count.toNat slot.stride slot.decode) ⟨i, hi⟩ v := by
  funext j
  rw [arrayView_writeElem_at slot hf hi hOk j]
  unfold ArrayView.set
  by_cases heq : j = ⟨i, hi⟩
  · subst heq; simp
  · have hne : j.val ≠ i := fun h => heq (Fin.ext h)
    simp [hne, heq]

theorem arraySnapshot_writeElem {α : Type} (slot : TypedArraySlot α)
    {base count : UInt64} (hf : ArraySlotFrame base 0 slot.stride count)
    {i : Nat} (hi : i < count.toNat) {v : α} {s s' : SvmState}
    (hOk : writeElem slot base (UInt64.ofNat i) v s = .ok () s') :
    arraySnapshot s' base count.toNat slot.stride slot.decode =
      (arraySnapshot s base count.toNat slot.stride slot.decode).set i v := by
  apply List.ext_getElem
  · simp [arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < count.toNat := by simpa [arraySnapshot_length] using hj1
    rw [arraySnapshot_getElem _ _ _ _ _ hj, List.getElem_set]
    by_cases heq : i = j
    · subst heq
      simpa [readElem] using readElem_writeElem_self slot hf (u64_ofNat_toNat_lt hi) hOk
    · have hne : j ≠ i := fun h => heq h.symm
      simp only [heq, ↓reduceIte]
      rw [arraySnapshot_getElem _ _ _ _ _ hj]
      exact readElem_writeElem_ne slot hf (u64_ofNat_toNat_lt hi) (u64_ofNat_toNat_lt hj)
        (u64_ofNat_ne_of_lt hi hj hne) hOk

theorem arrayView_eq_of_memEqRange {α : Type}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    {decodeElem : SvmState → Ptr → α}
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {s1 s2 : SvmState} (hEq : memEqRange s1.mem s2.mem base (count * stride)) :
    arrayView s1 base count.toNat stride decodeElem =
      arrayView s2 base count.toNat stride decodeElem := by
  funext j
  unfold arrayView
  apply hLocal (hf.slotAddr_spanValid (u64_ofNat_toNat_lt j.isLt))
  intro x hx
  exact hEq x (hf.inSpan_slotAddr_sub (u64_ofNat_toNat_lt j.isLt) hx)

theorem arraySnapshot_eq_of_memEqRange {α : Type}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    {decodeElem : SvmState → Ptr → α}
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {s1 s2 : SvmState} (hEq : memEqRange s1.mem s2.mem base (count * stride)) :
    arraySnapshot s1 base count.toNat stride decodeElem =
      arraySnapshot s2 base count.toNat stride decodeElem := by
  unfold arraySnapshot
  rw [arrayView_eq_of_memEqRange hf hLocal hEq]

theorem arrayView_eq_of_memStackOr {α : Type}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    {decodeElem : SvmState → Ptr → α}
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {W : Ptr → Prop} {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 W)
    (hDisj : ∀ x, inSpan base (count * stride) x → ¬ W x) :
    arrayView s1 base count.toNat stride decodeElem =
      arrayView s2 base count.toNat stride decodeElem :=
  arrayView_eq_of_memEqRange hf hLocal (hMem.accMemUnchanged hf.array_spanValid hDisj)

theorem arraySnapshot_eq_of_memStackOr {α : Type}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    {decodeElem : SvmState → Ptr → α}
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {W : Ptr → Prop} {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 W)
    (hDisj : ∀ x, inSpan base (count * stride) x → ¬ W x) :
    arraySnapshot s1 base count.toNat stride decodeElem =
      arraySnapshot s2 base count.toNat stride decodeElem := by
  unfold arraySnapshot
  rw [arrayView_eq_of_memStackOr hf hLocal hMem hDisj]

/-! ### 4. Bounded Typed Loop Combinators (`foldSlots`, `forEachSlot`, `findFirstSlot`) -/

/-- Bounded `SolanaM` fold over fixed-stride slots `i = 0 .. count - 1`, passing `(idx, slotAddr base idx stride, acc)`. -/
def foldSlots {α : Type} (base count stride : UInt64)
    (body : UInt64 → Ptr → α → SolanaM α) (init : α) : SolanaM α :=
  forRange count.toNat (fun i acc =>
    let idx := UInt64.ofNat i
    body idx (slotAddr base idx stride) acc) init

/-- Bounded `SolanaM` action over every slot `i = 0 .. count - 1`. -/
def forEachSlot (base count stride : UInt64)
    (body : UInt64 → Ptr → SolanaM Unit) : SolanaM Unit :=
  foldSlots base count stride (fun idx p _ => body idx p) ()

/-- Bounded `SolanaM` first-match scan over slots `i = 0 .. count - 1`.
    Returns `some idx` for the smallest `idx < count` where `pred idx (slotAddr base idx stride)` returns `true`. -/
def findFirstSlot (base count stride : UInt64)
    (pred : UInt64 → Ptr → SolanaM Bool) : SolanaM (Option UInt64) :=
  foldSlots base count stride (fun idx p found =>
    match found with
    | some _ => pure found
    | none   => do
      let ok ← pred idx p
      if ok then pure (some idx) else pure none) none

theorem foldSlots_invariant {α : Type} (base count stride : UInt64)
    (body : UInt64 → Ptr → α → SolanaM α) (init : α)
    (Inv : Nat → α → SvmState → Prop) (s : SvmState)
    (hInit : Inv 0 init s)
    (hStep : ∀ (i : Nat) (a : α) (st : SvmState) (a' : α) (st' : SvmState),
      i < count.toNat → Inv i a st →
      body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) a st = .ok a' st' →
      Inv (i + 1) a' st')
    {res : α} {s' : SvmState}
    (hok : foldSlots base count stride body init s = .ok res s') :
    Inv count.toNat res s' :=
  forRange_preserves_inv count.toNat _ init Inv s hInit hStep hok

theorem foldSlots_pureM {α : Type} {base count stride : UInt64}
    {body : UInt64 → Ptr → α → SolanaM α} {init : α}
    (hb : ∀ idx p a, PureM (body idx p a)) :
    PureM (foldSlots base count stride body init) :=
  forRange_pureM (fun i a => hb (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) a)

theorem foldSlots_writesWithin {α : Type} {base count stride : UInt64}
    {R : Ptr → Prop} {body : UInt64 → Ptr → α → SolanaM α} {init : α}
    (hb : ∀ idx p a, WritesWithin R (body idx p a)) :
    WritesWithin R (foldSlots base count stride body init) :=
  forRange_writesWithin (fun i a => hb (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) a)

theorem foldSlots_memStackOr {α : Type} {base count stride : UInt64}
    {W : Ptr → Prop} {body : UInt64 → Ptr → α → SolanaM α} {init : α}
    (hb : ∀ (i : Nat) (a : α) (s1 : SvmState) (a' : α) (s2 : SvmState),
      i < count.toNat →
      body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) a s1 = .ok a' s2 →
      MemStackOr s1 s2 W)
    {s : SvmState} {res : α} {s' : SvmState}
    (hok : foldSlots base count stride body init s = .ok res s') :
    MemStackOr s s' W :=
  forRange_preserves_memStackOr hb hok

theorem foldSlots_array_memStackOr {α : Type} {base count stride : UInt64}
    (hf : ArraySlotFrame base 0 stride count)
    {body : UInt64 → Ptr → α → SolanaM α} {init : α}
    (hb : ∀ (i : Nat) (a : α) (s1 : SvmState) (a' : α) (s2 : SvmState),
      i < count.toNat →
      body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) a s1 = .ok a' s2 →
      MemStackOr s1 s2 (inSpan (slotAddr base (UInt64.ofNat i) stride) stride))
    {s : SvmState} {res : α} {s' : SvmState}
    (hok : foldSlots base count stride body init s = .ok res s') :
    MemStackOr s s' (inSpan base (count * stride)) :=
  foldSlots_memStackOr
    (fun i a s1 a' s2 hi hOk =>
      (hb i a s1 a' s2 hi hOk).weaken (fun _ hx => hf.inSpan_slotAddr_sub (u64_ofNat_toNat_lt hi) hx))
    hok

theorem foldSlots_preserves_cpiPres {α : Type} {base count stride : UInt64}
    {body : UInt64 → Ptr → α → SolanaM α} {init : α}
    (hb : ∀ i a, i < count.toNat → SvmCpiPres (body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) a)) :
    SvmCpiPres (foldSlots base count stride body init) :=
  forRange_preserves_cpiPres hb

theorem foldSlots_preserves_metaPres {α : Type} {base count stride : UInt64}
    {body : UInt64 → Ptr → α → SolanaM α} {init : α}
    (hb : ∀ i a, i < count.toNat → SvmMetaPres (body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) a)) :
    SvmMetaPres (foldSlots base count stride body init) :=
  forRange_preserves_metaPres hb

/-- Functional equivalence for read-only `foldSlots`: evaluates as `List.foldl` over `List.finRange count.toNat`. -/
theorem foldSlots_pure_eq {α : Type} {base count stride : UInt64}
    {body : UInt64 → Ptr → α → SolanaM α} {init : α}
    (f : Fin count.toNat → α → α)
    (hPure : ∀ i a s r s', i < count.toNat →
      body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) a s = .ok r s' →
      s' = s ∧ ∃ (hi : i < count.toNat), r = f ⟨i, hi⟩ a)
    {s s' : SvmState} {res : α}
    (hok : foldSlots base count stride body init s = .ok res s') :
    s' = s ∧ res = (List.finRange count.toNat).foldl (fun acc i => f i acc) init := by
  have hInv := foldSlots_invariant base count stride body init
    (fun k a st => st = s ∧ a = ((List.finRange count.toNat).take k).foldl (fun acc i => f i acc) init)
    s ⟨rfl, by simp⟩
    (fun i a st a' st' hi ⟨hSt, hAcc⟩ hB => by
      rcases hSt with rfl
      rcases hPure i a st a' st' hi hB with ⟨rfl, _, rfl⟩
      refine ⟨rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [hAcc])
    hok
  simpa [List.take_of_length_le (by simp : (List.finRange count.toNat).length ≤ count.toNat)] using hInv

theorem forEachSlot_invariant (base count stride : UInt64)
    (body : UInt64 → Ptr → SolanaM Unit)
    (Inv : Nat → SvmState → Prop) (s : SvmState)
    (hInit : Inv 0 s)
    (hStep : ∀ (i : Nat) (st st' : SvmState), i < count.toNat → Inv i st →
      body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) st = .ok () st' → Inv (i + 1) st')
    {s' : SvmState} (hok : forEachSlot base count stride body s = .ok () s') :
    Inv count.toNat s' :=
  foldSlots_invariant base count stride _ () (fun k _ st => Inv k st) s hInit
    (fun i _ st _ st' hi hI hB => hStep i st st' hi hI hB) hok

theorem forEachSlot_memStackOr {base count stride : UInt64}
    {W : Ptr → Prop} {body : UInt64 → Ptr → SolanaM Unit}
    (hb : ∀ (i : Nat) (s1 s2 : SvmState), i < count.toNat →
      body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) s1 = .ok () s2 → MemStackOr s1 s2 W)
    {s s' : SvmState} (hok : forEachSlot base count stride body s = .ok () s') :
    MemStackOr s s' W :=
  foldSlots_memStackOr (fun i _ s1 _ s2 hi hB => hb i s1 s2 hi hB) hok

theorem forEachSlot_array_memStackOr {base count stride : UInt64}
    (hf : ArraySlotFrame base 0 stride count)
    {body : UInt64 → Ptr → SolanaM Unit}
    (hb : ∀ (i : Nat) (s1 s2 : SvmState), i < count.toNat →
      body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) s1 = .ok () s2 →
      MemStackOr s1 s2 (inSpan (slotAddr base (UInt64.ofNat i) stride) stride))
    {s s' : SvmState} (hok : forEachSlot base count stride body s = .ok () s') :
    MemStackOr s s' (inSpan base (count * stride)) :=
  foldSlots_array_memStackOr hf (fun i _ s1 _ s2 hi hB => hb i s1 s2 hi hB) hok

theorem forEachSlot_preserves_cpiPres {base count stride : UInt64}
    {body : UInt64 → Ptr → SolanaM Unit}
    (hb : ∀ i, i < count.toNat → SvmCpiPres (body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride))) :
    SvmCpiPres (forEachSlot base count stride body) :=
  foldSlots_preserves_cpiPres (fun i _ hi => hb i hi)

theorem forEachSlot_preserves_metaPres {base count stride : UInt64}
    {body : UInt64 → Ptr → SolanaM Unit}
    (hb : ∀ i, i < count.toNat → SvmMetaPres (body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride))) :
    SvmMetaPres (forEachSlot base count stride body) :=
  foldSlots_preserves_metaPres (fun i _ hi => hb i hi)

/-- Per-element functional transformation theorem for `forEachSlot`:
    if each iteration `i` updates slot `i` by `f i` while leaving all other slots `j ≠ i` unchanged,
    then the post-state `arrayView` equals `fun j => f j.val (preView j)` (and `arraySnapshot` is mapped). -/
theorem forEachSlot_updates_arrayView {α : Type}
    {base count stride : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {s1 s2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange s1.mem s2.mem p stride → decodeElem s1 p = decodeElem s2 p)
    {body : UInt64 → Ptr → SolanaM Unit} (f : Nat → α → α)
    (hStep : ∀ (i : Nat) (s1 s2 : SvmState), i < count.toNat →
      body (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) s1 = .ok () s2 →
      MemStackOr s1 s2 (inSpan (slotAddr base (UInt64.ofNat i) stride) stride) ∧
      decodeElem s2 (slotAddr base (UInt64.ofNat i) stride) =
        f i (decodeElem s1 (slotAddr base (UInt64.ofNat i) stride)))
    {s s' : SvmState} (hok : forEachSlot base count stride body s = .ok () s') :
    (∀ j : Fin count.toNat,
      arrayView s' base count.toNat stride decodeElem j =
        f j.val (arrayView s base count.toNat stride decodeElem j)) ∧
    arraySnapshot s' base count.toNat stride decodeElem =
      (List.finRange count.toNat).map (fun j => f j.val (arrayView s base count.toNat stride decodeElem j)) := by
  have hInv := forEachSlot_invariant base count stride body
    (fun k st => ∀ j : Fin count.toNat,
      arrayView st base count.toNat stride decodeElem j =
        if j.val < k then f j.val (arrayView s base count.toNat stride decodeElem j)
        else arrayView s base count.toNat stride decodeElem j)
    s (fun j => by simp)
    (fun i s1 s2 hi hI hB => by
      have ⟨hMem, hUpd⟩ := hStep i s1 s2 hi hB
      intro j
      unfold arrayView at hI ⊢
      by_cases hij : j.val = i
      · have hLtSucc : j.val < i + 1 := by omega
        have hNotLt : ¬ j.val < i := by omega
        have hPre := hI j
        simp only [hNotLt, ↓reduceIte] at hPre
        rw [hij, hUpd]; simp only [Nat.lt_succ_self, ↓reduceIte]
        exact congrArg (f i) (by simpa [hij] using hPre)
      · have hPres : decodeElem s2 (slotAddr base (UInt64.ofNat j.val) stride) =
            decodeElem s1 (slotAddr base (UInt64.ofNat j.val) stride) :=
          hLocal (hf.slotAddr_spanValid (u64_ofNat_toNat_lt j.isLt))
            (memEqRange_symm (slotMemStackOr_preserves_other_slot hf
              (u64_ofNat_toNat_lt hi) (u64_ofNat_toNat_lt j.isLt) (u64_ofNat_ne_of_lt hi j.isLt hij) hMem))
        rw [hPres, hI j]
        have hIff : j.val < i + 1 ↔ j.val < i := by omega
        simp only [hIff])
    hok
  have hView : ∀ j : Fin count.toNat,
      arrayView s' base count.toNat stride decodeElem j =
        f j.val (arrayView s base count.toNat stride decodeElem j) := fun j => by
    have h := hInv j; simp [j.isLt] at h; exact h
  refine ⟨hView, ?_⟩
  apply List.ext_getElem
  · simp [arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < count.toNat := by simpa [arraySnapshot_length] using hj1
    rw [arraySnapshot_getElem _ _ _ _ _ hj]
    simpa [arrayView] using hView ⟨j, hj⟩

theorem findFirstSlot_pureM {base count stride : UInt64}
    {pred : UInt64 → Ptr → SolanaM Bool}
    (hp : ∀ idx p, PureM (pred idx p)) :
    PureM (findFirstSlot base count stride pred) := by
  apply foldSlots_pureM
  intro idx p found
  cases found with
  | some _ => exact PureM.pure _
  | none =>
    apply PureM.bind (hp idx p)
    intro ok
    by_cases h : ok = true <;> simp [h, PureM.pure]

theorem findFirstSlot_cpiPres {base count stride : UInt64}
    {pred : UInt64 → Ptr → SolanaM Bool}
    (hp : ∀ i, i < count.toNat → SvmCpiPres (pred (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride))) :
    SvmCpiPres (findFirstSlot base count stride pred) := by
  apply foldSlots_preserves_cpiPres
  intro i found hi
  cases found with
  | some _ => exact SvmCpiPres.pure _
  | none =>
    apply SvmCpiPres.bind (hp i hi)
    intro ok
    by_cases h : ok = true <;> simp [h, SvmCpiPres.pure]

theorem findFirstSlot_metaPres {base count stride : UInt64}
    {pred : UInt64 → Ptr → SolanaM Bool}
    (hp : ∀ i, i < count.toNat → SvmMetaPres (pred (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride))) :
    SvmMetaPres (findFirstSlot base count stride pred) := by
  apply foldSlots_preserves_metaPres
  intro i found hi
  cases found with
  | some _ => exact SvmMetaPres.pure _
  | none =>
    apply SvmMetaPres.bind (hp i hi)
    intro ok
    by_cases h : ok = true <;> simp [h, SvmMetaPres.pure]

/-- Complete specification of `findFirstSlot`: returns the smallest index `idx < count`
    satisfying pure predicate `P`, or `none` if no slot satisfies `P`. -/
theorem findFirstSlot_spec {base count stride : UInt64}
    {pred : UInt64 → Ptr → SolanaM Bool}
    (P : UInt64 → Ptr → SvmState → Prop)
    (hp : ∀ (i : Nat) (st : SvmState) (b : Bool) (st' : SvmState), i < count.toNat →
      pred (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) st = .ok b st' →
      st' = st ∧ (b = true ↔ P (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) stride) st))
    {s s' : SvmState} {res : Option UInt64}
    (hok : findFirstSlot base count stride pred s = .ok res s') :
    s' = s ∧
    (∀ idx, res = some idx →
      idx.toNat < count.toNat ∧ idx = UInt64.ofNat idx.toNat ∧
      P idx (slotAddr base idx stride) s ∧
      ∀ j : Nat, j < idx.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) ∧
    (res = none →
      ∀ j : Nat, j < count.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) := by
  unfold findFirstSlot at hok
  have hInv := foldSlots_invariant base count stride _ none
    (fun k found st => st = s ∧
      (∀ idx, found = some idx →
        idx.toNat < k ∧ idx = UInt64.ofNat idx.toNat ∧
        P idx (slotAddr base idx stride) s ∧
        ∀ j : Nat, j < idx.toNat → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s) ∧
      (found = none →
        ∀ j : Nat, j < k → ¬ P (UInt64.ofNat j) (slotAddr base (UInt64.ofNat j) stride) s))
    s ⟨rfl, fun _ h => by simp at h, fun _ j hj => by omega⟩
    (fun i found st a' st' hi ⟨hSt, hSome, hNone⟩ hStep => by
      rcases hSt with rfl
      cases found with
      | some idx0 =>
        simp only [pure_ok_iff] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        refine ⟨rfl, fun idx hEq => ?_, fun hEq => by simp at hEq⟩
        cases hEq
        rcases hSome idx0 rfl with ⟨hLt, hE, hP, hMin⟩
        exact ⟨Nat.lt_trans hLt (Nat.lt_succ_self _), hE, hP, hMin⟩
      | none =>
        rcases (bind_ok_iff ..).mp hStep with ⟨b, s1, hPred, hTail⟩
        rcases hp i st b s1 hi hPred with ⟨rfl, hPIff⟩
        by_cases hb : b = true
        · simp only [hb, ↓reduceIte, pure_ok_iff] at hTail
          rcases hTail with ⟨rfl, rfl⟩
          have hiN : (UInt64.ofNat i).toNat = i := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi count.toNat_lt)]
          refine ⟨rfl, fun idx hEq => ?_, fun hEq => by simp at hEq⟩
          cases hEq
          refine ⟨by rw [hiN]; exact Nat.lt_succ_self _, by rw [hiN], hPIff.mp hb, ?_⟩
          intro j hj; rw [hiN] at hj; exact hNone rfl j hj
        · have hbF : b = false := Bool.eq_false_iff.mpr hb
          simp only [hbF, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hTail
          rcases hTail with ⟨rfl, rfl⟩
          refine ⟨rfl, fun _ hEq => by simp at hEq, fun _ j hj => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt | rfl
          · exact hNone rfl j hLt
          · intro hP; exact hb (hPIff.mpr hP))
    hok
  exact hInv

/-! ### 5. Smoke Test: 16-Slot Array of 64-Byte Structs (`legs[16]`) -/

private structure SampleLeg where
  owner  : Pubkey
  qty    : UInt64
  active : UInt8
  deriving DecidableEq

private def decodeSampleLeg (s : SvmState) (p : Ptr) : SampleLeg :=
  ⟨readPubkey s p, s.readU64 (p + 32), s.readU8 (p + 40)⟩

private def bumpLegQty (delta : UInt64) (_idx : UInt64) (p : Ptr) : SolanaM Unit := do
  let act ← loadU8 p 40
  if act == 1 then
    let q ← loadU64 p 32
    let q' ← checkedAdd64 q delta
    storeU64 p 32 q'
  else pure ()

private def isLegActive (_idx : UInt64) (p : Ptr) : SolanaM Bool := do
  let act ← loadU8 p 40
  return (act == 1)

private theorem decodeSampleLeg_local {s1 s2 : SvmState} {p : Ptr}
    (hv : SpanValid p 64) (h : memEqRange s1.mem s2.mem p 64) :
    decodeSampleLeg s1 p = decodeSampleLeg s2 p := by
  have hU64 : ∀ (off : UInt64), off.toNat + 8 ≤ 64 → s1.readU64 (p + off) = s2.readU64 (p + off) := fun off ho =>
    readU64_eq_of_mem_agree (hv.field_noWrap ho).2.1
      (fun x hx => h x (hv.inSpanNat_sub ho hx))
  have hPk : readPubkey s1 p = readPubkey s2 p := by
    unfold readPubkey
    rw [show p = p + 0 from (u64_add_0 p).symm, hU64 0 (by decide), u64_add_0,
        hU64 8 (by decide), hU64 16 (by decide), hU64 24 (by decide)]
  have hAct : s1.readU8 (p + 40) = s2.readU8 (p + 40) :=
    h (p + 40) (hv.inSpan_sub (off := 40) (w := 1) (by decide) ⟨Nat.le_refl _, by rw [show (1 : UInt64).toNat = 1 from rfl]; omega⟩)
  unfold decodeSampleLeg; rw [hPk, hU64 32 (by decide), hAct]

private theorem bumpLegQty_step (delta : UInt64) (p : Ptr) (hv : SpanValid p 64) (s1 s2 : SvmState)
    (hOk : bumpLegQty delta 0 p s1 = .ok () s2) :
    MemStackOr s1 s2 (inSpan p 64) ∧
    decodeSampleLeg s2 p =
      (let leg := decodeSampleLeg s1 p
       if leg.active = 1 then { leg with qty := leg.qty + delta } else leg) := by
  unfold bumpLegQty at hOk; svm_peel hOk
  by_cases hA : s1.readU8 (p + 40) == 1
  · simp only [hA, ↓reduceIte] at hOk; svm_peels hOk; cases hOk
    have hW := StructMemWrites.writeU64 s1 p 32 (s1.readU64 (p + 32) + delta) (hv.field_noWrap (off := 32) (w := 8) (by decide)).2.1
    have hMem : MemStackOr s1 _ (inSpan p 64) :=
      MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by simp at hg; subst hg; exact hv.inSpan_sub (by decide) hx) hW
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hPk := readPubkey_writeU64_field_disj s1 p 0 32 (s1.readU64 (p + 32) + delta) (by decide) (by have := hv.2; omega) (by have := hv.2; omega)
    have hAct := readU8_writeU64_field_disj s1 p 40 32 (s1.readU64 (p + 32) + delta) (by decide) (by have := hv.2; omega) (by have := hv.2; omega)
    refine ⟨hMem, ?_⟩
    simp only [decodeSampleLeg, beq_iff_eq.mp hA, ↓reduceIte, u64_add_0] at hPk ⊢
    rw [hPk, hAct, SvmState.readU64_writeU64_same, beq_iff_eq.mp hA]
  · simp only [hA, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hOk
    rcases hOk with ⟨_, rfl⟩
    exact ⟨MemStackOr.refl _ _, by simp [decodeSampleLeg, show s2.readU8 (p + 40) ≠ 1 from fun h => hA (beq_iff_eq.mpr h)]⟩

private theorem bumpLegQty_cpiPres (delta idx p : UInt64) : SvmCpiPres (bumpLegQty delta idx p) := by
  unfold bumpLegQty
  refine SvmCpiPres.bind (SvmCpiPres.loadU8 _ _) fun act => ?_
  by_cases h : (act == 1) = true
  · simp only [h, ↓reduceIte]
    exact SvmCpiPres.bind (SvmCpiPres.loadU64 _ _) fun _ =>
      SvmCpiPres.bind (SvmCpiPres.cadd _ _) fun _ => SvmCpiPres.storeU64 _ _ _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact SvmCpiPres.pure ()

theorem smoke_legs16_scan_and_update (base delta : UInt64) (hf : ArraySlotFrame base 0 64 16)
    (s s1 s2 : SvmState) (found : Option UInt64)
    (hScan : findFirstSlot base 16 64 isLegActive s = .ok found s1)
    (hUpd : forEachSlot base 16 64 (bumpLegQty delta) s1 = .ok () s2) :
    s1 = s ∧
    (∀ j : Fin 16, arrayView s2 base 16 64 decodeSampleLeg j =
      (let leg := arrayView s base 16 64 decodeSampleLeg j
       if leg.active = 1 then { leg with qty := leg.qty + delta } else leg)) ∧
    MemStackOr s s2 (inSpan base (16 * 64)) ∧
    SvmCpiPres (forEachSlot base 16 64 (bumpLegQty delta)) := by
  have ⟨rfl, _⟩ := findFirstSlot_spec (fun _ p st => st.readU8 (p + 40) = 1)
    (fun i st b st' _ hP => by unfold isLegActive at hP; svm_peel hP; rw [pure_ok_iff] at hP; rcases hP with ⟨rfl, rfl⟩; simp) hScan
  have hStep : ∀ i st1 st2, i < 16 → bumpLegQty delta (UInt64.ofNat i) (slotAddr base (UInt64.ofNat i) 64) st1 = .ok () st2 →
      MemStackOr st1 st2 (inSpan (slotAddr base (UInt64.ofNat i) 64) 64) ∧
      decodeSampleLeg st2 (slotAddr base (UInt64.ofNat i) 64) =
        (let leg := decodeSampleLeg st1 (slotAddr base (UInt64.ofNat i) 64)
         if leg.active = 1 then { leg with qty := leg.qty + delta } else leg) := fun i st1 st2 hi hB =>
    bumpLegQty_step delta _ (hf.slotAddr_spanValid (u64_ofNat_toNat_lt hi)) st1 st2 hB
  exact ⟨rfl, (forEachSlot_updates_arrayView (count := 16) (stride := 64) hf decodeSampleLeg decodeSampleLeg_local
    (body := bumpLegQty delta) (fun _ leg => if leg.active = 1 then { leg with qty := leg.qty + delta } else leg) hStep hUpd).1,
    forEachSlot_array_memStackOr hf (fun i st1 st2 hi hB => (hStep i st1 st2 hi hB).1) hUpd,
    forEachSlot_preserves_cpiPres fun _ _ => bumpLegQty_cpiPres _ _ _⟩

end LeanSVM.Verify

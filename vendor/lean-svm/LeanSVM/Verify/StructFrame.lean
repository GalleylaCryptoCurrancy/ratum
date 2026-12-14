/-
  LeanSVM.Verify.StructFrame
  Typed Field-Table Framing (`StructMemWrites`) & Fixed-Stride Array Framing (`ArraySlotFrame`):
    1. `StructMemWrites base allowed s1 s2`: `MemStackOr s1 s2 (inFieldSpans base allowed)`
       with `.refl`, `.trans`, `.weaken`, `.union`, `.to_memStackOr`, primitive store
       constructors (`.storeU8/16/32/64`, `.addU64At`, `.subU64At`, `.pubkeyCopy`, `.write*`),
       and `decide`-friendly read-over-write lemmas (`.readU8/16/32/64/Pubkey_of_disj`).
    2. `ArraySlotFrame base hdrSz stride count`: non-wrapping fixed-stride slot arrays above
       `STACK_MEM_HI`, with `arraySlot_spanValid`, `arraySlot_disj_hdr`, `arraySlot_disj_other`,
       and `arraySlot_write_preserves_hdr*` / `arraySlot_write_preserves_other_slot*`.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.HandlerScaffolding

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Typed Field-Table Write Framing (`StructMemWrites`) -/

/-- `StructMemWrites base allowed s1 s2` asserts that `s2` agrees with `s1` at every address
    outside stack memory `[0, STACK_MEM_HI)` and the field spans `allowed` rooted at `base`. -/
def StructMemWrites (base : Ptr) (allowed : List FieldSpan) (s1 s2 : SvmState) : Prop :=
  MemStackOr s1 s2 (inFieldSpans base allowed)

namespace StructMemWrites

theorem refl (base : Ptr) (allowed : List FieldSpan) (s : SvmState) :
    StructMemWrites base allowed s s :=
  MemStackOr.refl s _

theorem weaken_spans {base : Ptr} {a1 a2 : List FieldSpan} {s1 s2 : SvmState}
    (hSub : ∀ x, inFieldSpans base a1 x → inFieldSpans base a2 x)
    (h : StructMemWrites base a1 s1 s2) : StructMemWrites base a2 s1 s2 :=
  MemStackOr.weaken hSub h

theorem weaken {base : Ptr} {a1 a2 : List FieldSpan} {s1 s2 : SvmState}
    (hSub : ∀ f ∈ a1, f ∈ a2) (h : StructMemWrites base a1 s1 s2) :
    StructMemWrites base a2 s1 s2 :=
  weaken_spans (fun _ ⟨f, hf, hIn⟩ => ⟨f, hSub f hf, hIn⟩) h

theorem trans {base : Ptr} {allowed : List FieldSpan} {s1 s2 s3 : SvmState}
    (h12 : StructMemWrites base allowed s1 s2) (h23 : StructMemWrites base allowed s2 s3) :
    StructMemWrites base allowed s1 s3 :=
  MemStackOr.trans_same h12 h23

theorem union {base : Ptr} {a1 a2 : List FieldSpan} {s1 s2 s3 : SvmState}
    (h12 : StructMemWrites base a1 s1 s2) (h23 : StructMemWrites base a2 s2 s3) :
    StructMemWrites base (a1 ++ a2) s1 s3 :=
  MemStackOr.weaken
    (fun _ h => h.elim (fun ⟨f, hf, hIn⟩ => ⟨f, List.mem_append_left a2 hf, hIn⟩)
                       (fun ⟨f, hf, hIn⟩ => ⟨f, List.mem_append_right a1 hf, hIn⟩))
    (MemStackOr.trans h12 h23)

theorem to_memStackOr {base : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (h : StructMemWrites base allowed s1 s2) : MemStackOr s1 s2 (inFieldSpans base allowed) := h

theorem of_memStackOr_subset {base : Ptr} {allowed : List FieldSpan} {W : Ptr → Prop}
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 W) (hSub : ∀ x, W x → inFieldSpans base allowed x) :
    StructMemWrites base allowed s1 s2 :=
  MemStackOr.weaken hSub hMem

theorem of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) (base : Ptr)
    (allowed : List FieldSpan) {s1 s2 : SvmState} {r : α} (h : m s1 = .ok r s2) :
    StructMemWrites base allowed s1 s2 := by
  rw [hp s1 r s2 h]; exact refl base allowed s1

theorem of_writesWithin_span {α : Type} {m : SolanaM α} {base off sz : UInt64}
    (hw : WritesWithin (inSpan (base + off) sz) m) {s1 s2 : SvmState} {r : α}
    (h : m s1 = .ok r s2) : StructMemWrites base [⟨off, sz⟩] s1 s2 :=
  of_memStackOr_subset (MemStackOr.of_acc_writesWithin hw h)
    (fun _ hx => ⟨⟨off, sz⟩, List.mem_singleton.mpr rfl, hx⟩)

theorem storeU8 {base off : UInt64} {v : UInt8} {s1 s2 : SvmState}
    (h : LeanSVM.storeU8 base off v s1 = .ok () s2) : StructMemWrites base [⟨off, 1⟩] s1 s2 :=
  of_writesWithin_span (WritesWithin.storeU8 base off v) h

theorem storeU16 {base off : UInt64} {v : UInt16} {s1 s2 : SvmState}
    (hNW : (base + off).toNat + 2 ≤ 2 ^ 64)
    (h : LeanSVM.storeU16 base off v s1 = .ok () s2) : StructMemWrites base [⟨off, 2⟩] s1 s2 :=
  of_writesWithin_span (WritesWithin.storeU16 base off v hNW) h

theorem storeU32 {base off : UInt64} {v : UInt32} {s1 s2 : SvmState}
    (hNW : (base + off).toNat + 4 ≤ 2 ^ 64)
    (h : LeanSVM.storeU32 base off v s1 = .ok () s2) : StructMemWrites base [⟨off, 4⟩] s1 s2 :=
  of_writesWithin_span (WritesWithin.storeU32 base off v hNW) h

theorem storeU64 {base off v : UInt64} {s1 s2 : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (h : LeanSVM.storeU64 base off v s1 = .ok () s2) : StructMemWrites base [⟨off, 8⟩] s1 s2 :=
  of_writesWithin_span (WritesWithin.storeU64 base off v hNW) h

theorem addU64At {base off delta r : UInt64} {s1 s2 : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (h : LeanSVM.addU64At base off delta s1 = .ok r s2) : StructMemWrites base [⟨off, 8⟩] s1 s2 :=
  of_writesWithin_span (WritesWithin.addU64At base off delta hNW) h

theorem subU64At {base off delta err r : UInt64} {s1 s2 : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (h : LeanSVM.subU64At base off delta err s1 = .ok r s2) : StructMemWrites base [⟨off, 8⟩] s1 s2 :=
  of_writesWithin_span (WritesWithin.subU64At base off delta err hNW) h

theorem pubkeyCopy {base off src : UInt64} {s1 s2 : SvmState}
    (hNW : (base + off).toNat + 32 ≤ 2 ^ 64)
    (h : LeanSVM.pubkeyCopy (base + off) src s1 = .ok () s2) : StructMemWrites base [⟨off, 32⟩] s1 s2 :=
  of_writesWithin_span (WritesWithin.pubkeyCopy (base + off) src hNW) h

theorem writeU8 (s : SvmState) (base off : UInt64) (v : UInt8) :
    StructMemWrites base [⟨off, 1⟩] s (s.writeU8 (base + off) v) :=
  storeU8 (s1 := s) (s2 := s.writeU8 (base + off) v) rfl

theorem writeU16 (s : SvmState) (base off : UInt64) (v : UInt16)
    (hNW : (base + off).toNat + 2 ≤ 2 ^ 64) :
    StructMemWrites base [⟨off, 2⟩] s (s.writeU16 (base + off) v) :=
  storeU16 hNW (s1 := s) (s2 := s.writeU16 (base + off) v) rfl

theorem writeU32 (s : SvmState) (base off : UInt64) (v : UInt32)
    (hNW : (base + off).toNat + 4 ≤ 2 ^ 64) :
    StructMemWrites base [⟨off, 4⟩] s (s.writeU32 (base + off) v) :=
  storeU32 hNW (s1 := s) (s2 := s.writeU32 (base + off) v) rfl

theorem writeU64 (s : SvmState) (base off v : UInt64)
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64) :
    StructMemWrites base [⟨off, 8⟩] s (s.writeU64 (base + off) v) :=
  storeU64 hNW (s1 := s) (s2 := s.writeU64 (base + off) v) rfl

theorem writePubkey (s : SvmState) (base off : UInt64) (pk : Pubkey)
    (hNW : (base + off).toNat + 32 ≤ 2 ^ 64) :
    StructMemWrites base [⟨off, 32⟩] s (LeanSVM.Verify.writePubkey s (base + off) pk) :=
  of_memStackOr_subset
    (MemStackOr.of_acc_writesWithin (m := fun st => .ok () (LeanSVM.Verify.writePubkey st (base + off) pk))
      (fun st _ st' hok x hx => by
        cases hok; exact mem_writePubkey_outside_span st (base + off) x pk hNW hx) rfl)
    (fun _ hx => ⟨⟨off, 32⟩, List.mem_singleton.mpr rfl, hx⟩)

theorem of_getClockSlot {base : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState} {r : UInt64}
    (hSpLo : 41 ≤ s1.stackSp.toNat) (hSpHi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : LeanSVM.getClockSlot s1 = .ok r s2) : StructMemWrites base allowed s1 s2 := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSub : (s1.stackSp - 40).toNat = s1.stackSp.toNat - 40 := u64_sub_toNat_noWrap (by rw [h40]; omega)
  have hNe : s1.stackSp - 40 ≠ 0 := fun hz => by
    have := congrArg UInt64.toNat hz; rw [hSub] at this; change s1.stackSp.toNat - 40 = 0 at this; omega
  have ⟨_, _, hFrame⟩ := getClockSlot_ok_spec r s1 s2 (by omega) hNe h
  intro x hx; apply hFrame x; intro hin; unfold inSpan at hin
  have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun hlt => hx (Or.inl hlt)
  rw [hSub, h40] at hin; omega

/-! #### 1.1 `decide`-Friendly Disjointness & Read-Over-Write Framing -/

private theorem not_inFieldSpans_of_disj {base sz off w : UInt64} {allowed : List FieldSpan}
    (hv : SpanValid base sz) (hFitR : off.toNat + w.toNat ≤ sz.toNat)
    (hFitA : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hDisj : ∀ g ∈ allowed, off.toNat + w.toNat ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ off.toNat)
    {x : UInt64} (hx : inSpan (base + off) w x) : ¬ inFieldSpans base allowed x := by
  rintro ⟨g, hg, hxg⟩
  have h1 : (base + off).toNat = base.toNat + off.toNat := (hv.field_noWrap hFitR).1
  have h2 : (base + g.off).toNat = base.toNat + g.off.toNat := (hv.field_noWrap (hFitA g hg)).1
  have hgd := hDisj g hg
  unfold inFieldSpan at hxg; unfold inSpan at hxg hx
  rw [h1] at hx; rw [h2] at hxg; omega

theorem memEqRange_of_disj {base sz off w : UInt64} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites base allowed s1 s2) (hv : SpanValid base sz)
    (hFitR : off.toNat + w.toNat ≤ sz.toNat)
    (hFitA : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hDisj : ∀ g ∈ allowed, off.toNat + w.toNat ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ off.toNat) :
    memEqRange s2.mem s1.mem (base + off) w := by
  have hSt := (hv.field_noWrap hFitR).2.2
  intro x hx; apply hW x; rintro (hStack | hFld)
  · unfold inSpan at hx; omega
  · exact not_inFieldSpans_of_disj hv hFitR hFitA hDisj hx hFld

theorem readU8_of_disj {base sz off : UInt64} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites base allowed s1 s2) (hv : SpanValid base sz) (hFitR : off.toNat + 1 ≤ sz.toNat)
    (hFitA : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hDisj : ∀ g ∈ allowed, off.toNat + 1 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ off.toNat) :
    s2.readU8 (base + off) = s1.readU8 (base + off) := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  exact memEqRange_of_disj hW hv (w := 1) (by rw [h1]; exact hFitR) hFitA
    (fun g hg => by rw [h1]; exact hDisj g hg) (base + off) ⟨Nat.le_refl _, by rw [h1]; omega⟩

theorem readU16_of_disj {base sz off : UInt64} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites base allowed s1 s2) (hv : SpanValid base sz) (hFitR : off.toNat + 2 ≤ sz.toNat)
    (hFitA : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hDisj : ∀ g ∈ allowed, off.toNat + 2 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ off.toNat) :
    s2.readU16 (base + off) = s1.readU16 (base + off) :=
  readU16_eq_of_memEqRange (hv.field_noWrap hFitR).2.1 (memEqRange_of_disj hW hv (w := 2) hFitR hFitA hDisj)

theorem readU32_of_disj {base sz off : UInt64} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites base allowed s1 s2) (hv : SpanValid base sz) (hFitR : off.toNat + 4 ≤ sz.toNat)
    (hFitA : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hDisj : ∀ g ∈ allowed, off.toNat + 4 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ off.toNat) :
    s2.readU32 (base + off) = s1.readU32 (base + off) :=
  readU32_eq_of_memEqRange (hv.field_noWrap hFitR).2.1 (memEqRange_of_disj hW hv (w := 4) hFitR hFitA hDisj)

theorem readU64_of_disj {base sz off : UInt64} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites base allowed s1 s2) (hv : SpanValid base sz) (hFitR : off.toNat + 8 ≤ sz.toNat)
    (hFitA : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hDisj : ∀ g ∈ allowed, off.toNat + 8 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ off.toNat) :
    s2.readU64 (base + off) = s1.readU64 (base + off) :=
  readU64_eq_of_memEqRange (hv.field_noWrap hFitR).2.1 (memEqRange_of_disj hW hv (w := 8) hFitR hFitA hDisj)

theorem readPubkey_of_disj {base sz off : UInt64} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites base allowed s1 s2) (hv : SpanValid base sz) (hFitR : off.toNat + 32 ≤ sz.toNat)
    (hFitA : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hDisj : ∀ g ∈ allowed, off.toNat + 32 ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ off.toNat) :
    readPubkey s2 (base + off) = readPubkey s1 (base + off) :=
  readPubkey_eq_of_memEqRange (hv.field_noWrap hFitR).2.1 (memEqRange_of_disj hW hv (w := 32) hFitR hFitA hDisj)

theorem forall_disj_of_disjointList {f : FieldSpan} {allowed : List FieldSpan}
    (hd : FieldSpan.disjointList f allowed = true) :
    ∀ g ∈ allowed, f.off.toNat + f.size.toNat ≤ g.off.toNat ∨ g.off.toNat + g.size.toNat ≤ f.off.toNat := by
  intro g hg; have h1 := List.all_eq_true.mp hd g hg; unfold FieldSpan.disjoint at h1
  rwa [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1

end StructMemWrites

/-! ### 2. Fixed-Stride Array Framing (`ArraySlotFrame`) -/

/-- Valid fixed-stride slot array `[base, base + hdrSz + count * stride)` strictly above
    stack memory `[0, STACK_MEM_HI)` without 64-bit address wrap. -/
structure ArraySlotFrame (base hdrSz stride count : UInt64) : Prop where
  aboveStack : STACK_MEM_HI.toNat ≤ base.toNat
  noWrap     : base.toNat + hdrSz.toNat + count.toNat * stride.toNat < 2 ^ 64

/-- Pointer to slot `idx` in a fixed-stride array starting after `hdrSz` bytes. -/
def arraySlotPtr (base hdrSz stride idx : UInt64) : Ptr :=
  base + hdrSz + idx * stride

namespace ArraySlotFrame

theorem hdr_spanValid {base hdrSz stride count : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) : SpanValid base hdrSz :=
  ⟨hf.aboveStack, by have := hf.noWrap; omega⟩

theorem slotPtr_toNat {base hdrSz stride count idx : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat) :
    (arraySlotPtr base hdrSz stride idx).toNat = base.toNat + hdrSz.toNat + idx.toNat * stride.toNat := by
  have hnw := hf.noWrap
  have hMulLe : idx.toNat * stride.toNat ≤ count.toNat * stride.toNat :=
    Nat.mul_le_mul_right stride.toNat (Nat.le_of_lt hi)
  have hMul : (idx * stride).toNat = idx.toNat * stride.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hBH : (base + hdrSz).toNat = base.toNat + hdrSz.toNat := u64_add_toNat_noWrap (by omega)
  unfold arraySlotPtr; rw [u64_add_toNat_noWrap (by rw [hBH, hMul]; omega), hBH, hMul]

theorem slotPtr_assoc (base hdrSz stride idx : UInt64) :
    arraySlotPtr base hdrSz stride idx = base + (hdrSz + idx * stride) :=
  u64_add_assoc base hdrSz (idx * stride)

theorem arraySlot_spanValid {base hdrSz stride count idx : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat) :
    SpanValid (arraySlotPtr base hdrSz stride idx) stride := by
  have hp := hf.slotPtr_toNat hi; have hnw := hf.noWrap
  have hStep : (idx.toNat + 1) * stride.toNat ≤ count.toNat * stride.toNat := Nat.mul_le_mul_right stride.toNat hi
  have hEq : idx.toNat * stride.toNat + stride.toNat = (idx.toNat + 1) * stride.toNat := by rw [Nat.add_mul, Nat.one_mul]
  exact ⟨by have := hf.aboveStack; omega, by rw [hp]; omega⟩

theorem arraySlot_disj_hdr {base hdrSz stride count idx : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat) :
    spansDisjoint base hdrSz (arraySlotPtr base hdrSz stride idx) stride := by
  rw [spansDisjoint, hf.slotPtr_toNat hi]; left; omega

theorem arraySlot_disj_other {base hdrSz stride count i j : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j) :
    spansDisjoint (arraySlotPtr base hdrSz stride i) stride (arraySlotPtr base hdrSz stride j) stride := by
  have hpi := hf.slotPtr_toNat hi; have hpj := hf.slotPtr_toNat hj
  have hneN : i.toNat ≠ j.toNat := fun h => hne (UInt64.toNat_inj.mp h)
  unfold spansDisjoint; rw [hpi, hpj]
  rcases Nat.lt_or_gt_of_ne hneN with hlt | hgt
  · left; have hLe : (i.toNat + 1) * stride.toNat ≤ j.toNat * stride.toNat :=
      Nat.mul_le_mul_right stride.toNat hlt; rw [Nat.add_mul, Nat.one_mul] at hLe; omega
  · right; have hLe : (j.toNat + 1) * stride.toNat ≤ i.toNat * stride.toNat :=
      Nat.mul_le_mul_right stride.toNat hgt; rw [Nat.add_mul, Nat.one_mul] at hLe; omega

theorem structWrites_in_slot {base hdrSz stride count idx : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat)
    {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites (arraySlotPtr base hdrSz stride idx) allowed s1 s2)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ stride.toNat) :
    MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride idx) stride) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => (hf.arraySlot_spanValid hi).inSpan_sub (hFit g hg) hx) hW

theorem arraySlot_write_preserves_hdr {base hdrSz stride count idx : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride idx) stride)) :
    AccMemUnchanged s1 s2 base hdrSz :=
  hMem.accMemUnchanged hf.hdr_spanValid
    (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm (hf.arraySlot_disj_hdr hi)) hx)

theorem arraySlot_write_preserves_hdr_struct {base hdrSz stride count idx : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat)
    {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites (arraySlotPtr base hdrSz stride idx) allowed s1 s2)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ stride.toNat) :
    AccMemUnchanged s1 s2 base hdrSz :=
  hf.arraySlot_write_preserves_hdr hi (hf.structWrites_in_slot hi hW hFit)

theorem arraySlot_write_preserves_other_slot {base hdrSz stride count i j : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride i) stride)) :
    AccMemUnchanged s1 s2 (arraySlotPtr base hdrSz stride j) stride :=
  hMem.accMemUnchanged (hf.arraySlot_spanValid hj)
    (fun _ hx => not_inSpan_of_spansDisjoint (hf.arraySlot_disj_other hi hj hne) hx)

theorem arraySlot_write_preserves_other_slot_struct {base hdrSz stride count i j : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hW : StructMemWrites (arraySlotPtr base hdrSz stride i) allowed s1 s2)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ stride.toNat) :
    AccMemUnchanged s1 s2 (arraySlotPtr base hdrSz stride j) stride :=
  hf.arraySlot_write_preserves_other_slot hi hj hne (hf.structWrites_in_slot hi hW hFit)

theorem arraySlot_write_preserves_hdr_readU8 {base hdrSz stride count idx off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride idx) stride))
    (hfit : off.toNat + 1 ≤ hdrSz.toNat) : s2.readU8 (base + off) = s1.readU8 (base + off) :=
  ((hf.arraySlot_write_preserves_hdr hi hMem).readU8 hf.hdr_spanValid hfit).symm

theorem arraySlot_write_preserves_hdr_readU16 {base hdrSz stride count idx off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride idx) stride))
    (hfit : off.toNat + 2 ≤ hdrSz.toNat) : s2.readU16 (base + off) = s1.readU16 (base + off) :=
  ((hf.arraySlot_write_preserves_hdr hi hMem).readU16 hf.hdr_spanValid hfit).symm

theorem arraySlot_write_preserves_hdr_readU32 {base hdrSz stride count idx off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride idx) stride))
    (hfit : off.toNat + 4 ≤ hdrSz.toNat) : s2.readU32 (base + off) = s1.readU32 (base + off) :=
  ((hf.arraySlot_write_preserves_hdr hi hMem).readU32 hf.hdr_spanValid hfit).symm

theorem arraySlot_write_preserves_hdr_readU64 {base hdrSz stride count idx off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride idx) stride))
    (hfit : off.toNat + 8 ≤ hdrSz.toNat) : s2.readU64 (base + off) = s1.readU64 (base + off) :=
  ((hf.arraySlot_write_preserves_hdr hi hMem).readU64 hf.hdr_spanValid hfit).symm

theorem arraySlot_write_preserves_hdr_readPubkey {base hdrSz stride count idx off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count) (hi : idx.toNat < count.toNat)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride idx) stride))
    (hfit : off.toNat + 32 ≤ hdrSz.toNat) : readPubkey s2 (base + off) = readPubkey s1 (base + off) :=
  ((hf.arraySlot_write_preserves_hdr hi hMem).readPubkey hf.hdr_spanValid hfit).symm

theorem arraySlot_write_preserves_other_slot_readU8 {base hdrSz stride count i j off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride i) stride))
    (hfit : off.toNat + 1 ≤ stride.toNat) :
    s2.readU8 (arraySlotPtr base hdrSz stride j + off) = s1.readU8 (arraySlotPtr base hdrSz stride j + off) :=
  ((hf.arraySlot_write_preserves_other_slot hi hj hne hMem).readU8 (hf.arraySlot_spanValid hj) hfit).symm

theorem arraySlot_write_preserves_other_slot_readU16 {base hdrSz stride count i j off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride i) stride))
    (hfit : off.toNat + 2 ≤ stride.toNat) :
    s2.readU16 (arraySlotPtr base hdrSz stride j + off) = s1.readU16 (arraySlotPtr base hdrSz stride j + off) :=
  ((hf.arraySlot_write_preserves_other_slot hi hj hne hMem).readU16 (hf.arraySlot_spanValid hj) hfit).symm

theorem arraySlot_write_preserves_other_slot_readU32 {base hdrSz stride count i j off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride i) stride))
    (hfit : off.toNat + 4 ≤ stride.toNat) :
    s2.readU32 (arraySlotPtr base hdrSz stride j + off) = s1.readU32 (arraySlotPtr base hdrSz stride j + off) :=
  ((hf.arraySlot_write_preserves_other_slot hi hj hne hMem).readU32 (hf.arraySlot_spanValid hj) hfit).symm

theorem arraySlot_write_preserves_other_slot_readU64 {base hdrSz stride count i j off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride i) stride))
    (hfit : off.toNat + 8 ≤ stride.toNat) :
    s2.readU64 (arraySlotPtr base hdrSz stride j + off) = s1.readU64 (arraySlotPtr base hdrSz stride j + off) :=
  ((hf.arraySlot_write_preserves_other_slot hi hj hne hMem).readU64 (hf.arraySlot_spanValid hj) hfit).symm

theorem arraySlot_write_preserves_other_slot_readPubkey {base hdrSz stride count i j off : UInt64}
    (hf : ArraySlotFrame base hdrSz stride count)
    (hi : i.toNat < count.toNat) (hj : j.toNat < count.toNat) (hne : i ≠ j)
    {s1 s2 : SvmState} (hMem : MemStackOr s1 s2 (inSpan (arraySlotPtr base hdrSz stride i) stride))
    (hfit : off.toNat + 32 ≤ stride.toNat) :
    readPubkey s2 (arraySlotPtr base hdrSz stride j + off) =
      readPubkey s1 (arraySlotPtr base hdrSz stride j + off) :=
  ((hf.arraySlot_write_preserves_other_slot hi hj hne hMem).readPubkey (hf.arraySlot_spanValid hj) hfit).symm

end ArraySlotFrame

end LeanSVM.Verify

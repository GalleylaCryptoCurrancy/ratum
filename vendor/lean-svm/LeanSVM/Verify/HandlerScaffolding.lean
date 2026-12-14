/-
  LeanSVM.Verify.HandlerScaffolding
  Contract-agnostic SVM handler memory, cursor-advance, trace-invariant, and
  N-bucket conservation scaffolding for downstream Solana program proofs:
    1. `SpanValid`: non-wrapping account-memory spans strictly above `STACK_MEM_HI`,
       with `SpanValid.field_noWrap`, `SpanValid.subspan`, `SpanValid.inSpan_sub`,
       and `FieldSpan` / cross-span disjointness helpers.
    2. `MemStackOr` & `AccMemUnchanged`: stack-or-footprint write frames,
       span-level account-memory agreement, transitivity, framing, and
       `readU8`/`readU16`/`readU32`/`readU64`/`readPubkey` agreement lemmas
       (`readU8_eq_of_mem_agree`, `readU32_eq_of_mem_agree`,
       `readU64_eq_of_mem_agree`, `readPubkey_eq_of_mem_agree`).
    3. Cursor-advance combinator `bind_nextCursor_at_ok` (eliminating repeated
       `nextCursor` bind-peeling boilerplate across multi-account handlers).
    4. Generic `RelTrace` invariant-lift combinators (`RelTrace.inv_of_step_inv`,
       `RelTrace.inv_of_guarded_step_inv`, `RelTrace.inv_rel_of_step`).
    5. Generic N-bucket conservation combinator `BucketConserved` and
       `BucketConserved.preserved_of_delta`.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.HandlerFootprint
import LeanSVM.Verify.ProgramTrace
import LeanSVM.Verify.ProRata

namespace LeanSVM.Verify

open LeanSVM
open LeanSVM.Verify.DoStep

/-! ===========================================================================
    SECTION 1: NON-WRAPPING ACCOUNT-MEMORY SPANS (`SpanValid`)
    =========================================================================== -/

/-- Valid account-memory span `[base, base + sz)` strictly above stack memory without 64-bit wrap. -/
def SpanValid (base sz : UInt64) : Prop :=
  STACK_MEM_HI.toNat ≤ base.toNat ∧ base.toNat + sz.toNat < 2 ^ 64

theorem SpanValid.mono {base sz1 sz2 : UInt64}
    (hle : sz1.toNat ≤ sz2.toNat) (hv : SpanValid base sz2) : SpanValid base sz1 :=
  ⟨hv.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left hle base.toNat) hv.2⟩

/-- Any fitting field `[base + off, base + off + w)` inside a `SpanValid` span
    does not wrap 64-bit arithmetic and stays at or above `STACK_MEM_HI`. -/
theorem SpanValid.field_noWrap {base sz off : UInt64} {w : Nat}
    (hv : SpanValid base sz) (hfit : off.toNat + w ≤ sz.toNat) :
    (base + off).toNat = base.toNat + off.toNat ∧
    (base + off).toNat + w ≤ 2 ^ 64 ∧
    STACK_MEM_HI.toNat ≤ (base + off).toNat := by
  have h1 : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by have := hv.2; omega)
  exact ⟨h1, by have := hv.2; omega, by have := hv.1; omega⟩

/-- A fitting subspan `[base + off, base + off + subSz)` of a `SpanValid` span is `SpanValid`. -/
theorem SpanValid.subspan {base sz off subSz : UInt64}
    (hv : SpanValid base sz) (hfit : off.toNat + subSz.toNat ≤ sz.toNat) :
    SpanValid (base + off) subSz := by
  have ⟨hAdd, _, hSt⟩ := hv.field_noWrap hfit
  exact ⟨hSt, by rw [hAdd]; have := hv.2; omega⟩

theorem SpanValid.inSpan_sub {base sz off w x : UInt64}
    (hv : SpanValid base sz) (hfit : off.toNat + w.toNat ≤ sz.toNat)
    (hx : inSpan (base + off) w x) : inSpan base sz x := by
  by_cases hw : w.toNat = 0
  · unfold inSpan at hx; omega
  · exact DoStep.inSpan_offset_sub_nat (by have := hv.2; omega) hfit hx

theorem SpanValid.inSpanNat_sub {base sz off x : UInt64} {w : Nat}
    (hv : SpanValid base sz) (hfit : off.toNat + w ≤ sz.toNat)
    (hx : inSpanNat (base + off) w x) : inSpan base sz x := by
  have ⟨hAdd, _, _⟩ := hv.field_noWrap hfit
  unfold inSpanNat at hx
  unfold inSpan
  rw [hAdd] at hx
  omega

theorem SpanValid.field_disj {base sz off1 w1 off2 w2 x : UInt64}
    (hv : SpanValid base sz)
    (h1 : off1.toNat + w1.toNat ≤ sz.toNat) (h2 : off2.toNat + w2.toNat ≤ sz.toNat)
    (hd : FieldSpan.disjoint ⟨off1, w1⟩ ⟨off2, w2⟩ = true)
    (hx : inSpan (base + off1) w1 x) : ¬ inSpan (base + off2) w2 x := by
  have hsd := FieldSpan.disjoint_sound (f1 := ⟨off1, w1⟩) (f2 := ⟨off2, w2⟩) (base := base) hd
    (by dsimp only; have := hv.2; omega) (by dsimp only; have := hv.2; omega)
  exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hsd) hx

theorem SpanValid.disj_other {b1 l1 o1 w1 b2 l2 o2 w2 x : UInt64}
    (hv1 : SpanValid b1 l1) (hv2 : SpanValid b2 l2)
    (h1 : o1.toNat + w1.toNat ≤ l1.toNat) (h2 : o2.toNat + w2.toNat ≤ l2.toNat)
    (hd : spansDisjoint b1 l1 b2 l2)
    (hx : inSpan (b1 + o1) w1 x) : ¬ inSpan (b2 + o2) w2 x := fun hx2 =>
  not_inSpan_of_spansDisjoint hd (hv2.inSpan_sub h2 hx2) (hv1.inSpan_sub h1 hx)

/-- Every non-duplicate account slot's data buffer under `ValidSerializedInput` is `SpanValid`. -/
theorem ValidSerializedInput.slot_dataSpanValid {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {k : Nat} (hk : k < accs.length) (hnd : (accs[k]'hk).isDup = false) :
    SpanValid (AccountView.dataPtr (accPtr input accs k)) (accs[k]'hk).dataLen := by
  have hslot := hv.slotsValid k hk
  unfold ValidAccSlot at hslot
  simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hTot := accOffsetNat_add_stride_le_total hk
  have hStride : (accs[k]'hk).stride.toNat =
      ((accs[k]'hk).dataLen + ABI.accStrideRoundAdd &&& ABI.align8Mask).toNat := by
    simp [SerializedAccSpec.stride, hnd]
  have hBnd := accStride_bounds (accs[k]'hk).dataLen hslot.2.2.2.2.2.2.2.2
  have hNoWrap := hv.noWrap
  have hLo := hv.aboveAccLo
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hDataAdd : (AccountView.dataPtr (accPtr input accs k)).toNat =
      (accPtr input accs k).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by rw [h88]; omega), h88]
  exact ⟨by rw [hDataAdd]; omega, by rw [hDataAdd]; omega⟩

/-! ===========================================================================
    SECTION 2: `MemStackOr`, `AccMemUnchanged`, FRAMING & READBACK AGREEMENT
    =========================================================================== -/

/-- Region combining stack memory `[0, STACK_MEM_HI)` with a write-footprint predicate `writes`. -/
def stackOrRegion (writes : Ptr → Prop) : Ptr → Prop :=
  fun x => x.toNat < STACK_MEM_HI.toNat ∨ writes x

/-- Post-state `s2` agrees with pre-state `s1` everywhere outside stack memory `[0, STACK_MEM_HI)`
    and the write-footprint `writes`. -/
def MemStackOr (s1 s2 : SvmState) (writes : Ptr → Prop) : Prop :=
  memEqOutside s2.mem s1.mem (stackOrRegion writes)

/-- Post-state `s2` agrees byte-for-byte with pre-state `s1` across the span `[base, base + sz)`. -/
def AccMemUnchanged (s1 s2 : SvmState) (base sz : UInt64) : Prop :=
  memEqRange s1.mem s2.mem base sz

/-- Direct 1-byte readback agreement over `inSpanNat p 1`. -/
theorem readU8_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (h : ∀ x : UInt64, inSpanNat p 1 x → s1.mem x = s2.mem x) :
    s1.readU8 p = s2.readU8 p :=
  h p ⟨Nat.le_refl _, by omega⟩

/-- Direct 2-byte `readU16` agreement over `inSpanNat p 2`. -/
theorem readU16_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 2 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 2 x → s1.mem x = s2.mem x) :
    s1.readU16 p = s2.readU16 p :=
  readU16_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (2 : UInt64).toNat = 2 := rfl; have := hx.2; omega⟩

/-- Direct 4-byte `readU32` agreement over `inSpanNat p 4`. -/
theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p :=
  readU32_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (4 : UInt64).toNat = 4 := rfl; have := hx.2; omega⟩

/-- Direct 8-byte `readU64` agreement over `inSpanNat p 8`. -/
theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; have := hx.2; omega⟩

/-- Direct 32-byte `readPubkey` agreement over `inSpanNat p 32`. -/
theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 32 x → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; have := hx.2; omega⟩

theorem MemStackOr.refl (s : SvmState) (writes : Ptr → Prop) : MemStackOr s s writes :=
  memEqOutside_refl s.mem _

theorem MemStackOr.weaken {s1 s2 : SvmState} {w1 w2 : Ptr → Prop}
    (hSub : ∀ x, w1 x → w2 x) (h : MemStackOr s1 s2 w1) : MemStackOr s1 s2 w2 :=
  memEqOutside_weaken h fun x hx => hx.elim Or.inl (fun hw => Or.inr (hSub x hw))

theorem MemStackOr.trans {s1 s2 s3 : SvmState} {w1 w2 : Ptr → Prop}
    (h12 : MemStackOr s1 s2 w1) (h23 : MemStackOr s2 s3 w2) :
    MemStackOr s1 s3 (fun x => w1 x ∨ w2 x) := fun x hx => by
  have h1 : ¬ stackOrRegion w1 x := fun h => hx (h.elim Or.inl (fun hw => Or.inr (Or.inl hw)))
  have h2 : ¬ stackOrRegion w2 x := fun h => hx (h.elim Or.inl (fun hw => Or.inr (Or.inr hw)))
  exact (h23 x h2).trans (h12 x h1)

theorem MemStackOr.trans_same {s1 s2 s3 : SvmState} {writes : Ptr → Prop}
    (h12 : MemStackOr s1 s2 writes) (h23 : MemStackOr s2 s3 writes) :
    MemStackOr s1 s3 writes :=
  memEqOutside_trans h23 h12

theorem MemStackOr.of_writesWithin {α : Type} {writes : Ptr → Prop} {m : SolanaM α}
    (hw : WritesWithin (stackOrRegion writes) m) {s1 s2 : SvmState} {a : α}
    (hok : m s1 = .ok a s2) : MemStackOr s1 s2 writes :=
  hw s1 a s2 hok

theorem MemStackOr.of_acc_writesWithin {α : Type} {writes : Ptr → Prop} {m : SolanaM α}
    (hw : WritesWithin writes m) {s1 s2 : SvmState} {a : α}
    (hok : m s1 = .ok a s2) : MemStackOr s1 s2 writes :=
  memEqOutside_weaken (hw s1 a s2 hok) (fun _ h => Or.inr h)

theorem MemStackOr.of_stack_writes {s1 s2 : SvmState} (writes : Ptr → Prop)
    (hStack : memEqOutside s2.mem s1.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    MemStackOr s1 s2 writes :=
  memEqOutside_weaken hStack (fun _ h => Or.inl h)

/-- Framing: any `SpanValid` span disjoint from `writes` is `AccMemUnchanged` under `MemStackOr`. -/
theorem MemStackOr.accMemUnchanged {s1 s2 : SvmState} {writes : Ptr → Prop} {base sz : UInt64}
    (hMem : MemStackOr s1 s2 writes) (hv : SpanValid base sz)
    (hDisj : ∀ x : Ptr, inSpan base sz x → ¬ writes x) :
    AccMemUnchanged s1 s2 base sz := fun x hx =>
  (hMem x fun hor => hor.elim (fun hSt => by unfold inSpan at hx; have := hv.1; omega) (hDisj x hx)).symm

theorem AccMemUnchanged.refl (s : SvmState) (base sz : UInt64) : AccMemUnchanged s s base sz :=
  memEqRange_refl s.mem base sz

theorem AccMemUnchanged.symm {s1 s2 : SvmState} {base sz : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) : AccMemUnchanged s2 s1 base sz :=
  memEqRange_symm h

theorem AccMemUnchanged.trans {s1 s2 s3 : SvmState} {base sz : UInt64}
    (h12 : AccMemUnchanged s1 s2 base sz) (h23 : AccMemUnchanged s2 s3 base sz) :
    AccMemUnchanged s1 s3 base sz :=
  memEqRange_trans h12 h23

theorem AccMemUnchanged.subspan {s1 s2 : SvmState} {base sz off subSz : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz)
    (hfit : off.toNat + subSz.toNat ≤ sz.toNat) :
    AccMemUnchanged s1 s2 (base + off) subSz :=
  fun x hx => h x (hv.inSpan_sub hfit hx)

theorem AccMemUnchanged.readU8 {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz)
    (hfit : off.toNat + 1 ≤ sz.toNat) :
    s1.readU8 (base + off) = s2.readU8 (base + off) :=
  h (base + off) (hv.inSpan_sub (w := 1) hfit ⟨Nat.le_refl _, by have : (1 : UInt64).toNat = 1 := rfl; omega⟩)

theorem AccMemUnchanged.readU16 {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz)
    (hfit : off.toNat + 2 ≤ sz.toNat) :
    s1.readU16 (base + off) = s2.readU16 (base + off) :=
  readU16_eq_of_memEqRange (hv.field_noWrap hfit).2.1 (h.subspan hv hfit)

theorem AccMemUnchanged.readU32 {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz)
    (hfit : off.toNat + 4 ≤ sz.toNat) :
    s1.readU32 (base + off) = s2.readU32 (base + off) :=
  readU32_eq_of_memEqRange (hv.field_noWrap hfit).2.1 (h.subspan hv hfit)

theorem AccMemUnchanged.readU64 {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz)
    (hfit : off.toNat + 8 ≤ sz.toNat) :
    s1.readU64 (base + off) = s2.readU64 (base + off) :=
  readU64_eq_of_memEqRange (hv.field_noWrap hfit).2.1 (h.subspan hv hfit)

theorem AccMemUnchanged.readPubkey {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz)
    (hfit : off.toNat + 32 ≤ sz.toNat) :
    readPubkey s1 (base + off) = readPubkey s2 (base + off) :=
  readPubkey_eq_of_memEqRange (hv.field_noWrap hfit).2.1 (h.subspan hv hfit)

theorem MemStackOr.readU8_outside {s1 s2 : SvmState} {writes : Ptr → Prop} {base sz off : UInt64}
    (hMem : MemStackOr s1 s2 writes) (hv : SpanValid base sz)
    (hfit : off.toNat + 1 ≤ sz.toNat) (hDisj : ¬ writes (base + off)) :
    s2.readU8 (base + off) = s1.readU8 (base + off) :=
  DoStep.readU8_eq_of_mem_eq_outside hMem fun h =>
    h.elim (fun hSt => by have := (hv.field_noWrap hfit).2.2; omega) hDisj

theorem MemStackOr.readU32_outside {s1 s2 : SvmState} {writes : Ptr → Prop} {base sz off : UInt64}
    (hMem : MemStackOr s1 s2 writes) (hv : SpanValid base sz)
    (hfit : off.toNat + 4 ≤ sz.toNat) (hDisj : ∀ x, inSpan (base + off) 4 x → ¬ writes x) :
    s2.readU32 (base + off) = s1.readU32 (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.field_noWrap hfit
  DoStep.readU32_eq_of_mem_eq_outside hNW hMem fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

theorem MemStackOr.readU64_outside {s1 s2 : SvmState} {writes : Ptr → Prop} {base sz off : UInt64}
    (hMem : MemStackOr s1 s2 writes) (hv : SpanValid base sz)
    (hfit : off.toNat + 8 ≤ sz.toNat) (hDisj : ∀ x, inSpan (base + off) 8 x → ¬ writes x) :
    s2.readU64 (base + off) = s1.readU64 (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.field_noWrap hfit
  DoStep.readU64_eq_of_mem_eq_outside hNW hMem fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

theorem MemStackOr.readPubkey_outside {s1 s2 : SvmState} {writes : Ptr → Prop} {base sz off : UInt64}
    (hMem : MemStackOr s1 s2 writes) (hv : SpanValid base sz)
    (hfit : off.toNat + 32 ≤ sz.toNat) (hDisj : ∀ x, inSpan (base + off) 32 x → ¬ writes x) :
    readPubkey s2 (base + off) = readPubkey s1 (base + off) :=
  have ⟨_, hNW, hSt⟩ := hv.field_noWrap hfit
  DoStep.readPubkey_eq_of_mem_eq_outside hNW hMem fun x hx h =>
    h.elim (fun hlt => by unfold inSpan at hx; omega) (hDisj x hx)

/-! ===========================================================================
    SECTION 3: CURSOR-ADVANCE COMBINATOR (`bind_nextCursor_at_ok`)
    =========================================================================== -/

/-- One-step cursor-advance eliminator over `ValidSerializedInput`: replaces repeated
    `nextCursor` bind-peeling boilerplate across multi-account Solana handlers. -/
theorem bind_nextCursor_at_ok {β : Type} {s s' : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {k : Nat} (hk : k < accs.length) (f : AccountView → SolanaM β) {res : β}
    (h : (AccountView.nextCursor (accPtr input accs k) >>= f) s = .ok res s') :
    f (accPtr input accs (k + 1)) s = .ok res s' := by
  rw [bind_ok_iff] at h
  rcases h with ⟨_, _, hC, hR⟩
  rw [hv.nextCursor_at hk] at hC
  cases hC
  exact hR

/-- Bidirectional equivalence for `AccountView.nextCursor (accPtr input accs k) >>= f`. -/
theorem bind_nextCursor_at_ok_iff {β : Type} {s s' : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {k : Nat} (hk : k < accs.length) (f : AccountView → SolanaM β) {res : β} :
    (AccountView.nextCursor (accPtr input accs k) >>= f) s = .ok res s' ↔
      f (accPtr input accs (k + 1)) s = .ok res s' :=
  ⟨bind_nextCursor_at_ok hv hk f,
   fun hR => (bind_ok_iff ..).mpr ⟨_, s, hv.nextCursor_at hk, hR⟩⟩

/-! ===========================================================================
    SECTION 4: GENERIC `RelTrace` INVARIANT-LIFT & N-BUCKET CONSERVATION
    =========================================================================== -/

/-- Fold any single-step invariant preservation proof across an arbitrary-length `RelTrace`. -/
theorem RelTrace.inv_of_step_inv {S L : Type} {Step : S → S → L → Prop}
    (Inv : S → Prop)
    (hStep : ∀ s1 s2 l, Inv s1 → Step s1 s2 l → Inv s2)
    {s0 sN : S} (hTr : RelTrace Step s0 sN) (h0 : Inv s0) :
    Inv sN := by
  induction hTr with
  | nil => exact h0
  | snoc _ hs ih => exact hStep _ _ _ ih hs

/-- Fold an invariant together with a per-step carried state guard across a `RelTrace`. -/
theorem RelTrace.inv_of_guarded_step_inv {S L : Type} {Step : S → S → L → Prop}
    (Guard Inv : S → Prop)
    (hStep : ∀ s1 s2 l, Inv s1 → Guard s1 → Step s1 s2 l → Inv s2 ∧ Guard s2)
    {s0 sN : S} (hTr : RelTrace Step s0 sN) (hInv0 : Inv s0) (hG0 : Guard s0) :
    Inv sN ∧ Guard sN :=
  RelTrace.inv_of_step_inv (fun s => Inv s ∧ Guard s)
    (fun s1 s2 l ⟨hi, hg⟩ hs => hStep s1 s2 l hi hg hs) hTr ⟨hInv0, hG0⟩

/-- Fold a state invariant `Inv` together with a preorder `Rel` across an arbitrary-length `RelTrace`. -/
theorem RelTrace.inv_rel_of_step {S L : Type} {Step : S → S → L → Prop}
    (Inv : S → Prop) (Rel : S → S → Prop)
    (hRefl : ∀ s, Rel s s)
    (hTrans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (hStep : ∀ s1 s2 l, Inv s1 → Step s1 s2 l → Inv s2 ∧ Rel s1 s2)
    {s0 sN : S} (hTr : RelTrace Step s0 sN) (h0 : Inv s0) :
    Inv sN ∧ Rel s0 sN :=
  RelTrace.inv_of_step_inv (fun s => Inv s ∧ Rel s0 s)
    (fun _ _ _ ⟨hi, hr⟩ hs =>
      let ⟨hi2, hr12⟩ := hStep _ _ _ hi hs
      ⟨hi2, hTrans hr hr12⟩)
    hTr ⟨h0, hRefl s0⟩

/-- Fold a pair `(Inv, Q)` across a `RelTrace`, where `Q` preservation may assume `Inv`. -/
theorem RelTrace.pair_inv_of_step {S L : Type} {Step : S → S → L → Prop}
    (Inv Q : S → Prop)
    (hInv : ∀ s1 s2 l, Inv s1 → Step s1 s2 l → Inv s2)
    (hQ : ∀ s1 s2 l, Inv s1 → Q s1 → Step s1 s2 l → Q s2)
    {s0 sN : S} (hTr : RelTrace Step s0 sN) (hInv0 : Inv s0) (hQ0 : Q s0) :
    Inv sN ∧ Q sN :=
  RelTrace.inv_of_step_inv (fun s => Inv s ∧ Q s)
    (fun s1 s2 l ⟨hi, hq⟩ hs => ⟨hInv s1 s2 l hi hs, hQ s1 s2 l hi hq hs⟩)
    hTr ⟨hInv0, hQ0⟩

/-- Fold a monotone `Nat` measure `f` alongside an invariant `Inv` across a `RelTrace`. -/
theorem RelTrace.monotone_nat_of_step {S L : Type} {Step : S → S → L → Prop}
    (Inv : S → Prop) (f : S → Nat)
    (hInv : ∀ s1 s2 l, Inv s1 → Step s1 s2 l → Inv s2)
    (hMono : ∀ s1 s2 l, Inv s1 → Step s1 s2 l → f s1 ≤ f s2)
    {s0 sN : S} (hTr : RelTrace Step s0 sN) (hInv0 : Inv s0) :
    Inv sN ∧ f s0 ≤ f sN :=
  RelTrace.inv_rel_of_step Inv (fun a b => f a ≤ f b)
    (fun _ => Nat.le_refl _) (fun h1 h2 => Nat.le_trans h1 h2)
    (fun s1 s2 l hi hs => ⟨hInv s1 s2 l hi hs, hMono s1 s2 l hi hs⟩) hTr hInv0

/-- Generic N-bucket conservation: the sum of `buckets` equals `ledgerTotal`,
    which is backed by `backingTotal` (`∑ b_i = V ≤ T`). -/
def BucketConserved (buckets : List Nat) (ledgerTotal backingTotal : Nat) : Prop :=
  listSum buckets = ledgerTotal ∧ ledgerTotal ≤ backingTotal

theorem BucketConserved.sum_le_backing {buckets : List Nat} {V T : Nat}
    (h : BucketConserved buckets V T) : listSum buckets ≤ T :=
  h.1 ▸ h.2

/-- Balanced-delta preservation for N-bucket conservation:
    given `∑ b1_i = V1 ≤ T1`, any step with balanced inflow `inB` and outflow `outB`
    (`∑ b2_i + outB = ∑ b1_i + inB`, `V2 + outB = V1 + inB`, `T1 + inB ≤ T2 + outB`)
    preserves `BucketConserved buckets2 V2 T2`. -/
theorem BucketConserved.preserved_of_delta
    {buckets1 buckets2 : List Nat} {V1 V2 T1 T2 inB outB : Nat}
    (hPre : BucketConserved buckets1 V1 T1)
    (hSum : listSum buckets2 + outB = listSum buckets1 + inB)
    (hLed : V2 + outB = V1 + inB)
    (hBack : T1 + inB ≤ T2 + outB) :
    BucketConserved buckets2 V2 T2 := by
  rcases hPre with ⟨hS1, hL1⟩
  exact ⟨by omega, by omega⟩

theorem BucketConserved.preserved_of_rebalance
    {buckets1 buckets2 : List Nat} {V1 V2 T1 T2 : Nat}
    (hPre : BucketConserved buckets1 V1 T1)
    (hSum : listSum buckets2 = listSum buckets1)
    (hLed : V2 = V1) (hBack : T1 ≤ T2) :
    BucketConserved buckets2 V2 T2 :=
  BucketConserved.preserved_of_delta hPre (inB := 0) (outB := 0) hSum hLed hBack

theorem BucketConserved.preserved_of_inflow
    {buckets1 buckets2 : List Nat} {V1 V2 T1 T2 amt : Nat}
    (hPre : BucketConserved buckets1 V1 T1)
    (hSum : listSum buckets2 = listSum buckets1 + amt)
    (hLed : V2 = V1 + amt) (hBack : T1 + amt ≤ T2) :
    BucketConserved buckets2 V2 T2 :=
  BucketConserved.preserved_of_delta hPre (inB := amt) (outB := 0) hSum hLed hBack

theorem BucketConserved.preserved_of_outflow
    {buckets1 buckets2 : List Nat} {V1 V2 T1 T2 amt : Nat}
    (hPre : BucketConserved buckets1 V1 T1)
    (hSum : listSum buckets2 + amt = listSum buckets1)
    (hLed : V2 + amt = V1) (hBack : T1 ≤ T2 + amt) :
    BucketConserved buckets2 V2 T2 :=
  BucketConserved.preserved_of_delta hPre (inB := 0) (outB := amt) hSum hLed hBack

end LeanSVM.Verify

/-
  LeanSVM.Verify.SymExec
  Kernel-checked symbolic execution and auto-framing for `SolanaM` handlers.

  1. `WSpan`: the exact, wrap-aware byte footprint of a write, so every store step is
     framed unconditionally (no-wrap facts are only needed when a read is framed).
  2. `MemBelowBoundOr`, `MemBelowSpOr` and `SymFrame W s s'`: memory outside
     `[0, s.stackSp) ∪ W` is preserved, the stack pointer only descends, and the slot is
     unchanged. `MemStackOr` is the `STACK_MEM_HI` instance of `MemBelowBoundOr`.
  3. Primitive frames (`SymFrame.of_*`), read preservation (`SymFrame.*_preserved`) and
     guard-preserving one-step eliminators (`step_*`).
  4. `svm_symexec h`: a `TacticM` engine that dispatches on the head constant of the next
     action, keeps every guard, names intermediate states, and accumulates `SymFrame` and
     `StackStep` hypotheses. Register helper rules with `@[svm_symexec_rule]` or pass them with `using`.
  5. `svm_frame_close`: closes read-preservation, `SymFrame`, `MemStackOr`, `MemBelowSpOr`
     and `AccMemUnchanged` goals by breadth-first search over local frames and exact state
     equations, discharging disjointness with `omega`.

  Strictly `[propext, Classical.choice, Quot.sound]`; no `sorry`, no heartbeat overrides.
-/
import Lean
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.Hygiene
import LeanSVM.Verify.SymExecRules

namespace LeanSVM.Verify.SymExec

open LeanSVM LeanSVM.Verify

/-! ### 1. Wrap-aware write footprints -/

/-- `x` lies in the `n` bytes written at `a`, with addresses taken modulo `2 ^ 64`. -/
def WSpan (a : Ptr) (n : Nat) (x : Ptr) : Prop :=
  (x.toNat + (2 ^ 64 - a.toNat)) % 2 ^ 64 < n

namespace WSpan

theorem add_self {a c : UInt64} {n : Nat} (hc : c.toNat < n) : WSpan a n (a + c) := by
  unfold WSpan
  have := a.toNat_lt
  rw [UInt64.toNat_add]
  omega

theorem mono {a x : Ptr} {n m : Nat} (h : WSpan a n x) (hle : n ≤ m) : WSpan a m x :=
  Nat.lt_of_lt_of_le h hle

/-- A write at `a + c` lies inside the footprint of a write at `a` of `c + k` bytes. -/
theorem of_shift {a c x : Ptr} {k : Nat} (h : WSpan (a + c) k x) : WSpan a (c.toNat + k) x := by
  unfold WSpan at *
  have := a.toNat_lt; have := c.toNat_lt; have := x.toNat_lt
  rw [UInt64.toNat_add] at h
  omega

theorem not_of_shift {a c x : Ptr} {k : Nat} (h : ¬ WSpan a (c.toNat + k) x) :
    ¬ WSpan (a + c) k x :=
  fun h' => h h'.of_shift

/-- Without wrap-around, `WSpan` is the ordinary half-open span. -/
theorem iff_inSpanNat {a x : Ptr} {n : Nat} (hNW : a.toNat + n ≤ 2 ^ 64) :
    WSpan a n x ↔ inSpanNat a n x := by
  unfold WSpan inSpanNat
  have := x.toNat_lt
  omega

theorem iff_inSpan {a x len : Ptr} (hNW : a.toNat + len.toNat ≤ 2 ^ 64) :
    WSpan a len.toNat x ↔ inSpan a len x :=
  iff_inSpanNat hNW

end WSpan

theorem mem_writeU8_of_not_wspan (s : SvmState) {a x : Ptr} (v : UInt8) (h : ¬ WSpan a 1 x) :
    (s.writeU8 a v).mem x = s.mem x := by
  have hne : x ≠ a := by
    intro hx; apply h; subst hx; unfold WSpan; have := x.toNat_lt; omega
  simp [SvmState.writeU8, hne]

theorem mem_writeU16_of_not_wspan (s : SvmState) {a x : Ptr} (v : UInt16) (h : ¬ WSpan a 2 x) :
    (s.writeU16 a v).mem x = s.mem x := by
  unfold SvmState.writeU16
  dsimp only
  rw [mem_writeU8_of_not_wspan _ _ (WSpan.not_of_shift (c := 1) h),
    mem_writeU8_of_not_wspan _ _ (fun h' => h (h'.mono (by decide)))]

theorem mem_writeU32_of_not_wspan (s : SvmState) {a x : Ptr} (v : UInt32) (h : ¬ WSpan a 4 x) :
    (s.writeU32 a v).mem x = s.mem x := by
  unfold SvmState.writeU32
  dsimp only
  rw [mem_writeU16_of_not_wspan _ _ (WSpan.not_of_shift (c := 2) h),
    mem_writeU16_of_not_wspan _ _ (fun h' => h (h'.mono (by decide)))]

theorem mem_writeU64_of_not_wspan (s : SvmState) {a x : Ptr} (v : UInt64) (h : ¬ WSpan a 8 x) :
    (s.writeU64 a v).mem x = s.mem x := by
  unfold SvmState.writeU64
  dsimp only
  rw [mem_writeU32_of_not_wspan _ _ (WSpan.not_of_shift (c := 4) h),
    mem_writeU32_of_not_wspan _ _ (fun h' => h (h'.mono (by decide)))]

/-- Four consecutive 8-byte writes at `a`, `a + 8`, `a + 16`, `a + 24` stay in `WSpan a 32`. -/
theorem mem_write4x64_of_not_wspan (s : SvmState) {a x : Ptr} (v0 v1 v2 v3 : UInt64)
    (h : ¬ WSpan a 32 x) :
    ((((s.writeU64 a v0).writeU64 (a + 8) v1).writeU64 (a + 16) v2).writeU64 (a + 24) v3).mem x =
      s.mem x := by
  rw [mem_writeU64_of_not_wspan _ _ (WSpan.not_of_shift (c := 24) h),
    mem_writeU64_of_not_wspan _ _ (WSpan.not_of_shift (c := 16) (fun h' => h (h'.mono
      (by decide)))),
    mem_writeU64_of_not_wspan _ _ (WSpan.not_of_shift (c := 8) (fun h' => h (h'.mono
      (by decide)))),
    mem_writeU64_of_not_wspan _ _ (fun h' => h (h'.mono (by decide)))]

theorem mem_writePubkey_of_not_wspan (s : SvmState) {a x : Ptr} (k : Pubkey)
    (h : ¬ WSpan a 32 x) : (writePubkey s a k).mem x = s.mem x :=
  mem_write4x64_of_not_wspan s _ _ _ _ h

/-! ### 2. Relational frames -/

/-- `s'` agrees with `s` outside `[0, bound) ∪ W`. -/
def MemBelowBoundOr (bound : Nat) (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  memEqOutside s'.mem s.mem (fun x => x.toNat < bound ∨ W x)

/-- `s'` agrees with `s` outside the stack below `s.stackSp` and the footprint `W`. -/
def MemBelowSpOr (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowBoundOr s.stackSp.toNat s s' W

/-- One symbolic step: memory frame below the pre-state stack pointer, a descending stack
    pointer, and an unchanged slot. -/
structure SymFrame (W : Ptr → Prop) (s s' : SvmState) : Prop where
  mem : MemBelowSpOr s s' W
  spLe : s'.stackSp.toNat ≤ s.stackSp.toNat
  slotEq : s'.slot = s.slot

/-- The state after `stackAlloc` moved the stack pointer to `p`. -/
def withStackSp (s : SvmState) (p : Ptr) : SvmState := { s with stackSp := p }

theorem withStackSp_mem (s : SvmState) (p : Ptr) : (withStackSp s p).mem = s.mem := rfl
theorem withStackSp_stackSp (s : SvmState) (p : Ptr) :
    (withStackSp s p).stackSp = p := rfl
theorem withStackSp_slot (s : SvmState) (p : Ptr) : (withStackSp s p).slot = s.slot := rfl

namespace MemBelowBoundOr

variable {b b' : Nat} {s s' s'' : SvmState} {W V : Ptr → Prop}

theorem refl (b : Nat) (s : SvmState) (W : Ptr → Prop) : MemBelowBoundOr b s s W :=
  memEqOutside_refl _ _

theorem weaken (h : MemBelowBoundOr b s s' W) (hSub : ∀ x, W x → V x) :
    MemBelowBoundOr b s s' V :=
  memEqOutside_weaken h fun x hx => hx.elim Or.inl fun hw => Or.inr (hSub x hw)

theorem mono_bound (h : MemBelowBoundOr b s s' W) (hle : b ≤ b') : MemBelowBoundOr b' s s' W :=
  memEqOutside_weaken h fun _ hx => hx.elim (fun hl => Or.inl (Nat.lt_of_lt_of_le hl hle)) Or.inr

theorem trans (h₁ : MemBelowBoundOr b s s' W) (h₂ : MemBelowBoundOr b s' s'' V) :
    MemBelowBoundOr b s s'' (fun x => W x ∨ V x) := fun x hx =>
  (h₂ x fun h => hx (h.elim Or.inl fun hv => Or.inr (Or.inr hv))).trans
    (h₁ x fun h => hx (h.elim Or.inl fun hw => Or.inr (Or.inl hw)))

theorem iff_memStackOr : MemBelowBoundOr STACK_MEM_HI.toNat s s' W ↔ MemStackOr s s' W :=
  Iff.rfl

theorem to_memStackOr (h : MemBelowBoundOr b s s' W) (hb : b ≤ STACK_MEM_HI.toNat) :
    MemStackOr s s' W :=
  h.mono_bound hb

/-- Every byte at or above the bound and outside `W` is unchanged. -/
theorem accMemUnchanged {p n : UInt64} (h : MemBelowBoundOr b s s' W) (hAbove : b ≤ p.toNat)
    (hA : WireAuto.CpiBufAuto.Avoids p n W) : AccMemUnchanged s s' p n := fun x hx =>
  (h x fun hor => hor.elim (fun hl => by unfold inSpan at hx; omega) (hA x hx)).symm

end MemBelowBoundOr

namespace SymFrame

variable {s s' s'' : SvmState} {W V : Ptr → Prop}

theorem refl (W : Ptr → Prop) (s : SvmState) : SymFrame W s s :=
  ⟨MemBelowBoundOr.refl _ _ _, Nat.le_refl _, rfl⟩

theorem weaken (h : SymFrame W s s') (hSub : ∀ x, W x → V x) : SymFrame V s s' :=
  ⟨h.mem.weaken hSub, h.spLe, h.slotEq⟩

/-- Footprint bytes below the pre-state stack pointer may be dropped. -/
theorem weaken_below (h : SymFrame W s s') (hSub : ∀ x, W x → x.toNat < s.stackSp.toNat ∨ V x) :
    SymFrame V s s' :=
  ⟨memEqOutside_weaken h.mem fun x hx => hx.elim Or.inl (hSub x), h.spLe, h.slotEq⟩

theorem trans (h₁ : SymFrame W s s') (h₂ : SymFrame V s' s'') :
    SymFrame (fun x => W x ∨ V x) s s'' :=
  ⟨h₁.mem.trans (h₂.mem.mono_bound h₁.spLe), Nat.le_trans h₂.spLe h₁.spLe,
    h₂.slotEq.trans h₁.slotEq⟩

theorem trans_same (h₁ : SymFrame W s s') (h₂ : SymFrame W s' s'') : SymFrame W s s'' :=
  (h₁.trans h₂).weaken fun _ h => h.elim id id

theorem trans_false_left (h₁ : SymFrame (fun _ => False) s s') (h₂ : SymFrame V s' s'') :
    SymFrame V s s'' :=
  (h₁.trans h₂).weaken fun _ h => h.elim False.elim id

theorem trans_false_right (h₁ : SymFrame W s s') (h₂ : SymFrame (fun _ => False) s' s'') :
    SymFrame W s s'' :=
  (h₁.trans h₂).weaken fun _ h => h.elim id False.elim

/-- Requires the pre-state stack pointer to lie in stack memory. -/
theorem to_memStackOr (h : SymFrame W s s') (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    MemStackOr s s' W :=
  h.mem.to_memStackOr hSp

theorem to_stackStep (h : SymFrame W s s') :
    MathSpecs.StackStep s s' (s.stackSp.toNat - s'.stackSp.toNat) :=
  ⟨by omega, h.spLe⟩

theorem of_eq (h : s' = s) (W : Ptr → Prop) : SymFrame W s s' := h ▸ refl W s

theorem of_pureM {α : Type} {m : SolanaM α} {a : α} (hp : PureM m) (h : m s = .ok a s')
    (W : Ptr → Prop) : SymFrame W s s' :=
  of_eq (hp s a s' h) W

/-- Any memory frame contained in the stack below `s.stackSp` or `W`. -/
theorem of_memEqOutside {R : Ptr → Prop} (hMem : memEqOutside s'.mem s.mem R)
    (hR : ∀ x, R x → x.toNat < s.stackSp.toNat ∨ W x)
    (hSp : s'.stackSp.toNat ≤ s.stackSp.toNat) (hSlot : s'.slot = s.slot) : SymFrame W s s' :=
  ⟨memEqOutside_weaken hMem hR, hSp, hSlot⟩

theorem of_mem_eq (hMem : s'.mem = s.mem) (hSp : s'.stackSp.toNat ≤ s.stackSp.toNat)
    (hSlot : s'.slot = s.slot) (W : Ptr → Prop) : SymFrame W s s' :=
  ⟨fun x _ => by rw [hMem], hSp, hSlot⟩

theorem of_writesWithin {α : Type} {R : Ptr → Prop} {m : SolanaM α} {a : α}
    (hW : WritesWithin R m) (hSp : PreservesStackSp m) (hMeta : PreservesMeta m)
    (h : m s = .ok a s') : SymFrame R s s' :=
  of_memEqOutside (hW s a s' h) (fun _ => Or.inr) (Nat.le_of_eq (by rw [hSp s a s' h]))
    (hMeta s a s' h).1

/-! #### Read preservation -/

theorem accMemUnchanged {p n : UInt64} (h : SymFrame W s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hA : WireAuto.CpiBufAuto.Avoids p n W) : AccMemUnchanged s s' p n :=
  h.mem.accMemUnchanged hAbove hA

theorem readU8_preserved {p : Ptr} (h : SymFrame W s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hA : WireAuto.CpiBufAuto.Avoids p 1 W) : s'.readU8 p = s.readU8 p :=
  (readU8_eq_of_memEqRange (h.accMemUnchanged hAbove hA)).symm

theorem readU16_preserved {p : Ptr} (h : SymFrame W s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (hA : WireAuto.CpiBufAuto.Avoids p 2 W) : s'.readU16 p = s.readU16 p :=
  (readU16_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hA)).symm

theorem readU32_preserved {p : Ptr} (h : SymFrame W s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hA : WireAuto.CpiBufAuto.Avoids p 4 W) : s'.readU32 p = s.readU32 p :=
  (readU32_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hA)).symm

theorem readU64_preserved {p : Ptr} (h : SymFrame W s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hA : WireAuto.CpiBufAuto.Avoids p 8 W) : s'.readU64 p = s.readU64 p :=
  (readU64_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hA)).symm

theorem readPubkey_preserved {p : Ptr} (h : SymFrame W s s') (hAbove : s.stackSp.toNat ≤ p.toNat)
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hA : WireAuto.CpiBufAuto.Avoids p 32 W) :
    readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange hNW (h.accMemUnchanged hAbove hA)).symm

theorem readStruct_preserved {α : Type} (codec : TypedStructCodec α) {p : Ptr}
    (h : SymFrame W s s') (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hv : SpanValid p codec.size) (hA : WireAuto.CpiBufAuto.Avoids p codec.size W) :
    codec.read s' p = codec.read s p :=
  codec.read_eq_of_memStackOr hv (h.to_memStackOr hSp) hA

/-- The seven header fields of an account outside `W` are preserved. -/
theorem accHeader_preserved {a : AccountView} (h : SymFrame W s s')
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hm : WireAuto.CpiBufAuto.inAccMem a 88)
    (hA : WireAuto.CpiBufAuto.Avoids a 88 W) : WireAuto.CpiBufAuto.HdrEq s s' a :=
  WireAuto.CpiBufAuto.HdrEq.of_avoids (h.to_memStackOr hSp) hm hA

end SymFrame

/-! ### 3. Primitive frames -/

namespace SymFrame

variable {s s' : SvmState}

theorem of_writeU8 (s : SvmState) (a : Ptr) (v : UInt8) : SymFrame (WSpan a 1) s (s.writeU8 a v) :=
  ⟨fun _ hx => mem_writeU8_of_not_wspan s v fun hw => hx (Or.inr hw), Nat.le_refl _, rfl⟩

theorem of_writeU16 (s : SvmState) (a : Ptr) (v : UInt16) :
    SymFrame (WSpan a 2) s (s.writeU16 a v) :=
  ⟨fun _ hx => mem_writeU16_of_not_wspan s v fun hw => hx (Or.inr hw), Nat.le_refl _, rfl⟩

theorem of_writeU32 (s : SvmState) (a : Ptr) (v : UInt32) :
    SymFrame (WSpan a 4) s (s.writeU32 a v) :=
  ⟨fun _ hx => mem_writeU32_of_not_wspan s v fun hw => hx (Or.inr hw), Nat.le_refl _, rfl⟩

theorem of_writeU64 (s : SvmState) (a : Ptr) (v : UInt64) :
    SymFrame (WSpan a 8) s (s.writeU64 a v) :=
  ⟨fun _ hx => mem_writeU64_of_not_wspan s v fun hw => hx (Or.inr hw), Nat.le_refl _, rfl⟩

theorem of_writePubkey (s : SvmState) (a : Ptr) (k : Pubkey) :
    SymFrame (WSpan a 32) s (writePubkey s a k) :=
  ⟨fun _ hx => mem_writePubkey_of_not_wspan s k fun hw => hx (Or.inr hw), Nat.le_refl _, rfl⟩

theorem of_rawStoreU8 {a : Ptr} {v : UInt8} (h : rawStoreU8 a v s = .ok () s') :
    SymFrame (WSpan a 1) s s' := by
  rw [(rawStoreU8_ok_iff a v () s s').mp h]; exact of_writeU8 s a v

theorem of_rawStoreU16 {a : Ptr} {v : UInt16} (h : rawStoreU16 a v s = .ok () s') :
    SymFrame (WSpan a 2) s s' := by
  rw [(rawStoreU16_ok_iff a v () s s').mp h]; exact of_writeU16 s a v

theorem of_rawStoreU32 {a : Ptr} {v : UInt32} (h : rawStoreU32 a v s = .ok () s') :
    SymFrame (WSpan a 4) s s' := by
  rw [(rawStoreU32_ok_iff a v () s s').mp h]; exact of_writeU32 s a v

theorem of_rawStoreU64 {a v : UInt64} (h : rawStoreU64 a v s = .ok () s') :
    SymFrame (WSpan a 8) s s' := by
  rw [(rawStoreU64_ok_iff a v () s s').mp h]; exact of_writeU64 s a v

theorem of_storeU8 {p o : UInt64} {v : UInt8} (h : storeU8 p o v s = .ok () s') :
    SymFrame (WSpan (p + o) 1) s s' :=
  of_rawStoreU8 h

theorem of_storeU16 {p o : UInt64} {v : UInt16} (h : storeU16 p o v s = .ok () s') :
    SymFrame (WSpan (p + o) 2) s s' :=
  of_rawStoreU16 h

theorem of_storeU32 {p o : UInt64} {v : UInt32} (h : storeU32 p o v s = .ok () s') :
    SymFrame (WSpan (p + o) 4) s s' :=
  of_rawStoreU32 h

theorem of_storeU64 {p o v : UInt64} (h : storeU64 p o v s = .ok () s') :
    SymFrame (WSpan (p + o) 8) s s' :=
  of_rawStoreU64 h

theorem of_storePubkeyAt {p o : UInt64} {k : Pubkey} (h : storePubkeyAt p o k s = .ok () s') :
    SymFrame (WSpan (p + o) 32) s s' := by
  rw [(storePubkeyAt_ok_iff p o k s s').mp h]; exact of_writePubkey s _ k

theorem of_addU64At {p o d r : UInt64} (h : addU64At p o d s = .ok r s') :
    SymFrame (WSpan (p + o) 8) s s' := by
  rw [((addU64At_ok_iff p o d r s s').mp h).2.2.2]; exact of_writeU64 s _ _

theorem of_addU64AtErr {p o d err r : UInt64} (h : addU64AtErr p o d err s = .ok r s') :
    SymFrame (WSpan (p + o) 8) s s' := by
  rw [((addU64AtErr_ok_iff p o d err r s s').mp h).2.2.2]; exact of_writeU64 s _ _

/-- `LeanSVM.subU64At` carries its error code explicitly (the `Err` variant). -/
theorem of_subU64AtErr {p o d err r : UInt64} (h : subU64At p o d err s = .ok r s') :
    SymFrame (WSpan (p + o) 8) s s' := by
  rw [((subU64At_ok_iff p o d err r s s').mp h).2.2.2]; exact of_writeU64 s _ _

private theorem pubkeyCopy_effects {dst src : Ptr} {u : Unit} (h : pubkeyCopy dst src s = .ok u s') :
    memEqOutside s'.mem s.mem (WSpan dst 32) ∧ s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  cases u
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  exact ⟨fun _ hx => mem_write4x64_of_not_wspan s _ _ _ _ hx, rfl, rfl⟩

/-- `pubkeyCopy` changes nothing but the memory map. -/
private theorem pubkeyCopy_state {dst src : Ptr} {u : Unit} (h : pubkeyCopy dst src s = .ok u s') :
    s' = { s with mem := s'.mem } := by
  cases u
  unfold pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  rfl

private theorem pubkeyCopy_frame {dst src : Ptr} {u : Unit} (h : pubkeyCopy dst src s = .ok u s') :
    SymFrame (WSpan dst 32) s s' := by
  obtain ⟨hm, hsp, hslot⟩ := pubkeyCopy_effects h
  exact ⟨fun x hx => hm x (fun hw => hx (Or.inr hw)), Nat.le_of_eq (congrArg UInt64.toNat hsp), hslot⟩

/-- `pubkeyCopy` writes exactly the 32 bytes at `dst`, even when `src` aliases `dst`. -/
theorem of_pubkeyCopy {dst src : Ptr} (h : pubkeyCopy dst src s = .ok () s') :
    SymFrame (WSpan dst 32) s s' :=
  pubkeyCopy_frame h

/-- `CPI.zeroWords` changes memory only inside its `8 * nWords` bytes at `base + off`; unlike
    `of_zeroWords`, the footprint has no stack part. -/
theorem memEq_of_zeroWords {base off nWords : UInt64} (h : CPI.zeroWords base off nWords s = .ok () s') :
    memEqOutside s'.mem s.mem (WSpan (base + off) (nWords.toNat * 8)) ∧ s'.slot = s.slot := by
  suffices H : ∀ n : Nat, ∀ (o nw : UInt64) (st st' : SvmState), nw.toNat = n →
      CPI.zeroWords base o nw st = .ok () st' →
      (∀ x, ¬ WSpan (base + o) (nw.toNat * 8) x → st'.mem x = st.mem x) ∧
        st'.slot = st.slot from H _ off nWords s s' rfl h
  intro n
  induction n with
  | zero =>
    intro o nw st st' hnw hok
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw
    subst h0
    rw [CPI.zeroWords.eq_def] at hok
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok
    exact ⟨fun _ _ => rfl, rfl⟩
  | succ k ih =>
    intro o nw st st' hnw hok
    have hne : (nw == 0) = false := beq_false_of_ne fun h0 => by subst h0; simp at hnw
    rw [CPI.zeroWords.eq_def] at hok
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hok
    rcases (bind_ok_iff _ _ () st st').mp hok with ⟨u, s1, hst, hrec⟩
    cases u
    have hs1 : s1 = st.writeU64 (base + o) 0 := (storeU64_ok_iff base o 0 () st s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hsub : (nw - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (by rw [h1, hnw]; omega), h1, hnw]; omega
    obtain ⟨ihm, ihs⟩ := ih (o + 8) (nw - 1) s1 st' hsub hrec
    refine ⟨fun x hx => ?_, ihs.trans (by rw [hs1]; rfl)⟩
    have hx' : ¬ WSpan (base + (o + 8)) ((nw - 1).toNat * 8) x := by
      rw [hsub, ← u64_add_assoc]
      exact WSpan.not_of_shift fun hw => hx (hw.mono (by rw [h8, hnw]; omega))
    rw [ihm x hx', hs1, mem_writeU64_of_not_wspan _ _ fun hw => hx (hw.mono (by omega))]

/-- `CPI.zeroWords` writes exactly `8 * nWords` bytes at `base + off`, without side conditions. -/
theorem of_zeroWords {base off nWords : UInt64} (h : CPI.zeroWords base off nWords s = .ok () s') :
    SymFrame (WSpan (base + off) (nWords.toNat * 8)) s s' :=
  have hm := memEq_of_zeroWords h
  ⟨fun x hx => hm.1 x fun hw => hx (Or.inr hw),
    Nat.le_of_eq (by rw [PeelFrameAuto.zeroWords_stackSp h]), hm.2⟩

/-- `stackAlloc` only moves the stack pointer; it needs room to avoid wrapping. -/
theorem of_stackAlloc {size p : UInt64}
    (hRoom : ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤ s.stackSp.toNat)
    (h : stackAlloc size s = .ok p s') : SymFrame (fun _ => False) s s' := by
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff size p s s').mp h
  exact ⟨fun _ _ => rfl, by dsimp only; rw [u64_sub_toNat_noWrap hRoom]; omega, rfl⟩

/-- `Math.mulDiv64` writes only below the pre-state stack pointer (8 bytes of room). -/
theorem of_mulDiv64 {a b d q : UInt64} (hRoom : 8 ≤ s.stackSp.toNat)
    (h : Math.mulDiv64 a b d s = .ok q s') : SymFrame (fun _ => False) s s' := by
  obtain ⟨_, _, hsp, hmem⟩ := Math.mulDiv64_ok_spec a b d q s s' hRoom h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨fun x hx => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr ?_)), ?_,
    (MathSpecs.mulDiv64_preservesMeta a b d s q s' h).1⟩
  · exact Nat.le_of_not_lt fun hl => hx (Or.inl hl)
  · rcases hsp with hsp | hsp <;> rw [hsp]
    · exact Nat.le_refl _
    · rw [u64_sub_toNat_noWrap (by rw [h8]; exact hRoom)]; omega

theorem of_log64 {a b c d e : UInt64} (h : log64 a b c d e s = .ok () s') :
    SymFrame (fun _ => False) s s' := by
  unfold log64 sysLog64 at h
  cases h
  exact ⟨fun _ _ => rfl, Nat.le_refl _, rfl⟩

theorem of_if {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α} {r : α} {W : Ptr → Prop}
    (h : (if c then t else e) s = .ok r s') (ht : c → t s = .ok r s' → SymFrame W s s')
    (he : ¬ c → e s = .ok r s' → SymFrame W s s') : SymFrame W s s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ht hc h
  · simp only [hc, ↓reduceIte] at h; exact he hc h

/-- A CPI with a callee memory frame. `sysInvokeSignedC` never moves `stackSp` or `slot`. -/
theorem of_sysInvokeSignedC {ixPtr infosPtr infosLen seedsPtr seedsLen rc : UInt64}
    {W : Ptr → Prop}
    (hok : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hMem : MemBelowSpOr s s' W) : SymFrame W s s' :=
  have hMeta := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s s' rc hok
  ⟨hMem, Nat.le_of_eq (by rw [hMeta.1]), hMeta.2.1⟩

/-- A CPI whose callee only touches the caller's free stack. -/
theorem of_sysInvokeSignedC_stackOnly {ixPtr infosPtr infosLen seedsPtr seedsLen rc : UInt64}
    (hok : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hMem : memEqOutside s'.mem s.mem fun x => x.toNat < s.stackSp.toNat) :
    SymFrame (fun _ => False) s s' :=
  of_sysInvokeSignedC hok (memEqOutside_weaken hMem fun _ h => Or.inl h)

end SymFrame

/-! ### 4. Guard-preserving one-step eliminators

Pure steps substitute the value they read and keep the guard they check. Mutating steps name
the post-state `s₁`, keep its exact description, a `SymFrame` and a `StackStep`. -/

section Steps

variable {β : Type} {r : β} {s s' : SvmState}

/-! #### Control -/

theorem step_pure {α : Type} {a : α} {f : α → SolanaM β}
    (h : ((pure a : SolanaM α) >>= f) s = .ok r s') : f a s = .ok r s' := by
  obtain ⟨b, s1, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff a b s s1).mp h1
  exact h2

theorem step_require {c : Bool} {e : UInt64} {f : Unit → SolanaM β}
    (h : (SolanaM.require c e >>= f) s = .ok r s') : c = true ∧ f () s = .ok r s' :=
  SvmPeel.bind_require_ok h

/-- Split any bind; the first action's success is kept verbatim. -/
theorem step_bind {α : Type} {m : SolanaM α} {f : α → SolanaM β}
    (h : (m >>= f) s = .ok r s') : ∃ a s₁, m s = .ok a s₁ ∧ f a s₁ = .ok r s' :=
  (bind_ok_iff m f r s s').mp h

/-- A terminal action is a bind with `pure` continuation. -/
theorem step_terminal {m : SolanaM β} (h : m s = .ok r s') :
    (m >>= fun a => (pure a : SolanaM β)) s = .ok r s' :=
  (bind_ok_iff _ _ r s s').mpr ⟨r, s', h, rfl⟩

theorem step_final {a : β} (h : (pure a : SolanaM β) s = .ok r s') : r = a ∧ s' = s :=
  (pure_ok_iff a r s s').mp h

theorem run_ite_pos {c : Prop} [Decidable c] {t e : SolanaM β} (hc : c)
    (h : (if c then t else e) s = .ok r s') : t s = .ok r s' := by
  simp only [hc, ↓reduceIte] at h; exact h

theorem run_ite_neg {c : Prop} [Decidable c] {t e : SolanaM β} (hc : ¬ c)
    (h : (if c then t else e) s = .ok r s') : e s = .ok r s' := by
  simp only [hc, ↓reduceIte] at h; exact h

theorem run_dite_pos {c : Prop} [Decidable c] {t : c → SolanaM β} {e : ¬ c → SolanaM β}
    (hc : c) (h : (if h : c then t h else e h) s = .ok r s') : t hc s = .ok r s' := by
  simp only [hc, ↓reduceDIte] at h; exact h

theorem run_dite_neg {c : Prop} [Decidable c] {t : c → SolanaM β} {e : ¬ c → SolanaM β}
    (hc : ¬ c) (h : (if h : c then t h else e h) s = .ok r s') : e hc s = .ok r s' := by
  simp only [hc, ↓reduceDIte] at h; exact h

theorem bind_ite_pos {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α} {f : α → SolanaM β}
    (hc : c) (h : ((if c then t else e) >>= f) s = .ok r s') : (t >>= f) s = .ok r s' := by
  simp only [hc, ↓reduceIte] at h; exact h

theorem bind_ite_neg {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α} {f : α → SolanaM β}
    (hc : ¬ c) (h : ((if c then t else e) >>= f) s = .ok r s') : (e >>= f) s = .ok r s' := by
  simp only [hc, ↓reduceIte] at h; exact h

/-! #### Reads -/

theorem step_loadU8 {p o : UInt64} {f : UInt8 → SolanaM β} (h : (loadU8 p o >>= f) s = .ok r s') :
    f (s.readU8 (p + o)) s = .ok r s' :=
  SvmPeel.bind_loadU8_ok h

theorem step_loadU16 {p o : UInt64} {f : UInt16 → SolanaM β}
    (h : (loadU16 p o >>= f) s = .ok r s') : f (s.readU16 (p + o)) s = .ok r s' :=
  SvmPeel.bind_loadU16_ok h

theorem step_loadU32 {p o : UInt64} {f : UInt32 → SolanaM β}
    (h : (loadU32 p o >>= f) s = .ok r s') : f (s.readU32 (p + o)) s = .ok r s' :=
  SvmPeel.bind_loadU32_ok h

theorem step_loadU64 {p o : UInt64} {f : UInt64 → SolanaM β}
    (h : (loadU64 p o >>= f) s = .ok r s') : f (s.readU64 (p + o)) s = .ok r s' :=
  SvmPeel.bind_loadU64_ok h

theorem step_rawLoadU8 {p : Ptr} {f : UInt8 → SolanaM β} (h : (rawLoadU8 p >>= f) s = .ok r s') :
    f (s.readU8 p) s = .ok r s' :=
  SvmPeel.bind_rawLoadU8_ok h

theorem step_rawLoadU16 {p : Ptr} {f : UInt16 → SolanaM β}
    (h : (rawLoadU16 p >>= f) s = .ok r s') : f (s.readU16 p) s = .ok r s' :=
  SvmPeel.bind_rawLoadU16_ok h

theorem step_rawLoadU32 {p : Ptr} {f : UInt32 → SolanaM β}
    (h : (rawLoadU32 p >>= f) s = .ok r s') : f (s.readU32 p) s = .ok r s' :=
  SvmPeel.bind_rawLoadU32_ok h

theorem step_rawLoadU64 {p : Ptr} {f : UInt64 → SolanaM β}
    (h : (rawLoadU64 p >>= f) s = .ok r s') : f (s.readU64 p) s = .ok r s' :=
  SvmPeel.bind_rawLoadU64_ok h

theorem step_dataLen {a : AccountView} {f : UInt64 → SolanaM β}
    (h : (AccountView.dataLen a >>= f) s = .ok r s') :
    f (s.readU64 (a + ABI.accDataLenOffset)) s = .ok r s' :=
  SvmPeel.bind_dataLen_ok h

theorem step_lamports {a : AccountView} {f : UInt64 → SolanaM β}
    (h : (AccountView.lamports a >>= f) s = .ok r s') :
    f (s.readU64 (a + ABI.accLamportsOffset)) s = .ok r s' :=
  SvmPeel.bind_rawLoadU64_ok h

theorem step_isSigner {a : AccountView} {f : Bool → SolanaM β}
    (h : (AccountView.isSigner a >>= f) s = .ok r s') :
    f (s.readU8 (a + ABI.accIsSignerOffset) != 0) s = .ok r s' :=
  SvmPeel.bind_isSigner_ok h

theorem step_isWritable {a : AccountView} {f : Bool → SolanaM β}
    (h : (AccountView.isWritable a >>= f) s = .ok r s') :
    f (s.readU8 (a + ABI.accIsWritableOffset) != 0) s = .ok r s' :=
  SvmPeel.bind_isWritable_ok h

theorem step_isExecutable {a : AccountView} {f : Bool → SolanaM β}
    (h : (AccountView.isExecutable a >>= f) s = .ok r s') :
    f (s.readU8 (a + ABI.accIsExecutableOffset) != 0) s = .ok r s' := by
  obtain ⟨b, h1, h2⟩ := SvmPeel.bind_pureM_ok (hm := ⟨PureM.isExecutable a⟩) h
  obtain ⟨v, s1, h3, h4⟩ := (bind_ok_iff _ _ b s s).mp h1
  obtain ⟨hv, hs⟩ := (rawLoadU8_ok_iff _ v s s1).mp h3
  rw [hs] at h4
  obtain ⟨hb, _⟩ := (pure_ok_iff _ b s s).mp h4
  rw [hb, hv] at h2; exact h2

/-- The cursor is kept as the exact `nextCursor` result. -/
theorem step_nextCursor {a : AccountView} {f : AccountView → SolanaM β}
    (h : (AccountView.nextCursor a >>= f) s = .ok r s') :
    ∃ n, AccountView.nextCursor a s = .ok n s ∧ f n s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := ⟨PureM.nextCursor a⟩) h

theorem step_pubkeyEq {p q : Ptr} {f : Bool → SolanaM β} (h : (pubkeyEq p q >>= f) s = .ok r s') :
    f (decide (readPubkey s p = readPubkey s q)) s = .ok r s' :=
  SvmPeel.bind_pubkeyEq_ok h

theorem step_pubkeyIsZero {p : Ptr} {f : Bool → SolanaM β}
    (h : (PeelFrameAuto.pubkeyIsZero p >>= f) s = .ok r s') :
    f (decide (readPubkey s p = Pubkey.zero)) s = .ok r s' :=
  PeelFrameAuto.bind_pubkeyIsZero_ok h

/-! #### Checks -/

theorem step_requireKeyEq {p q e : UInt64} {f : Unit → SolanaM β}
    (h : (requireKeyEq p q e >>= f) s = .ok r s') :
    readPubkey s p = readPubkey s q ∧ f () s = .ok r s' :=
  PeelFrameAuto.bind_requireKeyEq_ok h

theorem step_requireKeyNe {p q e : UInt64} {f : Unit → SolanaM β}
    (h : (requireKeyNe p q e >>= f) s = .ok r s') :
    readPubkey s p ≠ readPubkey s q ∧ f () s = .ok r s' :=
  PeelFrameAuto.bind_requireKeyNe_ok h

theorem step_checkSigner {a : AccountView} {e : UInt64} {f : Unit → SolanaM β}
    (h : (checkSigner a e >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' :=
  PeelFrameAuto.bind_checkSigner_ok h

theorem step_checkWritable {a : AccountView} {e : UInt64} {f : Unit → SolanaM β}
    (h : (checkWritable a e >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsWritableOffset) ≠ 0 ∧ f () s = .ok r s' :=
  PeelFrameAuto.bind_checkWritable_ok h

theorem step_checkOwned {a : AccountView} {prog len : UInt64} {f : Unit → SolanaM β}
    (h : (checkOwned a prog len >>= f) s = .ok r s') :
    (accOwner s a = readPubkey s prog ∧ s.readU64 (a + ABI.accDataLenOffset) = len) ∧
      f () s = .ok r s' :=
  PeelFrameAuto.bind_checkOwned_ok h

theorem step_checkExecutable {a : AccountView} {e : UInt64} {f : Unit → SolanaM β}
    (h : (checkExecutable a e >>= f) s = .ok r s') :
    s.readU8 (a + ABI.accIsExecutableOffset) ≠ 0 ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instCheckExecutable a e) h
  cases u
  unfold checkExecutable at h1
  have h3 := step_isExecutable (f := fun ok => SolanaM.require ok e) h1
  obtain ⟨hg, _⟩ := (require_ok_iff _ e () s s).mp h3
  exact ⟨bne_iff_ne.mp hg, h2⟩

theorem step_checkSystemProg {a : AccountView} {f : Unit → SolanaM β}
    (h : (CPI.checkSystemProg a >>= f) s = .ok r s') :
    accKey s a = systemProgId ∧ f () s = .ok r s' :=
  PeelFrameAuto.bind_checkSystemProg_ok h

theorem step_checkTokenProg {a : AccountView} {f : Unit → SolanaM β}
    (h : (CPI.checkTokenProg a >>= f) s = .ok r s') :
    accKey s a = splTokenProgId ∧ f () s = .ok r s' :=
  PeelFrameAuto.bind_checkTokenProg_ok h

/-! #### Checked arithmetic -/

theorem step_checkedAdd64 {a b : UInt64} {f : UInt64 → SolanaM β}
    (h : (checkedAdd64 a b >>= f) s = .ok r s') :
    a.toNat + b.toNat < 2 ^ 64 ∧ f (a + b) s = .ok r s' :=
  SvmPeel.bind_checkedAdd64_ok h

theorem step_checkedSub64 {a b e : UInt64} {f : UInt64 → SolanaM β}
    (h : (checkedSub64 a b e >>= f) s = .ok r s') :
    b.toNat ≤ a.toNat ∧ f (a - b) s = .ok r s' :=
  SvmPeel.bind_checkedSub64_ok h

theorem step_checkedMul64 {a b : UInt64} {f : UInt64 → SolanaM β}
    (h : (checkedMul64 a b >>= f) s = .ok r s') :
    a.toNat * b.toNat < 2 ^ 64 ∧ f (a * b) s = .ok r s' := by
  obtain ⟨v, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hno, rfl, _, _⟩ := (checkedMul64_ok_iff a b v s s).mp h1
  exact ⟨hno, h2⟩

/-- `mulDiv64` keeps the exact floor quotient; its slow path uses 8 bytes of stack. -/
theorem step_mulDiv64 {a b d : UInt64} {f : UInt64 → SolanaM β} (hRoom : 8 ≤ s.stackSp.toNat)
    (h : (Math.mulDiv64 a b d >>= f) s = .ok r s') :
    ∃ q s₁, Math.mulDiv64 a b d s = .ok q s₁ ∧ 0 < d.toNat ∧
      q.toNat = a.toNat * b.toNat / d.toNat ∧ SymFrame (fun _ => False) s s₁ ∧
      MathSpecs.StackStep s s₁ 8 ∧ f q s₁ = .ok r s' := by
  obtain ⟨q, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  obtain ⟨hd, hq, hsp, _⟩ := Math.mulDiv64_ok_spec a b d q s s₁ hRoom h1
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hStep : MathSpecs.StackStep s s₁ 8 := by
    rcases hsp with hsp | hsp <;> refine ⟨?_, ?_⟩ <;> rw [hsp] <;>
      (try rw [u64_sub_toNat_noWrap (by rw [h8]; exact hRoom), h8]) <;> omega
  exact ⟨q, s₁, h1, hd, hq, SymFrame.of_mulDiv64 hRoom h1, hStep, h2⟩

/-- Ceil division keeps the exact quotient and uses at most eight bytes below the original stack pointer. -/
theorem step_mulDiv64Ceil {a b d : UInt64} {f : UInt64 → SolanaM β} (hRoom : 8 ≤ s.stackSp.toNat)
    (h : (Math.mulDiv64Ceil a b d >>= f) s = .ok r s') :
    ∃ q s₁, Math.mulDiv64Ceil a b d s = .ok q s₁ ∧ 0 < d.toNat ∧
      q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ SymFrame (fun _ => False) s s₁ ∧
      MathSpecs.StackStep s s₁ 8 ∧ f q s₁ = .ok r s' := by
  obtain ⟨q, s₁, run, next⟩ := (bind_ok_iff _ f r s s').mp h
  obtain ⟨hd, hq, sp, mem⟩ := Math.mulDiv64Ceil_ok_spec a b d q s s₁ hRoom run
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hStep : MathSpecs.StackStep s s₁ 8 := by
    rcases sp with sp | sp <;> refine ⟨?_, ?_⟩ <;> rw [sp] <;>
      (try rw [u64_sub_toNat_noWrap (by rw [h8]; exact hRoom), h8]) <;> omega
  have frame : SymFrame (fun _ => False) s s₁ :=
    ⟨fun x hx => mem x (Or.inr (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun hl => hx (Or.inl hl)))),
      hStep.2, (MathSpecs.mulDiv64Ceil_preservesMeta a b d s q s₁ run).1⟩
  exact ⟨q, s₁, run, hd, hq, frame, hStep, next⟩

/-! #### Input parsing (the exact parse result is kept) -/

theorem step_parseIxOnly {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parseIxOnly input >>= f) s = .ok r s') :
    ∃ v, Input.parseIxOnly input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseIxOnly input) h

theorem step_parse0 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse0 input >>= f) s = .ok r s') :
    ∃ v, Input.parse0 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse0 input) h

theorem step_parse1 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse1 input >>= f) s = .ok r s') :
    ∃ v, Input.parse1 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse1 input) h

theorem step_parse2 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse2 input >>= f) s = .ok r s') :
    ∃ v, Input.parse2 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse2 input) h

theorem step_parse3 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse3 input >>= f) s = .ok r s') :
    ∃ v, Input.parse3 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse3 input) h

theorem step_parse4 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse4 input >>= f) s = .ok r s') :
    ∃ v, Input.parse4 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse4 input) h

theorem step_parse5 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse5 input >>= f) s = .ok r s') :
    ∃ v, Input.parse5 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse5 input) h

theorem step_parse6 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse6 input >>= f) s = .ok r s') :
    ∃ v, Input.parse6 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse6 input) h

theorem step_parse7 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse7 input >>= f) s = .ok r s') :
    ∃ v, Input.parse7 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse7 input) h

theorem step_parse8 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse8 input >>= f) s = .ok r s') :
    ∃ v, Input.parse8 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse8 input) h

theorem step_parse9 {input : Ptr} {f : _ → SolanaM β}
    (h : (Input.parse9 input >>= f) s = .ok r s') :
    ∃ v, Input.parse9 input s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParse9 input) h

theorem step_parseStrict1 {input e : UInt64} {f : _ → SolanaM β}
    (h : (Input.parseStrict1 input e >>= f) s = .ok r s') :
    ∃ v, Input.parseStrict1 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseStrict1 input e) h

theorem step_parseStrict2 {input e : UInt64} {f : _ → SolanaM β}
    (h : (Input.parseStrict2 input e >>= f) s = .ok r s') :
    ∃ v, Input.parseStrict2 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseStrict2 input e) h

theorem step_parseStrict3 {input e : UInt64} {f : _ → SolanaM β}
    (h : (Input.parseStrict3 input e >>= f) s = .ok r s') :
    ∃ v, Input.parseStrict3 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseStrict3 input e) h

theorem step_parseStrict4 {input e : UInt64} {f : _ → SolanaM β}
    (h : (Input.parseStrict4 input e >>= f) s = .ok r s') :
    ∃ v, Input.parseStrict4 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseStrict4 input e) h

theorem step_parseStrict5 {input e : UInt64} {f : _ → SolanaM β}
    (h : (Input.parseStrict5 input e >>= f) s = .ok r s') :
    ∃ v, Input.parseStrict5 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseStrict5 input e) h

theorem step_parseStrict6 {input e : UInt64} {f : _ → SolanaM β}
    (h : (Input.parseStrict6 input e >>= f) s = .ok r s') :
    ∃ v, Input.parseStrict6 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseStrict6 input e) h

theorem step_parseStrict7 {input e : UInt64} {f : _ → SolanaM β}
    (h : (Input.parseStrict7 input e >>= f) s = .ok r s') :
    ∃ v, Input.parseStrict7 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseStrict7 input e) h

theorem step_parseStrict8 {input e : UInt64} {f : _ → SolanaM β}
    (h : (Input.parseStrict8 input e >>= f) s = .ok r s') :
    ∃ v, Input.parseStrict8 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instParseStrict8 input e) h

theorem step_unpack1 {input e : UInt64} {f : _ → SolanaM β}
    (h : (unpack1 input e >>= f) s = .ok r s') :
    ∃ v, unpack1 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instUnpack1 input e) h

theorem step_unpack2 {input e : UInt64} {f : _ → SolanaM β}
    (h : (unpack2 input e >>= f) s = .ok r s') :
    ∃ v, unpack2 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instUnpack2 input e) h

theorem step_unpack3 {input e : UInt64} {f : _ → SolanaM β}
    (h : (unpack3 input e >>= f) s = .ok r s') :
    ∃ v, unpack3 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instUnpack3 input e) h

theorem step_unpack4 {input e : UInt64} {f : _ → SolanaM β}
    (h : (unpack4 input e >>= f) s = .ok r s') :
    ∃ v, unpack4 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instUnpack4 input e) h

theorem step_unpack5 {input e : UInt64} {f : _ → SolanaM β}
    (h : (unpack5 input e >>= f) s = .ok r s') :
    ∃ v, unpack5 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instUnpack5 input e) h

theorem step_unpack6 {input e : UInt64} {f : _ → SolanaM β}
    (h : (unpack6 input e >>= f) s = .ok r s') :
    ∃ v, unpack6 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instUnpack6 input e) h

theorem step_unpack7 {input e : UInt64} {f : _ → SolanaM β}
    (h : (unpack7 input e >>= f) s = .ok r s') :
    ∃ v, unpack7 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instUnpack7 input e) h

theorem step_unpack8 {input e : UInt64} {f : _ → SolanaM β}
    (h : (unpack8 input e >>= f) s = .ok r s') :
    ∃ v, unpack8 input e s = .ok v s ∧ f v s = .ok r s' :=
  SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instUnpack8 input e) h

end Steps

/-! #### Mutating steps -/

section MutSteps

variable {β : Type} {r : β} {s s' : SvmState}

private theorem stackStep_zero {s₁ : SvmState} (h : s₁.stackSp = s.stackSp) :
    MathSpecs.StackStep s s₁ 0 :=
  PeelFrameAuto.StackStep.of_sp_eq 0 h

theorem step_rawStoreU8 {a : Ptr} {v : UInt8} {f : Unit → SolanaM β}
    (h : (rawStoreU8 a v >>= f) s = .ok r s') :
    ∃ s₁, s₁ = s.writeU8 a v ∧ SymFrame (WSpan a 1) s s₁ ∧ MathSpecs.StackStep s s₁ 0 ∧
      f () s₁ = .ok r s' :=
  ⟨_, rfl, SymFrame.of_writeU8 s a v, stackStep_zero rfl, SvmPeel.bind_rawStoreU8_ok h⟩

theorem step_rawStoreU16 {a : Ptr} {v : UInt16} {f : Unit → SolanaM β}
    (h : (rawStoreU16 a v >>= f) s = .ok r s') :
    ∃ s₁, s₁ = s.writeU16 a v ∧ SymFrame (WSpan a 2) s s₁ ∧ MathSpecs.StackStep s s₁ 0 ∧
      f () s₁ = .ok r s' :=
  ⟨_, rfl, SymFrame.of_writeU16 s a v, stackStep_zero rfl, SvmPeel.bind_rawStoreU16_ok h⟩

theorem step_rawStoreU32 {a : Ptr} {v : UInt32} {f : Unit → SolanaM β}
    (h : (rawStoreU32 a v >>= f) s = .ok r s') :
    ∃ s₁, s₁ = s.writeU32 a v ∧ SymFrame (WSpan a 4) s s₁ ∧ MathSpecs.StackStep s s₁ 0 ∧
      f () s₁ = .ok r s' :=
  ⟨_, rfl, SymFrame.of_writeU32 s a v, stackStep_zero rfl, SvmPeel.bind_rawStoreU32_ok h⟩

theorem step_rawStoreU64 {a v : UInt64} {f : Unit → SolanaM β}
    (h : (rawStoreU64 a v >>= f) s = .ok r s') :
    ∃ s₁, s₁ = s.writeU64 a v ∧ SymFrame (WSpan a 8) s s₁ ∧ MathSpecs.StackStep s s₁ 0 ∧
      f () s₁ = .ok r s' :=
  ⟨_, rfl, SymFrame.of_writeU64 s a v, stackStep_zero rfl, SvmPeel.bind_rawStoreU64_ok h⟩

theorem step_storeU8 {p o : UInt64} {v : UInt8} {f : Unit → SolanaM β}
    (h : (storeU8 p o v >>= f) s = .ok r s') :
    ∃ s₁, s₁ = s.writeU8 (p + o) v ∧ SymFrame (WSpan (p + o) 1) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f () s₁ = .ok r s' :=
  step_rawStoreU8 h

theorem step_storeU16 {p o : UInt64} {v : UInt16} {f : Unit → SolanaM β}
    (h : (storeU16 p o v >>= f) s = .ok r s') :
    ∃ s₁, s₁ = s.writeU16 (p + o) v ∧ SymFrame (WSpan (p + o) 2) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f () s₁ = .ok r s' :=
  step_rawStoreU16 h

theorem step_storeU32 {p o : UInt64} {v : UInt32} {f : Unit → SolanaM β}
    (h : (storeU32 p o v >>= f) s = .ok r s') :
    ∃ s₁, s₁ = s.writeU32 (p + o) v ∧ SymFrame (WSpan (p + o) 4) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f () s₁ = .ok r s' :=
  step_rawStoreU32 h

theorem step_storeU64 {p o v : UInt64} {f : Unit → SolanaM β}
    (h : (storeU64 p o v >>= f) s = .ok r s') :
    ∃ s₁, s₁ = s.writeU64 (p + o) v ∧ SymFrame (WSpan (p + o) 8) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f () s₁ = .ok r s' :=
  step_rawStoreU64 h

theorem step_storePubkeyAt {p o : UInt64} {k : Pubkey} {f : Unit → SolanaM β}
    (h : (storePubkeyAt p o k >>= f) s = .ok r s') :
    ∃ s₁, s₁ = writePubkey s (p + o) k ∧ SymFrame (WSpan (p + o) 32) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f () s₁ = .ok r s' := by
  obtain ⟨u, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u
  have hs := (storePubkeyAt_ok_iff p o k s s₁).mp h1
  exact ⟨s₁, hs, hs ▸ SymFrame.of_writePubkey s _ k, stackStep_zero (by rw [hs]; rfl), h2⟩

theorem step_addU64At {p o d : UInt64} {f : UInt64 → SolanaM β}
    (h : (addU64At p o d >>= f) s = .ok r s') :
    ∃ s₁, (s.readU64 (p + o)).toNat + d.toNat < 2 ^ 64 ∧
      s₁ = s.writeU64 (p + o) (s.readU64 (p + o) + d) ∧ SymFrame (WSpan (p + o) 8) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f (s.readU64 (p + o) + d) s₁ = .ok r s' := by
  obtain ⟨v, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  obtain ⟨hno, rfl, _, hs⟩ := (addU64At_ok_iff p o d v s s₁).mp h1
  exact ⟨s₁, hno, hs, hs ▸ SymFrame.of_writeU64 s _ _, stackStep_zero (by rw [hs]; rfl), h2⟩

theorem step_addU64AtErr {p o d e : UInt64} {f : UInt64 → SolanaM β}
    (h : (addU64AtErr p o d e >>= f) s = .ok r s') :
    ∃ s₁, (s.readU64 (p + o)).toNat + d.toNat < 2 ^ 64 ∧
      s₁ = s.writeU64 (p + o) (s.readU64 (p + o) + d) ∧ SymFrame (WSpan (p + o) 8) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f (s.readU64 (p + o) + d) s₁ = .ok r s' := by
  obtain ⟨v, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  obtain ⟨hno, rfl, _, hs⟩ := (addU64AtErr_ok_iff p o d e v s s₁).mp h1
  exact ⟨s₁, hno, hs, hs ▸ SymFrame.of_writeU64 s _ _, stackStep_zero (by rw [hs]; rfl), h2⟩

/-- `LeanSVM.subU64At` with its explicit error code. -/
theorem step_subU64AtErr {p o d e : UInt64} {f : UInt64 → SolanaM β}
    (h : (subU64At p o d e >>= f) s = .ok r s') :
    ∃ s₁, d.toNat ≤ (s.readU64 (p + o)).toNat ∧
      s₁ = s.writeU64 (p + o) (s.readU64 (p + o) - d) ∧ SymFrame (WSpan (p + o) 8) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f (s.readU64 (p + o) - d) s₁ = .ok r s' := by
  obtain ⟨v, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  obtain ⟨hle, rfl, _, hs⟩ := (subU64At_ok_iff p o d e v s s₁).mp h1
  exact ⟨s₁, hle, hs, hs ▸ SymFrame.of_writeU64 s _ _, stackStep_zero (by rw [hs]; rfl), h2⟩

theorem step_pubkeyCopy {dst src : Ptr} {f : Unit → SolanaM β}
    (h : (pubkeyCopy dst src >>= f) s = .ok r s') :
    ∃ s₁, pubkeyCopy dst src s = .ok () s₁ ∧ SymFrame (WSpan dst 32) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f () s₁ = .ok r s' := by
  obtain ⟨u, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u
  exact ⟨s₁, h1, SymFrame.of_pubkeyCopy h1, stackStep_zero (PeelFrameAuto.pubkeyCopy_stackSp h1),
    h2⟩

theorem step_zeroWords {base off n : UInt64} {f : Unit → SolanaM β}
    (h : (CPI.zeroWords base off n >>= f) s = .ok r s') :
    ∃ s₁, CPI.zeroWords base off n s = .ok () s₁ ∧
      SymFrame (WSpan (base + off) (n.toNat * 8)) s s₁ ∧ MathSpecs.StackStep s s₁ 0 ∧
      f () s₁ = .ok r s' := by
  obtain ⟨u, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u
  exact ⟨s₁, h1, SymFrame.of_zeroWords h1, stackStep_zero (PeelFrameAuto.zeroWords_stackSp h1),
    h2⟩

/-- The exact writeback window enforced by the CPI runtime for this invocation. -/
def cpiWriteback (s : SvmState) (ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64) (p : Ptr) : Prop :=
  let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated
  cpiAddrWritable s.mem (s.cpiHandler s.mem inv).2 inv p = true

/-- Keep the return code and runtime writeback frame. A nonzero code preserves the entire input state. -/
theorem step_sysInvokeSignedC {ip ap al sp sl : UInt64} {f : UInt64 → SolanaM β}
    (h : (sysInvokeSignedC ip ap al sp sl >>= f) s = .ok r s') :
    ∃ rc s₁, sysInvokeSignedC ip ap al sp sl s = .ok rc s₁ ∧ (rc ≠ 0 → s₁ = s) ∧
      (rc = 0 →
        let inv := decodeCpiInvocation s.mem ip ap al sp sl s.callerProgramId s.txDataAllocated
        ip ≠ 0 ∧ al ≤ 255 ∧ cpiPrivilegesValid s.mem inv = true) ∧
      SymFrame (cpiWriteback s ip ap al sp sl) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f rc s₁ = .ok r s' := by
  obtain ⟨rc, s₁, run, next⟩ := (bind_ok_iff _ f r s s').mp h
  obtain ⟨failState, mem⟩ := sysInvokeSignedC_preserves_non_writable ip ap al sp sl s s₁ rc run
  have hSp := (sysInvokeSignedC_preserves_caller_meta ip ap al sp sl s s₁ rc run).1
  refine ⟨rc, s₁, run, failState, ?_, SymFrame.of_sysInvokeSignedC run ?_, stackStep_zero hSp, next⟩
  · intro hRc
    obtain ⟨hPtr, hLen, hPrivileges, _⟩ := sysInvokeSignedC_ok0_elim ip ap al sp sl s s₁ (hRc ▸ run)
    exact ⟨hPtr, hLen, hPrivileges⟩
  · exact fun p hp => mem p (Bool.eq_false_iff.mpr fun hw => hp (Or.inr hw))

/-- Keep the null-pointer return code or the validated pointer and the five clock readbacks. -/
theorem step_sysGetClock {p : Ptr} {f : UInt64 → SolanaM β}
    (h : (sysGetClock p >>= f) s = .ok r s') :
    ∃ rc s₁, sysGetClock p s = .ok rc s₁ ∧
      ((p = 0 ∧ rc = 1 ∧ s₁ = s) ∨
        (p ≠ 0 ∧ p.toNat < ACC_MEM_LO.toNat ∧ p.toNat % 8 = 0 ∧ rc = 0 ∧
          s₁.readU64 p = s.slot ∧ s₁.readU64 (p + 8) = s.epochStartTimestamp ∧
          s₁.readU64 (p + 16) = s.epoch ∧ s₁.readU64 (p + 24) = s.leaderScheduleEpoch ∧
          s₁.readU64 (p + 32) = s.unixTimestamp)) ∧
      SymFrame (WSpan p 40) s s₁ ∧ MathSpecs.StackStep s s₁ 0 ∧ f rc s₁ = .ok r s' := by
  obtain ⟨rc, s₁, run, next⟩ := (bind_ok_iff _ f r s s').mp h
  have frame : SymFrame (WSpan p 40) s s₁ ∧ s₁.stackSp = s.stackSp := by
    unfold sysGetClock at run
    split at run
    · cases run
      exact ⟨SymFrame.refl _ _, rfl⟩
    · split at run
      · cases run
      · cases run
        refine ⟨⟨fun x hx => ?_, Nat.le_refl _, rfl⟩, rfl⟩
        have outside (off : UInt64) (fit : off.toNat + 8 ≤ 40) : ¬ WSpan (p + off) 8 x :=
          WSpan.not_of_shift fun hw => hx (Or.inr (hw.mono fit))
        rw [mem_writeU64_of_not_wspan _ _ (outside 32 (by decide)),
          mem_writeU64_of_not_wspan _ _ (outside 24 (by decide)),
          mem_writeU64_of_not_wspan _ _ (outside 16 (by decide)),
          mem_writeU64_of_not_wspan _ _ (outside 8 (by decide)),
          mem_writeU64_of_not_wspan _ _ (fun hw => hx (Or.inr (hw.mono (by decide))))]
  refine ⟨rc, s₁, run, ?_, frame.1, stackStep_zero frame.2, next⟩
  by_cases hz : p = 0
  · rw [(sysGetClock_spec p s).1 hz] at run
    cases run
    exact Or.inl ⟨hz, rfl, rfl⟩
  · have good : ¬ (p.toNat ≥ ACC_MEM_LO.toNat ∨ p.toNat % 8 ≠ 0) := by
      intro bad
      rw [sysGetClock_abort p s bad] at run
      cases run
    have bound := Nat.lt_of_not_ge (fun h => good (Or.inl h))
    have align := Classical.not_not.mp (fun h => good (Or.inr h))
    obtain ⟨t, hRun, fields⟩ := (sysGetClock_spec p s).2 hz bound align
    rw [hRun] at run
    cases run
    exact Or.inr ⟨hz, bound, align, rfl, fields⟩

/-- `stackAlloc` names the fresh buffer `p` and the post-state; it needs room to not wrap. -/
theorem step_stackAlloc {size : UInt64} {f : Ptr → SolanaM β}
    (hRoom : ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ≤ s.stackSp.toNat)
    (h : (stackAlloc size >>= f) s = .ok r s') :
    ∃ p s₁, p = s.stackSp - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8) ∧ s₁ = withStackSp s p ∧
      p.toNat + ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat = s.stackSp.toNat ∧
      SymFrame (fun _ => False) s s₁ ∧
      MathSpecs.StackStep s s₁ ((size + 7) &&& 0xFFFFFFFFFFFFFFF8).toNat ∧ f p s₁ = .ok r s' := by
  obtain ⟨p, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  have hF := SymFrame.of_stackAlloc hRoom h1
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff size p s s₁).mp h1
  have hp := u64_sub_toNat_noWrap hRoom
  exact ⟨_, _, rfl, rfl, by omega, hF, ⟨by rw [withStackSp_stackSp]; omega, hF.spLe⟩, h2⟩

theorem step_log64 {a b c d e : UInt64} {f : Unit → SolanaM β}
    (h : (log64 a b c d e >>= f) s = .ok r s') :
    ∃ s₁, log64 a b c d e s = .ok () s₁ ∧ s₁.mem = s.mem ∧ SymFrame (fun _ => False) s s₁ ∧
      MathSpecs.StackStep s s₁ 0 ∧ f () s₁ = .ok r s' := by
  obtain ⟨u, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u
  have hF := SymFrame.of_log64 h1
  have hm : s₁.mem = s.mem ∧ s₁.stackSp = s.stackSp := by
    unfold log64 sysLog64 at h1; cases h1; exact ⟨rfl, rfl⟩
  exact ⟨s₁, h1, hm.1, hF, stackStep_zero hm.2, h2⟩

theorem step_sysLogComputeUnits {f : Unit → SolanaM β}
    (h : (sysLogComputeUnits >>= f) s = .ok r s') : f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok (hm := PeelFrameAuto.instSysLogComputeUnits) h
  cases u; exact h2

/-- Any action with a `WritesWithin` footprint, e.g. an `svm_struct` setter with its
    generated `set_<f>_writesWithin`, or a summarised program helper. -/
theorem step_setField {α : Type} {R : Ptr → Prop} {m : SolanaM α} {f : α → SolanaM β}
    (hW : WritesWithin R m) (hSp : PreservesStackSp m) (hMeta : PreservesMeta m)
    (h : (m >>= f) s = .ok r s') :
    ∃ a s₁, m s = .ok a s₁ ∧ SymFrame R s s₁ ∧ MathSpecs.StackStep s s₁ 0 ∧
      f a s₁ = .ok r s' := by
  obtain ⟨a, s₁, h1, h2⟩ := (bind_ok_iff m f r s s').mp h
  exact ⟨a, s₁, h1, SymFrame.of_writesWithin hW hSp hMeta h1, stackStep_zero (hSp s a s₁ h1), h2⟩

end MutSteps

/-! ### 5. Engine support lemmas -/

section EngineLemmas

variable {β : Type} {r : β} {s s' : SvmState}

theorem step_bind_assoc {α γ : Type} {m : SolanaM α} {g : α → SolanaM γ} {f : γ → SolanaM β}
    (h : ((m >>= g) >>= f) s = .ok r s') : (m >>= fun a => g a >>= f) s = .ok r s' := by
  obtain ⟨c, s₂, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  obtain ⟨a, s₁, h3, h4⟩ := (bind_ok_iff m g c s s₂).mp h1
  exact (bind_ok_iff _ _ r s s').mpr ⟨a, s₁, h3, (bind_ok_iff _ _ r s₁ s').mpr ⟨c, s₂, h4, h2⟩⟩

theorem stackSp_writeU8 (s : SvmState) (a : Ptr) (v : UInt8) :
    (s.writeU8 a v).stackSp = s.stackSp := rfl
theorem stackSp_writeU16 (s : SvmState) (a : Ptr) (v : UInt16) :
    (s.writeU16 a v).stackSp = s.stackSp := rfl
theorem stackSp_writeU32 (s : SvmState) (a : Ptr) (v : UInt32) :
    (s.writeU32 a v).stackSp = s.stackSp := rfl
theorem stackSp_writeU64 (s : SvmState) (a : Ptr) (v : UInt64) :
    (s.writeU64 a v).stackSp = s.stackSp := rfl
theorem stackSp_writePubkey (s : SvmState) (a : Ptr) (k : Pubkey) :
    (writePubkey s a k).stackSp = s.stackSp := rfl

theorem stackSp_toNat_of_eq {a b : SvmState} (h : b = a) : b.stackSp.toNat = a.stackSp.toNat :=
  h ▸ rfl

private theorem storePubkeyAt_writeEq {p o : Ptr} {k : Pubkey} {u : Unit}
    (h : storePubkeyAt p o k s = .ok u s') : s' = writePubkey s (p + o) k := by
  cases u
  exact (storePubkeyAt_ok_iff p o k s s').mp h

end EngineLemmas

/-! ### 6. The `svm_symexec` engine -/

namespace Engine

open Lean Meta Elab Tactic

/-- `maxSteps` bounds the run; `split` case-splits branches that the context does not decide. -/
structure Config where
  maxSteps : Nat := 1000
  split : Bool := false

declare_config_elab elabConfig Config

/-- A step rule: the eliminator theorem and the base name of the facts it introduces. -/
structure Rule where
  thm : Name
  fact : Name

private def ruleTable : List (Name × Name × Name) :=
  [(``SolanaM.require, ``step_require, `hreq), (``Pure.pure, ``step_pure, `hpure),
   (``SolanaM.pure, ``step_pure, `hpure),
   (``loadU8, ``step_loadU8, `hld), (``loadU16, ``step_loadU16, `hld),
   (``loadU32, ``step_loadU32, `hld), (``loadU64, ``step_loadU64, `hld),
   (``rawLoadU8, ``step_rawLoadU8, `hld), (``rawLoadU16, ``step_rawLoadU16, `hld),
   (``rawLoadU32, ``step_rawLoadU32, `hld), (``rawLoadU64, ``step_rawLoadU64, `hld),
   (``AccountView.dataLen, ``step_dataLen, `hld), (``AccountView.lamports, ``step_lamports, `hld),
   (``AccountView.isSigner, ``step_isSigner, `hld),
   (``AccountView.isWritable, ``step_isWritable, `hld),
   (``AccountView.isExecutable, ``step_isExecutable, `hld),
   (``AccountView.nextCursor, ``step_nextCursor, `hcursor),
   (``pubkeyEq, ``step_pubkeyEq, `hld), (``PeelFrameAuto.pubkeyIsZero, ``step_pubkeyIsZero, `hld),
   (``requireKeyEq, ``step_requireKeyEq, `hkey), (``requireKeyNe, ``step_requireKeyNe, `hkeyNe),
   (``checkSigner, ``step_checkSigner, `hsigner),
   (``AccountView.requireSigner, ``step_checkSigner, `hsigner),
   (``checkWritable, ``step_checkWritable, `hwritable),
   (``AccountView.requireWritable, ``step_checkWritable, `hwritable),
   (``checkOwned, ``step_checkOwned, `howned), (``checkExecutable, ``step_checkExecutable, `hexec),
   (``CPI.checkSystemProg, ``step_checkSystemProg, `hsysProg),
   (``CPI.checkTokenProg, ``step_checkTokenProg, `htokProg),
   (``CPI.checkTokenOr2022Prog, ``PeelFrameAuto.bind_checkTokenOr2022Prog_ok, `htokProg),
   (``checkMagic, ``PeelFrameAuto.bind_checkMagic_ok, `hmagic),
   (``checkOwnedMagic, ``PeelFrameAuto.bind_checkOwnedMagic_ok, `howned),
   (``checkUninit, ``PeelFrameAuto.bind_checkUninit_ok, `huninit),
   (``checkUninitErr, ``PeelFrameAuto.bind_checkUninitErr_ok, `huninit),
   (``AccountView.readDataU8, ``PeelFrameAuto.bind_readDataU8_ok, `hld),
   (``AccountView.readDataU32, ``PeelFrameAuto.bind_readDataU32_ok, `hld),
   (``AccountView.readDataU64, ``PeelFrameAuto.bind_readDataU64_ok, `hld),
   (``readIxTag, ``PeelFrameAuto.bind_readIxTag_ok, `hix),
   (``readIxU8, ``PeelFrameAuto.bind_readIxU8_ok, `hix),
   (``readIxU64, ``PeelFrameAuto.bind_readIxU64_ok, `hix),
   (``loadPubkeyAt, ``PeelFrameAuto.bind_loadPubkeyAt_ok, `hld),
   (``checkedAdd64, ``step_checkedAdd64, `hadd), (``checkedSub64, ``step_checkedSub64, `hsub),
   (``checkedMul64, ``step_checkedMul64, `hmul), (``Math.mulDiv64, ``step_mulDiv64, `hmulDiv),
   (``Math.mulDiv64Ceil, ``step_mulDiv64Ceil, `hmulDiv),
   (``Input.parseIxOnly, ``step_parseIxOnly, `hparse),
   (``Input.parse0, ``step_parse0, `hparse), (``Input.parse1, ``step_parse1, `hparse),
   (``Input.parse2, ``step_parse2, `hparse), (``Input.parse3, ``step_parse3, `hparse),
   (``Input.parse4, ``step_parse4, `hparse), (``Input.parse5, ``step_parse5, `hparse),
   (``Input.parse6, ``step_parse6, `hparse), (``Input.parse7, ``step_parse7, `hparse),
   (``Input.parse8, ``step_parse8, `hparse), (``Input.parse9, ``step_parse9, `hparse),
   (``Input.parseStrict1, ``step_parseStrict1, `hparse),
   (``Input.parseStrict2, ``step_parseStrict2, `hparse),
   (``Input.parseStrict3, ``step_parseStrict3, `hparse),
   (``Input.parseStrict4, ``step_parseStrict4, `hparse),
   (``Input.parseStrict5, ``step_parseStrict5, `hparse),
   (``Input.parseStrict6, ``step_parseStrict6, `hparse),
   (``Input.parseStrict7, ``step_parseStrict7, `hparse),
   (``Input.parseStrict8, ``step_parseStrict8, `hparse),
   (``unpack1, ``step_unpack1, `hparse), (``unpack2, ``step_unpack2, `hparse),
   (``unpack3, ``step_unpack3, `hparse), (``unpack4, ``step_unpack4, `hparse),
   (``unpack5, ``step_unpack5, `hparse), (``unpack6, ``step_unpack6, `hparse),
   (``unpack7, ``step_unpack7, `hparse), (``unpack8, ``step_unpack8, `hparse),
   (``sysLogComputeUnits, ``step_sysLogComputeUnits, `hlog),
   (``storeU8, ``step_storeU8, `hst), (``storeU16, ``step_storeU16, `hst),
   (``storeU32, ``step_storeU32, `hst), (``storeU64, ``step_storeU64, `hst),
   (``rawStoreU8, ``step_rawStoreU8, `hst), (``rawStoreU16, ``step_rawStoreU16, `hst),
   (``rawStoreU32, ``step_rawStoreU32, `hst), (``rawStoreU64, ``step_rawStoreU64, `hst),
   (``storePubkeyAt, ``step_storePubkeyAt, `hst), (``addU64At, ``step_addU64At, `hadd),
   (``addU64AtErr, ``step_addU64AtErr, `hadd), (``subU64At, ``step_subU64AtErr, `hsub),
   (``pubkeyCopy, ``step_pubkeyCopy, `hcopy), (``CPI.zeroWords, ``step_zeroWords, `hzero),
   (``sysInvokeSignedC, ``step_sysInvokeSignedC, `hcpi),
   (``sysGetClock, ``step_sysGetClock, `hclock), (``getClock, ``step_sysGetClock, `hclock),
   (``stackAlloc, ``step_stackAlloc, `halloc), (``log64, ``step_log64, `hlog),
   (``sysLog64, ``step_log64, `hlog)]

/-- Head constant of an action ↦ its eliminator. -/
def builtinRules : Std.HashMap Name Rule :=
  ruleTable.foldl (fun m (k, t, f) => m.insert k ⟨t, f⟩) {}

private abbrev RuleMap := Std.HashMap Name RuleRegistry.Rule

private structure Ctx where
  cfg : Config
  rules : RuleMap
  inline : Std.HashSet Name := {}
  frameName : Name := `hframe
  stackName : Name := `hstack

private structure St where
  h : FVarId
  frame? : Option FVarId := none
  stack? : Option FVarId := none
  states : Array FVarId := #[]
  base : String := "s"
  idx : Nat := 0
  steps : Nat := 0
  /-- Set when a rule produced no continuation: nothing further can be executed. -/
  stopped : Bool := false

/-- `fn s = rhs` with its `Eq` head and carrier. -/
private def runParts? (ty : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Eq 3 then
    match ty.appFn!.appArg!.consumeMData with
    | .app fn s => some (ty.appFn!.appFn!.appFn!, ty.appFn!.appFn!.appArg!, fn, s, ty.appArg!)
    | _ => none
  else none

private def writeEqOfRun? (h fn s ok : Expr) : MetaM (Option Expr) := do
  unless ok.isAppOfArity ``SvmStep.ok 3 do return none
  if fn.isAppOfArity ``storePubkeyAt 3 then return some (← mkAppM ``storePubkeyAt_writeEq #[h])
  let stores : List (Name × Nat × Name) :=
    [(``rawStoreU8, 2, ``rawStoreU8_ok_iff), (``rawStoreU16, 2, ``rawStoreU16_ok_iff),
     (``rawStoreU32, 2, ``rawStoreU32_ok_iff), (``rawStoreU64, 2, ``rawStoreU64_ok_iff),
     (``storeU8, 3, ``storeU8_ok_iff), (``storeU16, 3, ``storeU16_ok_iff),
     (``storeU32, 3, ``storeU32_ok_iff), (``storeU64, 3, ``storeU64_ok_iff)]
  for (op, arity, thm) in stores do
    unless fn.isAppOfArity op arity do continue
    let iff ← mkAppM thm (fn.getAppArgs ++ #[ok.getArg! 1, s, ok.getArg! 2])
    return some (← mkAppM ``Iff.mp #[iff, h])
  return none

private def shortName (c : Name) : Name :=
  match c with
  | .str _ s => Name.mkSimple ("h" ++ s)
  | _ => `hop

/-- Zeta, beta and matcher reduction at the head only. -/
private def normHead : Nat → Expr → MetaM Expr
  | 0, e => pure e
  | fuel + 1, e => do
    let e := e.consumeMData.headBeta
    match e with
    | .letE _ _ v b _ => normHead fuel (b.instantiate1 v)
    | _ =>
      if e.getAppFn.isConst then
        -- keep matches on variables so that `destruct` can name the components
        if let some app ← matchMatcherApp? e then
          if app.discrs.any (·.isFVar) then return e
        if let .reduced e' ← reduceMatcher? e then return ← normHead fuel e'
      return e

private def isFalseFn (W : Expr) : Bool :=
  match W.consumeMData with
  | .lam _ _ b _ => b.consumeMData.isConstOf ``False
  | _ => false

private def subscript (n : Nat) : String :=
  String.ofList ((toString n).toList.map fun c =>
    Char.ofNat ('₀'.toNat + (c.toNat - '0'.toNat)))

private def freshName (base : Name) : MetaM Name := do
  return (← getLCtx).getUnusedName base

private def goodBinder? (e : Expr) : Option Name :=
  match e.consumeMData with
  | .lam n _ _ _ => if n.hasMacroScopes || n.isInaccessibleUserName || n.isAnonymous ||
      (n.toString.startsWith "__") then none else some n
  | _ => none

/-- Replace `h` by a new hypothesis with the same name. -/
private def replaceH (g : MVarId) (h : FVarId) (ty pf : Expr) : MetaM (FVarId × MVarId) := do
  let n ← h.getUserName
  let g ← g.assert n ty pf
  let (h', g) ← g.intro1P
  let g ← g.tryClear h
  return (h', g)

/-! #### Closing side conditions -/

private def arithUnfolds : Array Name :=
  #[``WSpan, ``inSpan, ``inSpanNat, ``spansDisjoint, ``SpanValid, ``WireAuto.CpiBufAuto.inAccMem,
    ``MathSpecs.StackRoom, ``MathSpecs.StackStep, ``AccountView.dataPtr, ``AccountView.keyPtr,
    ``AccountView.ownerPtr, ``STACK_MEM_HI, ``STACK_MEM_LO, ``ACC_MEM_LO, ``ABI.accDataOffset,
    ``ABI.accKeyOffset, ``ABI.accOwnerOffset, ``ABI.accLamportsOffset, ``ABI.accDataLenOffset,
    ``ABI.accIsSignerOffset, ``ABI.accIsWritableOffset, ``ABI.accIsExecutableOffset]

private def arithLemmas : Array Name :=
  #[``UInt64.toNat_add, ``UInt64.le_iff_toNat_le, ``UInt64.lt_iff_toNat_lt,
    ``stackSp_writeU8, ``stackSp_writeU16, ``stackSp_writeU32, ``stackSp_writeU64,
    ``stackSp_writePubkey, ``withStackSp_stackSp, ``ne_eq]

private def guardLemmas : Array Name :=
  #[``decide_eq_true_eq, ``beq_iff_eq, ``bne_iff_ne, ``Bool.not_eq_true', ``Bool.and_eq_true,
    ``Bool.or_eq_true, ``decide_eq_false_iff_not, ``Bool.not_eq_eq_eq_not, ``Bool.not_true,
    ``Bool.not_false, ``Nat.add_zero, ``Nat.zero_add]

private def logicLemmas : Array Name :=
  #[``eq_self_iff_true, ``ne_eq, ``not_true_eq_false, ``not_false_eq_true, ``true_and,
    ``and_true, ``false_and, ``and_false, ``true_or, ``or_true, ``false_or, ``or_false,
    ``Bool.true_eq_false, ``Bool.false_eq_true, ``Classical.not_not]

private def mkCtx (lemmas unfolds : Array Name) (extra : Array FVarId := #[]) :
    MetaM Simp.Context := do
  let mut st : SimpTheorems := {}
  for n in lemmas do st ← st.addConst n
  for n in unfolds do st ← st.addDeclToUnfold n
  for fv in extra do
    st ← st.add (.fvar fv) #[] (mkFVar fv)
  Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[st])
    (congrTheorems := ← getSimpCongrTheorems)

private def numeric (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  return ty.isConstOf ``Nat || ty.isConstOf ``UInt64 || ty.isConstOf ``Int

/-- Hypotheses worth handing to `omega`. -/
private partial def arithRelevant (t : Expr) : MetaM Bool := do
  let t := t.consumeMData
  match t.getAppFn.constName? with
  | some c =>
    if (arithUnfolds.contains c) || c == ``WireAuto.CpiBufAuto.Avoids then return true
    if c == ``LE.le || c == ``LT.lt || c == ``GE.ge || c == ``GT.gt then return true
    if c == ``Eq || c == ``Ne then return ← numeric (t.getArg! 0)
    if c == ``Not then return ← arithRelevant t.appArg!
    if c == ``And || c == ``Or then
      return (← arithRelevant (t.getArg! 0)) || (← arithRelevant (t.getArg! 1))
    return false
  | none => return false

/-- Every closed `UInt64.toNat a` subterm. -/
private def toNatAtoms : Expr → Array Expr → Array Expr
  | e@(.app f a), acc =>
    let acc := if e.isAppOfArity ``UInt64.toNat 1 && !a.hasLooseBVars && !acc.contains a then
      acc.push a else acc
    toNatAtoms a (toNatAtoms f acc)
  | .lam _ d b _, acc => toNatAtoms b (toNatAtoms d acc)
  | .forallE _ d b _, acc => toNatAtoms b (toNatAtoms d acc)
  | .mdata _ b, acc => toNatAtoms b acc
  | _, acc => acc

private def mkSpFun : MetaM Expr :=
  withLocalDeclD `σ (mkConst ``SvmState) fun σ => do
    mkLambdaFVars #[σ] (← mkAppM ``UInt64.toNat #[← mkAppM ``SvmState.stackSp #[σ]])

/-- Stack-pointer facts from local frames and exact state equations. -/
private def addSpFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut hs : Array Hypothesis := #[]
  let spFun ← mkSpFun
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``SymFrame 3 then
      let pf ← mkAppM ``SymFrame.spLe #[d.toExpr]
      hs := hs.push { userName := `hsp, type := ← inferType pf, value := pf }
      continue
    let pf? ← stackEq? d.toExpr t spFun
    if let some pf := pf? then
      hs := hs.push { userName := `hsp, type := ← Core.betaReduce (← inferType pf), value := pf }
  let (_, g) ← g.assertHypotheses hs
  return g
where
  stackEq? (h t spFun : Expr) : MetaM (Option Expr) := do
    if let some (ty, _, _) := t.eq? then
      if ty.isConstOf ``SvmState then return some (← mkAppM ``congrArg #[spFun, h])
    if let some (_, _, fn, s, ok) := runParts? t then
      if fn.isAppOfArity ``pubkeyCopy 2 && ok.isAppOfArity ``SvmStep.ok 3 then
        let effects ← mkAppM ``SymFrame.pubkeyCopy_effects #[h]
        let eq ← mkAppM ``And.left #[← mkAppM ``And.right #[effects]]
        return some (← mkAppM ``congrArg #[mkConst ``UInt64.toNat, eq])
      if let some eq ← writeEqOfRun? h fn s ok then return some (← mkAppM ``congrArg #[spFun, eq])
    return none

/-- Run `tac` on `g`; succeed only if it closes `g` without logging errors. -/
def runQuiet (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  let log ← Core.getMessageLog
  Core.setMessageLog {}
  try
    let gs ← Tactic.run g (evalTactic tac)
    let ok := gs.isEmpty && !(← Core.getMessageLog).hasErrors
    Core.setMessageLog log
    unless ok do saved.restore
    return ok
  catch _ =>
    saved.restore
    Core.setMessageLog log
    return false

/-- Close an arithmetic goal over `UInt64.toNat`, spans and local stack pointers. -/
def arithClose (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let g ← addSpFacts g
    let relevant ← g.withContext do
      let mut out := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        if ← isProp d.type then
          if ← arithRelevant (← instantiateMVars d.type) then out := out.push d.fvarId
      return out
    let ctx ← mkCtx arithLemmas arithUnfolds
    let (res, _) ← simpGoal g ctx #[← Simp.getSimprocs] (fvarIdsToSimp := relevant)
    let some (_, g) := res | return true
    -- `omega` needs the `2 ^ 64` bound of every `UInt64.toNat` atom.
    let g ← g.withContext do
      let mut atoms : Array Expr := toNatAtoms (← instantiateMVars (← g.getType)) #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail && (← isProp d.type) then
          atoms := toNatAtoms (← instantiateMVars d.type) atoms
      let mut hs : Array Hypothesis := #[]
      for a in atoms do
        let pf := mkApp (mkConst ``UInt64.toNat_lt) a
        hs := hs.push { userName := `hlt, type := ← inferType pf, value := pf }
        -- named constants such as `svm_struct` field offsets
        if !a.hasFVar && !a.hasMVar && a.getAppFn.isConst && !a.isAppOf ``OfNat.ofNat then
          try
            let v ← whnfD (mkApp (mkConst ``UInt64.toNat) a)
            if let some n := v.rawNatLit? <|> v.nat? then
              let ty ← mkEq (mkApp (mkConst ``UInt64.toNat) a) (mkNatLit n)
              hs := hs.push { userName := `hval, type := ty, value := ← mkEqRefl (mkNatLit n) }
          catch _ => pure ()
      return (← g.assertHypotheses hs).2
    if ← runQuiet g (← `(tactic| omega)) then return true
    saved.restore; return false
  catch _ =>
    saved.restore; return false

/-! #### Running eliminators -/

/-- Instantiate `thm`, placing `provided` into its trailing explicit premises (last first).
    Instances are synthesised; other explicit premises are returned as side goals. -/
private def instRule (thm : Name) (provided : Array Expr) : MetaM (Expr × Expr × Array MVarId) := do
  let c ← mkConstWithFreshMVarLevels thm
  let (args, bis, concl) ← forallMetaTelescopeReducing (← inferType c)
  let mut j := args.size
  for k in [:provided.size] do
    let pf := provided[provided.size - 1 - k]!
    let pTy ← inferType pf
    let mut placed := false
    while j > 0 && !placed do
      j := j - 1
      if bis[j]! != .default then continue
      if ← isDefEq (← inferType args[j]!) pTy then
        args[j]!.mvarId!.assign pf
        placed := true
    unless placed do throwError "svm_symexec: `{thm}` does not apply to{indentExpr pTy}"
  for i in [:args.size] do
    if bis[i]! == .instImplicit then
      let a := args[i]!
      unless ← a.mvarId!.isAssigned do
        a.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType a)))
  let mut side := #[]
  for i in [:args.size] do
    let a := args[i]!
    if bis[i]! == .default && !(← a.mvarId!.isAssigned) then
      let m ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType a)) `side
      a.mvarId!.assign m
      side := side.push m.mvarId!
  let pf ← instantiateMVars (mkAppN c args)
  let ty ← instantiateMVars concl
  if ty.hasExprMVar then throwError "svm_symexec: cannot infer all arguments of `{thm}`"
  return (pf, ty, side)

/-- Close a side condition by `assumption` or arithmetic. -/
def closeSide (m : MVarId) : TacticM Bool := do
  if ← m.assumptionCore then return true
  arithClose m

/-- Output of `decompose`: introduced variables (with `true` for states), leaves, temporaries. -/
private structure Dec where
  vars : Array (FVarId × Bool) := #[]
  leaves : Array (Expr × Expr) := #[]
  temps : Array FVarId := #[]

/-- Destructure `∃`/`∧` trees; existentials are eliminated with `Exists.elim` (Prop goals). -/
private def decompose : Nat → MVarId → Expr → Expr → St → Name → Dec → MetaM (MVarId × St × Dec)
  | 0, g, pf, ty, st, _, d => return (g, st, { d with leaves := d.leaves.push (pf, ty) })
  | fuel + 1, g, pf, ty, st, valName, d => do
    let ty := (← instantiateMVars ty).consumeMData.headBeta
    if ty.isAppOfArity ``And 2 then
      let a := ty.getArg! 0
      let b := ty.getArg! 1
      let (g, st, d) ← decompose fuel g (mkApp3 (mkConst ``And.left) a b pf) a st valName d
      return ← decompose fuel g (mkApp3 (mkConst ``And.right) a b pf) b st valName d
    if ty.isAppOfArity ``Exists 2 && (← isProp (← g.getType)) then
      let α := ty.getArg! 0
      let p := ty.getArg! 1
      let isState := (← whnfR α).isConstOf ``SvmState
      let (n, st) ← g.withContext do
        if isState then
          let st := { st with idx := st.idx + 1 }
          pure (← freshName (Name.mkSimple (st.base ++ subscript st.idx)), st)
        else
          let dflt := match p with | .lam n .. => n | _ => `v
          pure (← freshName (if valName.isAnonymous then dflt else valName), st)
      let G ← g.getType
      let body := match p with
        | .lam _ _ b _ => b
        | _ => mkApp p (.bvar 0)
      let kTy := Expr.forallE n α (Expr.forallE `hres body G .default) .default
      let k ← mkFreshExprSyntheticOpaqueMVar kTy
      g.assign (mkApp5 (mkConst ``Exists.elim [← getLevel α]) α p G pf k)
      let (x, k) ← k.mvarId!.intro n
      let (hp, k) ← k.intro `hres
      let st := if isState then { st with states := st.states.push x } else st
      let d := { d with vars := d.vars.push (x, isState), temps := d.temps.push hp }
      return ← k.withContext do
        decompose fuel k (mkFVar hp) (← hp.getType) st (if isState then valName else .anonymous) d
    return (g, st, { d with leaves := d.leaves.push (pf, ty) })

private def foldFrame (acc? : Option FVarId) (leaf : Expr) : MetaM (Expr × Expr) := do
  let some acc := acc? | return (leaf, ← instantiateMVars (← inferType leaf))
  let W := (← instantiateMVars (← acc.getType)).getArg! 0
  let V := (← instantiateMVars (← inferType leaf)).getArg! 0
  let pf ← if isFalseFn W then mkAppM ``SymFrame.trans_false_left #[mkFVar acc, leaf]
    else if isFalseFn V then mkAppM ``SymFrame.trans_false_right #[mkFVar acc, leaf]
    else mkAppM ``SymFrame.trans #[mkFVar acc, leaf]
  return (pf, ← Core.betaReduce (← instantiateMVars (← inferType pf)))

private def foldStack (acc? : Option FVarId) (leaf : Expr) : MetaM (Expr × Expr) := do
  let some acc := acc? | return (leaf, ← instantiateMVars (← inferType leaf))
  let pf ← mkAppM ``MathSpecs.StackStep.trans #[mkFVar acc, leaf]
  return (pf, ← instantiateMVars (← inferType pf))

private def findByName? (n : Name) : MetaM (Option FVarId) := do
  return (← getLCtx).findFromUserName? n |>.map (·.fvarId)

private def remap (st : St) (subst : FVarSubst) : St :=
  let f (x : FVarId) : FVarId := match subst.get x with | .fvar y => y | _ => x
  { st with h := f st.h, frame? := st.frame?.map f, stack? := st.stack?.map f,
            states := st.states.map f }

/-- Normalise guard facts (`decide`, `beq`, `!`) and literal arithmetic, keeping `2 ^ 64`.
    Returns `none` when a fact is contradictory. -/
private def normFacts (g : MVarId) (fvs : Array FVarId) : MetaM (Option MVarId) := do
  if fvs.isEmpty then return some g
  let sctx ← mkCtx guardLemmas #[]
  let procs := (← Simp.getSimprocs).erase ``Nat.reducePow
  let names ← g.withContext do fvs.mapM (·.getUserName)
  let (res, _) ← simpGoal g sctx #[procs] (simplifyTarget := false) (fvarIdsToSimp := fvs)
  let some (_, g) := res | return none
  g.withContext do
    let mut trues := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || !names.contains d.userName then continue
      if (← instantiateMVars d.type).consumeMData.isConstOf ``True then
        trues := trues.push d.fvarId
    return some (← g.tryClearMany trues)

/-- Classify leaves, assert them, update the continuation and the accumulators. Returns `none`
    when a fact closes the goal. -/
private def commit (ctx : Ctx) (g : MVarId) (st : St) (rhs : Expr) (factBase : Name)
    (d : Dec) : MetaM (Option (MVarId × St)) := g.withContext do
  let mut hyps : Array Hypothesis := #[]
  let mut facts : Array Nat := #[]
  let mut cont? : Option (Expr × Expr) := none
  let mut frame? : Option Expr := none
  let mut stack? : Option Expr := none
  let varIds := d.vars.map (·.1)
  let mut used : Array Name := #[]
  let fresh (base : Name) (used : Array Name) : MetaM Name := do
    let lctx ← getLCtx
    let mut n := lctx.getUnusedName base
    let mut i := 1
    while used.contains n do
      n := lctx.getUnusedName (base.appendIndexAfter i)
      i := i + 1
    return n
  for (pf, ty) in d.leaves do
    let ty ← Core.betaReduce (← instantiateMVars ty)
    if ty.isAppOfArity ``SymFrame 3 then frame? := some pf
    else if ty.isAppOfArity ``MathSpecs.StackStep 3 then stack? := some pf
    else if cont?.isNone && ty.isAppOfArity ``Eq 3 && ty.appArg! == rhs &&
        (runParts? ty).isSome then
      cont? := some (pf, ty)
    else
      let lhsVar? := match ty.eq? with
        | some (_, .fvar x, _) => if varIds.contains x then some x else none
        | _ => none
      if let some x := lhsVar? then
        let n ← fresh (Name.mkSimple ("h" ++ (← x.getUserName).toString)) used
        used := used.push n
        unless d.vars.any (fun v => v.1 == x && v.2) do facts := facts.push hyps.size
        hyps := hyps.push { userName := n, type := ty, value := pf }
      else
        let n ← fresh factBase used
        used := used.push n
        facts := facts.push hyps.size
        hyps := hyps.push { userName := n, type := ty, value := pf }
  let stateChanged := d.vars.any (·.2)
  -- A step without an exact state equation keeps its own frame for chaining.
  let exactEq := hyps.any fun hy => match hy.type.eq? with
    | some (_, .fvar x, _) => d.vars.any fun v => v.1 == x && v.2
    | _ => false
  if let some leaf := frame? then
    if stateChanged && !exactEq then
      let some (sx, _) := d.vars.reverse.find? (·.2) | unreachable!
      let n ← fresh (Name.mkSimple ("hF" ++ ((← sx.getUserName).toString.drop st.base.length)))
        used
      hyps := hyps.push { userName := n, type := ← instantiateMVars (← inferType leaf),
                          value := leaf }
  let mut frameIdx? : Option Nat := none
  let mut stackIdx? : Option Nat := none
  let mut clearOld : Array FVarId := #[]
  if let some leaf := frame? then
    let (pf, ty) ← foldFrame st.frame? leaf
    frameIdx? := some hyps.size
    hyps := hyps.push { userName := ctx.frameName, type := ty, value := pf }
    if let some f := st.frame? then clearOld := clearOld.push f
  if let some leaf := stack? then
    let (pf, ty) ← foldStack st.stack? leaf
    stackIdx? := some hyps.size
    facts := facts.push hyps.size
    hyps := hyps.push { userName := ctx.stackName, type := ty, value := pf }
    if let some f := st.stack? then clearOld := clearOld.push f
  let mut hIdx? : Option Nat := none
  if let some (pf, ty) := cont? then
    let some (eqC, T, fn, s, rhs') := runParts? ty | unreachable!
    let fn ← normHead 64 fn
    hIdx? := some hyps.size
    hyps := hyps.push { userName := ← st.h.getUserName, type := mkApp3 eqC T (mkApp fn s) rhs',
                        value := pf }
    clearOld := clearOld.push st.h
  let (fvs, g) ← g.assertHypotheses hyps
  let mut g ← g.tryClearMany (clearOld ++ d.temps.reverse)
  let mut st := { st with steps := st.steps + 1 }
  if let some i := hIdx? then st := { st with h := fvs[i]! }
  else st := { st with stopped := true }
  if let some i := frameIdx? then st := { st with frame? := some fvs[i]! }
  else if stateChanged then st := { st with frame? := none }
  if let some i := stackIdx? then st := { st with stack? := some fvs[i]! }
  else if stateChanged then st := { st with stack? := none }
  let mut factIds := facts.map (fvs[·]!)
  -- `Unit` results carry no information: replace them by `()`.
  for (x, isState) in d.vars do
    if isState then continue
    let isUnit ← g.withContext do return (← whnfR (← x.getType)).getAppFn.isConstOf ``PUnit
    unless isUnit do continue
    let subs ← g.cases x
    let some sg := subs[0]? | continue
    g := sg.mvarId
    st := remap st sg.subst
    factIds := factIds.filterMap fun f => match sg.subst.get f with
      | .fvar y => some y
      | _ => none
  -- Normalise guards (`decide`, `beq`, `!`) and literal arithmetic.
  let toSimp := factIds
  -- literal widths such as `UInt64.toNat 3 * 8` in the accumulated footprint
  if let some f := st.frame? then
    let sctx ← mkCtx #[] #[]
    let procs := (← Simp.getSimprocs).erase ``Nat.reducePow
    let (res, _) ← simpGoal g sctx #[procs] (simplifyTarget := false) (fvarIdsToSimp := #[f])
    if let some (_, g') := res then
      g := g'
      st := { st with frame? := ← g'.withContext (findByName? ctx.frameName) }
  if toSimp.isEmpty then return some (g, st)
  let some g' ← normFacts g toSimp | return none
  let st' ← g'.withContext do
    match st.stack? with
    | some _ => pure { st with stack? := ← findByName? ctx.stackName }
    | none => pure st
  return some (g', st')

/-- Evaluate literal arithmetic in an open side goal (e.g. `(24 + 7 &&& …).toNat`). -/
private def normSide (m : MVarId) : MetaM (List MVarId) := do
  let procs := (← Simp.getSimprocs).erase ``Nat.reducePow
  let (res, _) ← simpGoal m (← mkCtx #[] #[]) #[procs]
  return (res.map (·.2)).toList

/-- Apply `thm` to `provided`, destructure and commit. `extra?` chains a user rule on the raw fact. -/
private def stepWith (ctx : Ctx) (g : MVarId) (st : St) (thm : Name) (provided : Array Expr)
    (factBase valName : Name) (extra? : Option Name := none) :
    TacticM (Option (MVarId × St) × List MVarId) := g.withContext do
  let some (_, _, _, _, rhs) := runParts? (← instantiateMVars (← st.h.getType))
    | return (some (g, st), [])
  let (pf, ty, side) ← instRule thm provided
  let mut left : List MVarId := []
  for m in side do
    unless ← closeSide m do left := left ++ (← normSide m)
  let (g, st, d) ← decompose 64 g pf ty st valName {}
  let some rule := extra? | return (← commit ctx g st rhs factBase d, left)
  let (g, st, d, side2) ← g.withContext do
    let raw := d.leaves.find? fun (_, t) => !(t.consumeMData.isAppOfArity ``Eq 3 &&
      t.consumeMData.appArg! == rhs)
    let some (rawPf, _) := raw | throwError "svm_symexec: no raw fact for `{rule}`"
    let (pf2, ty2, side2) ← instRule rule #[rawPf]
    let (g, st, d) ← decompose 64 g pf2 ty2 st .anonymous d
    return (g, st, d, side2)
  for m in side2 do
    unless ← closeSide m do left := left ++ (← normSide m)
  return (← commit ctx g st rhs factBase d, left)

/-! #### Branches -/

/-- Decide `c` from a hypothesis, or by simplification with the local facts. -/
private def decideCond (g : MVarId) (c : Expr) : MetaM (Option (Bool × Expr)) := g.withContext do
  let mut facts : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    if ← withReducible (isDefEq t c) then return some (true, d.toExpr)
    if t.isAppOfArity ``Not 1 then
      if ← withReducible (isDefEq t.appArg! c) then return some (false, d.toExpr)
    if let some (ty, lhs, _) := t.eq? then
      if (← whnfR ty).isAppOf ``SvmStep then continue
      if ty.isConstOf ``SvmState then continue
      if lhs.isFVar && (← whnfR ty).isConstOf ``SvmState then continue
    if t.isAppOf ``SymFrame || t.isAppOf ``MathSpecs.StackStep then continue
    facts := facts.push d.fvarId
  try
    let ctx ← mkCtx (guardLemmas ++ logicLemmas) #[] facts
    let (r, _) ← simp c ctx #[← Simp.getSimprocs]
    if r.expr.consumeMData.isConstOf ``True then
      return some (true, ← mkOfEqTrue (← r.getProof))
    if r.expr.consumeMData.isConstOf ``False then
      return some (false, ← mkAppM ``of_eq_false #[← r.getProof])
  catch _ => pure ()
  return none

/-! #### Pattern matches on tuples -/

private def altNames (alt : Expr) (k : Nat) : Array Name := Id.run do
  let mut out := #[]
  let mut e := alt
  for _ in [:k] do
    match e with
    | .lam n _ b _ => out := out.push n; e := b
    | _ => out := out.push `v
  return out

/-- Destructure a product-typed discriminant into the names of the match alternative. -/
private def destruct : Nat → MVarId → FVarId → List Name → St → MetaM (MVarId × St)
  | 0, g, _, _, st => return (g, st)
  | fuel + 1, g, x, names, st => g.withContext do
    match names with
    | [] => return (g, st)
    | [n] => return (← g.rename x n, st)
    | n :: rest =>
      let ty ← whnfD (← x.getType)
      unless ty.isAppOfArity ``Prod 2 do return (← g.rename x n, st)
      let subs ← g.cases x #[{ varNames := [n, `rest] }]
      let some sg := subs[0]? | throwError "svm_symexec: unexpected cases"
      let st := remap st sg.subst
      let some (Expr.fvar y) := sg.fields[1]? | return (sg.mvarId, st)
      destruct fuel sg.mvarId y rest st

/-! #### Main loop -/

private def Ctx.hasRule (ctx : Ctx) (head : Name) : Bool :=
  ctx.rules.contains head || builtinRules.contains head

/-- Unfold a thin alias (or a `using` definition) of a recognised action. -/
private def unfoldAction? (ctx : Ctx) (act : Expr) : MetaM (Option Expr) := do
  let some c := act.getAppFn.constName? | return none
  let some act' ← unfoldDefinition? act | return none
  let act' ← normHead 16 act'
  if ctx.inline.contains c then return some act'
  let some c' := act'.getAppFn.constName? | return none
  if ctx.hasRule c' then return some act'
  -- two-level aliases (e.g. `svm_struct` setters over `storeU64`)
  if let some act'' ← unfoldDefinition? act' then
    let act'' ← normHead 16 act''
    if let some c'' := act''.getAppFn.constName? then
      if ctx.hasRule c'' then return some act''
  return none

private def recognised (ctx : Ctx) (act : Expr) : MetaM Bool := do
  let some c := act.getAppFn.constName? | return false
  if ctx.hasRule c then return true
  return (← unfoldAction? ctx act).isSome

private def loop (ctx : Ctx) : Nat → MVarId → St → TacticM (List MVarId)
  | 0, g, _ => return [g]
  | fuel + 1, g, st => g.withContext do
    if st.steps ≥ ctx.cfg.maxSteps || st.stopped then return [g]
    let hTy ← instantiateMVars (← st.h.getType)
    let some (eqC, T, fn, s, rhs) := runParts? hTy | return [g]
    let fn' ← normHead 64 fn
    if fn' != fn then
      let g ← g.replaceLocalDeclDefEq st.h (mkApp3 eqC T (mkApp fn' s) rhs)
      return ← loop ctx fuel g st
    let h := mkFVar st.h
    let next (r : Option (MVarId × St) × List MVarId) : TacticM (List MVarId) := do
      match r.1 with
      | none => return r.2
      | some (g, st) => return (← loop ctx fuel g st) ++ r.2
    -- Branch on `c` (proof-producing lemmas `pos`/`neg`).
    let branch (c : Expr) (pos neg : Name) : TacticM (List MVarId) := do
      match ← decideCond g c with
      | some (true, pc) => next (← stepWith ctx g st pos #[pc, h] `hc .anonymous)
      | some (false, pc) => next (← stepWith ctx g st neg #[pc, h] `hc .anonymous)
      | none =>
        unless ctx.cfg.split do return [g]
        let hcName ← freshName `hc
        let (gp, gn) ← g.byCases c hcName
        let rp ← gp.mvarId.withContext do
          stepWith ctx gp.mvarId st pos #[mkFVar gp.fvarId, h] `hc .anonymous
        let rn ← gn.mvarId.withContext do
          stepWith ctx gn.mvarId st neg #[mkFVar gn.fvarId, h] `hc .anonymous
        let normHc (r : Option (MVarId × St) × List MVarId) := do
          let some (g, st) := r.1 | return r
          let some hc ← g.withContext (findByName? hcName) | return r
          match ← normFacts g #[hc] with
          | some g => return (some (g, st), r.2)
          | none => return (none, r.2)
        return (← next (← normHc rp)) ++ (← next (← normHc rn))
    let hd := fn'.getAppFn
    if hd.isConstOf ``Bind.bind && fn'.getAppNumArgs == 6 then
      let act := fn'.getArg! 4
      let cont := fn'.getArg! 5
      let act' ← normHead 64 act
      if act' != act then
        let fn'' := mkAppN hd (fn'.getAppArgs.set! 4 act')
        let g ← g.replaceLocalDeclDefEq st.h (mkApp3 eqC T (mkApp fn'' s) rhs)
        return ← loop ctx fuel g st
      let valName := (goodBinder? cont).getD .anonymous
      let some c := act.getAppFn.constName? | return [g]
      if c == ``Bind.bind then
        return ← next (← stepWith ctx g st ``step_bind_assoc #[h] `hreq .anonymous)
      if c == ``ite && act.getAppNumArgs == 5 then
        return ← branch (act.getArg! 1) ``bind_ite_pos ``bind_ite_neg
      if let some rule := ctx.rules[c]? then
        let fact := match builtinRules[c]? with
          | some builtin => if builtin.thm == rule.thm then builtin.fact else shortName c
          | none => shortName c
        if rule.bindForm then
          return ← next (← stepWith ctx g st rule.thm #[h] fact valName)
        return ← next (← stepWith ctx g st ``step_bind #[h] fact valName (some rule.thm))
      if let some rule := builtinRules[c]? then
        return ← next (← stepWith ctx g st rule.thm #[h] rule.fact valName)
      if let some act' ← unfoldAction? ctx act then
        let fn'' := mkAppN hd (fn'.getAppArgs.set! 4 act')
        let g ← g.replaceLocalDeclDefEq st.h (mkApp3 eqC T (mkApp fn'' s) rhs)
        return ← loop ctx fuel g st
      -- Any other read-only action: keep its exact result.
      let pureOp ← try
          pure (← synthInstance? (← mkAppM ``SvmPeel.PureOp #[act])).isSome
        catch _ => pure false
      if pureOp then
        return ← next (← stepWith ctx g st ``SvmPeel.bind_pureM_ok #[h] (shortName c) valName)
      return [g]
    if hd.isConstOf ``ite && fn'.getAppNumArgs == 5 then
      return ← branch (fn'.getArg! 1) ``run_ite_pos ``run_ite_neg
    if hd.isConstOf ``dite && fn'.getAppNumArgs == 5 then
      return ← branch (fn'.getArg! 1) ``run_dite_pos ``run_dite_neg
    if (hd.isConstOf ``Pure.pure && fn'.getAppNumArgs == 4) ||
        (hd.isConstOf ``SolanaM.pure && fn'.getAppNumArgs == 2) then
      return ← finish g st
    if let some app ← matchMatcherApp? fn' then
      let mut g := g
      let mut st := st
      let mut progress := false
      for i in [:app.discrs.size] do
        let dsc := app.discrs[i]!
        if !dsc.isFVar then continue
        let k := app.altNumParams[0]?.getD 0
        let alt := app.alts[0]?.getD dsc
        let (g', st') ← destruct 16 g dsc.fvarId! (altNames alt k).toList st
        g := g'; st := st'; progress := true
      if progress then return ← loop ctx fuel g st
      return [g]
    -- A terminal action: run it as `m >>= pure`.
    if ← recognised ctx fn' then
      let pf ← mkAppM ``step_terminal #[h]
      let (h', g) ← replaceH g st.h (← instantiateMVars (← inferType pf)) pf
      return ← loop ctx fuel g { st with h := h' }
    return [g]
where
  /-- `pure a s = .ok r s'`: record `r = a` and identify the final state with `s'`. -/
  finish (g : MVarId) (st : St) : TacticM (List MVarId) := g.withContext do
    let pf ← mkAppM ``step_final #[mkFVar st.h]
    let ty ← instantiateMVars (← inferType pf)
    let rEq := ty.getArg! 0
    let sEq := ty.getArg! 1
    let mut hyps : Array Hypothesis := #[]
    if let some (_, l, r) := rEq.eq? then
      unless ← isDefEq l r do
        hyps := hyps.push { userName := ← freshName `hret,
                            type := rEq, value := mkApp3 (mkConst ``And.left) rEq sEq pf }
    hyps := hyps.push { userName := ← freshName `hpost,
                        type := sEq, value := mkApp3 (mkConst ``And.right) rEq sEq pf }
    let (fvs, g) ← g.assertHypotheses hyps
    let g ← g.tryClear st.h
    let hpost := fvs.back!
    let some (_, _, sk) := sEq.eq? | return [g]
    if sk.isFVar && st.states.contains sk.fvarId! then
      return [← subst g hpost]
    return [g]

/-! #### Front end -/

private def elabUsing (ts : Array Term) : TacticM (RuleMap × Std.HashSet Name) := do
  let mut overrides : RuleMap := {}
  let mut inline : Std.HashSet Name := {}
  for t in ts do
    let some c := (← Term.elabTerm t none).getAppFn.constName?
      | throwError "svm_symexec: `using` expects constants, got {t}"
    match ← getConstInfo c with
    | .thmInfo _ =>
      let (head, rule) ← RuleRegistry.ofTheorem c
      -- Preserve the first explicitly supplied theorem for a head.
      overrides := overrides.insertIfNew head rule
    | _ => inline := inline.insert c
  let registered := inline.fold (fun rules head => rules.erase head) (RuleRegistry.getRules (← getEnv))
  let rules := overrides.fold (fun rules head rule => rules.insert head rule) registered
  return (rules, inline)

/-- Symbolically execute `h : prog s = .ok r s'`. Every guard is kept, mutating steps name the
    intermediate states (`s₁`, `s₂`, …) with their exact descriptions, and the frame
    `hframe : SymFrame W s sₖ` and stack ledger `hstack : StackStep s sₖ k` are accumulated.
    Stops at an unresolved branch (unless `+split`) or an unrecognised action.
    Theorems tagged `@[svm_symexec_rule]` are available automatically.

    * `svm_symexec h 5` — at most 5 steps;
    * `svm_symexec h using [rule, helperDef]` — a theorem overrides the rule for its action head.
      A downstream helper definition requests inlining instead of using its registered rule;
    * `svm_symexec h with hF hS` — names of the accumulators;
    * `svm_symexec +split h` — case-split branches the context does not decide. -/
syntax (name := svmSymexec) "svm_symexec" optConfig ident (ppSpace num)?
  (" using " "[" term,* "]")? (" with " ident (ppSpace ident)?)? : tactic

/-- One step of `svm_symexec`. -/
syntax (name := svmSymexecStep) "svm_symexec_step" ident (" using " "[" term,* "]")? : tactic

/-- Split a trailing subscript: `s₁₂ ↦ ("s", 12)`. -/
private def splitSubscript (n : String) : String × Nat :=
  let digits := n.toList.reverse.takeWhile fun c => '₀' ≤ c && c ≤ '₉'
  let k := digits.reverse.foldl (fun acc c => 10 * acc + (c.toNat - '₀'.toNat)) 0
  (String.ofList (n.toList.take (n.length - digits.length)), k)

/-- Start (or resume) a run: pick up the accumulators of a previous run on the same state. -/
private def initState (ctx : Ctx) (hv : FVarId) : MetaM St := do
  let mut st : St := { h := hv }
  let some (_, _, _, s, _) := runParts? (← instantiateMVars (← hv.getType)) | return st
  if let .fvar x := s then
    st := { st with base := (← x.getUserName).eraseMacroScopes.toString }
  let mut resumed := false
  if let some f ← findByName? ctx.frameName then
    let t ← instantiateMVars (← f.getType)
    if t.isAppOfArity ``SymFrame 3 && t.getArg! 2 == s then
      st := { st with frame? := some f }
      resumed := resumed || t.getArg! 1 != s
  if let some f ← findByName? ctx.stackName then
    let t ← instantiateMVars (← f.getType)
    if t.isAppOfArity ``MathSpecs.StackStep 3 && t.getArg! 1 == s then
      st := { st with stack? := some f }
      resumed := resumed || t.getArg! 0 != s
  -- the current state was introduced by an earlier run: continue its numbering
  if resumed then
    if let .fvar x := s then
      let (base, k) := splitSubscript (← x.getUserName).eraseMacroScopes.toString
      if k > 0 then st := { st with base, idx := k, states := #[x] }
  return st

def runSymexec (cfg : Config) (h : Ident) (ts : Array Term) (fr sk : Option Ident) :
    TacticM Unit := withMainContext do
  let (rules, inline) ← elabUsing ts
  let ctx : Ctx := { cfg, rules, inline,
                     frameName := (fr.map (·.getId)).getD `hframe,
                     stackName := (sk.map (·.getId)).getD `hstack }
  let st ← initState ctx (← getFVarId h)
  let gs ← loop ctx (8 * cfg.maxSteps + 64) (← getMainGoal) st
  replaceMainGoal gs

elab_rules : tactic
  | `(tactic| svm_symexec $cfg:optConfig $h:ident $[$n:num]? $[using [$ts,*]]?
      $[with $fr:ident $[$sk:ident]?]?) => do
    let mut c ← elabConfig cfg
    if let some n := n then c := { c with maxSteps := n.getNat }
    runSymexec c h ((ts.map (·.getElems)).getD #[]) fr (sk.join)
  | `(tactic| svm_symexec_step $h:ident $[using [$ts,*]]?) =>
    runSymexec { maxSteps := 1 } h ((ts.map (·.getElems)).getD #[]) none none

end Engine

/-! ### 7. Frame-closing lemmas -/

section FrameLemmas

variable {a b c s s' : SvmState} {R Q T : Ptr → Prop} {p n q : UInt64}

theorem unch_fwd (h : memEqOutside b.mem a.mem R) (hA : WireAuto.CpiBufAuto.Avoids p n R) :
    AccMemUnchanged a b p n := fun x hx => (h x (hA x hx)).symm

theorem unch_bwd (h : memEqOutside b.mem a.mem R) (hA : WireAuto.CpiBufAuto.Avoids p n R) :
    AccMemUnchanged b a p n := fun x hx => h x (hA x hx)

theorem memEq_trans (h₁ : memEqOutside b.mem a.mem R) (h₂ : memEqOutside c.mem b.mem Q) :
    memEqOutside c.mem a.mem (fun x => R x ∨ Q x) := fun x hx =>
  (h₂ x fun hq => hx (Or.inr hq)).trans (h₁ x fun hr => hx (Or.inl hr))

theorem memEq_symm (h : memEqOutside b.mem a.mem R) : memEqOutside a.mem b.mem R :=
  memEqOutside_symm h

theorem memEq_weaken (h : memEqOutside b.mem a.mem R) (hSub : ∀ x, R x → T x) :
    memEqOutside b.mem a.mem T :=
  memEqOutside_weaken h hSub

theorem memEq_of_frame {W : Ptr → Prop} (h : SymFrame W a b) :
    memEqOutside b.mem a.mem (fun x => x.toNat < a.stackSp.toNat ∨ W x) :=
  h.mem

theorem memEq_of_memBelowSpOr {W : Ptr → Prop} (h : MemBelowSpOr a b W) :
    memEqOutside b.mem a.mem (fun x => x.toNat < a.stackSp.toNat ∨ W x) :=
  h

theorem memEq_of_memBelowBoundOr {k : Nat} {W : Ptr → Prop} (h : MemBelowBoundOr k a b W) :
    memEqOutside b.mem a.mem (fun x => x.toNat < k ∨ W x) :=
  h

theorem memEq_of_memStackOr {W : Ptr → Prop} (h : MemStackOr a b W) :
    memEqOutside b.mem a.mem (fun x => x.toNat < STACK_MEM_HI.toNat ∨ W x) :=
  h

theorem memEq_of_mem_eq (h : b.mem = a.mem) : memEqOutside b.mem a.mem (fun _ => False) :=
  fun _ _ => by rw [h]

theorem memEq_of_eq_writeU8 {v : UInt8} (h : b = a.writeU8 q v) :
    memEqOutside b.mem a.mem (WSpan q 1) :=
  h ▸ fun _ hx => mem_writeU8_of_not_wspan a v hx

theorem memEq_of_eq_writeU16 {v : UInt16} (h : b = a.writeU16 q v) :
    memEqOutside b.mem a.mem (WSpan q 2) :=
  h ▸ fun _ hx => mem_writeU16_of_not_wspan a v hx

theorem memEq_of_eq_writeU32 {v : UInt32} (h : b = a.writeU32 q v) :
    memEqOutside b.mem a.mem (WSpan q 4) :=
  h ▸ fun _ hx => mem_writeU32_of_not_wspan a v hx

theorem memEq_of_eq_writeU64 {v : UInt64} (h : b = a.writeU64 q v) :
    memEqOutside b.mem a.mem (WSpan q 8) :=
  h ▸ fun _ hx => mem_writeU64_of_not_wspan a v hx

theorem memEq_of_eq_writePubkey {k : Pubkey} (h : b = writePubkey a q k) :
    memEqOutside b.mem a.mem (WSpan q 32) :=
  h ▸ fun _ hx => mem_writePubkey_of_not_wspan a k hx

theorem SymFrame.of_eq_writeU8 {v : UInt8} (h : b = a.writeU8 q v) : SymFrame (WSpan q 1) a b :=
  h ▸ SymFrame.of_writeU8 a q v

theorem SymFrame.of_eq_writeU16 {v : UInt16} (h : b = a.writeU16 q v) :
    SymFrame (WSpan q 2) a b :=
  h ▸ SymFrame.of_writeU16 a q v

theorem SymFrame.of_eq_writeU32 {v : UInt32} (h : b = a.writeU32 q v) :
    SymFrame (WSpan q 4) a b :=
  h ▸ SymFrame.of_writeU32 a q v

theorem SymFrame.of_eq_writeU64 {v : UInt64} (h : b = a.writeU64 q v) :
    SymFrame (WSpan q 8) a b :=
  h ▸ SymFrame.of_writeU64 a q v

theorem SymFrame.of_eq_writePubkey {k : Pubkey} (h : b = writePubkey a q k) :
    SymFrame (WSpan q 32) a b :=
  h ▸ SymFrame.of_writePubkey a q k

theorem readU8_of_unch (h : AccMemUnchanged s s' p 1) : s'.readU8 p = s.readU8 p :=
  (readU8_eq_of_memEqRange h).symm

theorem readU16_of_unch (hNW : p.toNat + 2 ≤ 2 ^ 64) (h : AccMemUnchanged s s' p 2) :
    s'.readU16 p = s.readU16 p :=
  (readU16_eq_of_memEqRange hNW h).symm

theorem readU32_of_unch (hNW : p.toNat + 4 ≤ 2 ^ 64) (h : AccMemUnchanged s s' p 4) :
    s'.readU32 p = s.readU32 p :=
  (readU32_eq_of_memEqRange hNW h).symm

theorem readU64_of_unch (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : AccMemUnchanged s s' p 8) :
    s'.readU64 p = s.readU64 p :=
  (readU64_eq_of_memEqRange hNW h).symm

theorem readPubkey_of_unch (hNW : p.toNat + 32 ≤ 2 ^ 64) (h : AccMemUnchanged s s' p 32) :
    readPubkey s' p = readPubkey s p :=
  (readPubkey_eq_of_memEqRange hNW h).symm

theorem accKey_of_unch {acc : AccountView} (hNW : (AccountView.keyPtr acc).toNat + 32 ≤ 2 ^ 64)
    (h : AccMemUnchanged s s' (AccountView.keyPtr acc) 32) : accKey s' acc = accKey s acc :=
  readPubkey_of_unch hNW h

theorem accOwner_of_unch {acc : AccountView}
    (hNW : (AccountView.ownerPtr acc).toNat + 32 ≤ 2 ^ 64)
    (h : AccMemUnchanged s s' (AccountView.ownerPtr acc) 32) : accOwner s' acc = accOwner s acc :=
  readPubkey_of_unch hNW h

theorem codecRead_of_unch {α : Type} (codec : TypedStructCodec α) (hv : SpanValid p codec.size)
    (h : AccMemUnchanged s s' p codec.size) : codec.read s' p = codec.read s p :=
  codec.read_local hv h

theorem readU8_of_written {b : SvmState} {v : UInt8} (hb : b = a.writeU8 p v)
    (h : AccMemUnchanged b s' p 1) : s'.readU8 p = v := by
  rw [readU8_of_unch h, hb, readU8_writeU8_same]

theorem readU16_of_written {b : SvmState} {v : UInt16} (hb : b = a.writeU16 p v)
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (h : AccMemUnchanged b s' p 2) : s'.readU16 p = v := by
  rw [readU16_of_unch hNW h, hb, readU16_writeU16_same]

theorem readU32_of_written {b : SvmState} {v : UInt32} (hb : b = a.writeU32 p v)
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (h : AccMemUnchanged b s' p 4) : s'.readU32 p = v := by
  rw [readU32_of_unch hNW h, hb, readU32_writeU32_same]

theorem readU64_of_written {b : SvmState} {v : UInt64} (hb : b = a.writeU64 p v)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : AccMemUnchanged b s' p 8) : s'.readU64 p = v := by
  rw [readU64_of_unch hNW h, hb, SvmState.readU64_writeU64_same]

theorem readPubkey_of_written {b : SvmState} {k : Pubkey} (hb : b = writePubkey a p k)
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (h : AccMemUnchanged b s' p 32) : readPubkey s' p = k := by
  rw [readPubkey_of_unch hNW h, hb, readPubkey_writePubkey_same a p k hNW]

theorem readI64_of_unch (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : AccMemUnchanged s s' p 8) :
    s'.readI64 p = s.readI64 p := by
  unfold SvmState.readI64; rw [readU64_of_unch hNW h]

theorem readI64_of_written {b : SvmState} {v : UInt64} (hb : b = a.writeU64 p v)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : AccMemUnchanged b s' p 8) : s'.readI64 p = v.toInt64 := by
  unfold SvmState.readI64; rw [readU64_of_written hb hNW h]

theorem readI64_of_written_i64 {b : SvmState} {v : Int64} (hb : b = a.writeU64 p v.toUInt64)
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (h : AccMemUnchanged b s' p 8) : s'.readI64 p = v := by
  rw [readI64_of_written hb hNW h, Int64.toInt64_toUInt64]

/-- A `pubkeyCopy` from a disjoint source reads the source back at the destination. -/
theorem readPubkey_of_pubkeyCopy {dst src : Ptr} {t b : SvmState} (hD : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64)
    (hc : pubkeyCopy dst src t = .ok () b) (h : AccMemUnchanged b s' dst 32) :
    readPubkey s' dst = readPubkey t src :=
  readPubkey_of_written ((pubkeyCopy_ok_iff dst src t b hD hd hs).mp hc) hd h

end FrameLemmas

/-! ### 8. `svm_frame_close` -/

namespace FrameClose

open Lean Meta Elab Tactic Engine

/-- A local frame: `memEqOutside dst.mem src.mem region`, optionally a `SymFrame`. -/
structure Edge where
  src : Expr
  dst : Expr
  region : Expr
  mem : Expr
  frame? : Option Expr := none
  reverseFrame? : Option Expr := none
  writeEq? : Option Expr := none

private def lamRegion (bound W : Expr) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``UInt64) fun x => do
    mkLambdaFVars #[x] (mkOr (← mkAppM ``LT.lt #[← mkAppM ``UInt64.toNat #[x], bound])
      (W.beta #[x]).headBeta)

private def stateOfMem? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``SvmState.mem 1 then some e.appArg! else none

private def frameEdge (h W a b : Expr) : MetaM Edge := do
  let sp ← mkAppM ``UInt64.toNat #[← mkAppM ``SvmState.stackSp #[a]]
  return {
    src := a, dst := b, region := ← lamRegion sp W
    mem := ← mkAppM ``memEq_of_frame #[h], frame? := some h }

/-- Recognize a memory transition from a local proof and its type. -/
def edgeOf? (h t : Expr) : MetaM (Option Edge) := do
  let mk (thm : Name) := mkAppM thm #[h]
  if t.isAppOfArity ``SymFrame 3 then
    return some (← frameEdge h (t.getArg! 0) (t.getArg! 1) (t.getArg! 2))
  if t.isAppOfArity ``MemBelowSpOr 3 then
    let (a, b, W) := (t.getArg! 0, t.getArg! 1, t.getArg! 2)
    let sp ← mkAppM ``UInt64.toNat #[← mkAppM ``SvmState.stackSp #[a]]
    return some { src := a, dst := b, region := ← lamRegion sp W,
                  mem := ← mk ``memEq_of_memBelowSpOr }
  if t.isAppOfArity ``MemBelowBoundOr 4 then
    let (k, a, b, W) := (t.getArg! 0, t.getArg! 1, t.getArg! 2, t.getArg! 3)
    return some { src := a, dst := b, region := ← lamRegion k W,
                  mem := ← mk ``memEq_of_memBelowBoundOr }
  if t.isAppOfArity ``MemStackOr 3 then
    let (a, b, W) := (t.getArg! 0, t.getArg! 1, t.getArg! 2)
    let hi ← mkAppM ``UInt64.toNat #[mkConst ``STACK_MEM_HI]
    return some { src := a, dst := b, region := ← lamRegion hi W,
                  mem := ← mk ``memEq_of_memStackOr }
  if t.isAppOfArity ``memEqOutside 3 then
    let some b := stateOfMem? (t.getArg! 0) | return none
    let some a := stateOfMem? (t.getArg! 1) | return none
    return some { src := a, dst := b, region := t.getArg! 2, mem := h }
  if let some (_, _, fn, s, ok) := runParts? t then
    if fn.isAppOfArity ``CPI.zeroWords 3 && ok.isAppOfArity ``SvmStep.ok 3 then
      let mem ← mkAppM ``And.left #[← mk ``SymFrame.memEq_of_zeroWords]
      let some (_, _, region) := (← inferType mem).app3? ``memEqOutside | return none
      return some { src := s, dst := ok.getArg! 2, region, mem }
    if fn.isAppOfArity ``pubkeyCopy 2 && ok.isAppOfArity ``SvmStep.ok 3 then
      let effects ← mk ``SymFrame.pubkeyCopy_effects
      return some {
        src := s, dst := ok.getArg! 2, region := ← mkAppM ``WSpan #[fn.getArg! 0, mkNatLit 32]
        mem := ← mkAppM ``And.left #[effects], frame? := some (← mk ``SymFrame.pubkeyCopy_frame) }
  let (h, t) ← match runParts? t with
    | some (_, _, fn, s, ok) =>
      let fn ← if fn.getAppFn.constName?.any (fun
        | .str _ n => n.startsWith "set_"
        | _ => false) then
        pure ((← unfoldDefinition? fn).getD fn)
        else pure fn
      if let some pf ← writeEqOfRun? h fn s ok then pure (pf, ← instantiateMVars (← inferType pf))
      else pure (h, t)
    | none => pure (h, t)
  let mk (thm : Name) := mkAppM thm #[h]
  let some (ty, lhs, rhs) := t.eq? | return none
  if let (some b, some a) := (stateOfMem? lhs, stateOfMem? rhs) then
    return some { src := a, dst := b, region := ← mkFalseFn, mem := ← mk ``memEq_of_mem_eq }
  unless ty.isConstOf ``SvmState do return none
  let rhs := rhs.consumeMData
  if lhs.isFVar && rhs.isFVar then
    let region ← mkFalseFn
    let hm ← mkAppM ``congrArg #[mkConst ``SvmState.mem, h]
    return some {
      src := rhs, dst := lhs, region, mem := ← mkAppM ``memEq_of_mem_eq #[hm]
      frame? := some (← mkAppM ``SymFrame.of_eq #[h, region])
      reverseFrame? := some (← mkAppM ``SymFrame.of_eq #[← mkEqSymm h, region]) }
  let writes : List (Name × Nat × Name × Name) :=
    [(``SvmState.writeU8, 1, ``memEq_of_eq_writeU8, ``SymFrame.of_eq_writeU8),
     (``SvmState.writeU16, 2, ``memEq_of_eq_writeU16, ``SymFrame.of_eq_writeU16),
     (``SvmState.writeU32, 4, ``memEq_of_eq_writeU32, ``SymFrame.of_eq_writeU32),
     (``SvmState.writeU64, 8, ``memEq_of_eq_writeU64, ``SymFrame.of_eq_writeU64),
     (``writePubkey, 32, ``memEq_of_eq_writePubkey, ``SymFrame.of_eq_writePubkey)]
  for (op, w, memThm, frThm) in writes do
    if rhs.isAppOfArity op 3 then
      let a := rhs.getArg! 0
      let q := rhs.getArg! 1
      return some { src := a, dst := lhs, region := ← mkAppM ``WSpan #[q, mkNatLit w],
                    mem := ← mk memThm, frame? := some (← mk frThm), writeEq? := some h }
  if rhs.isAppOfArity ``withStackSp 2 then
    let hm ← mkAppM ``congrArg #[mkConst ``SvmState.mem, h]
    return some { src := rhs.getArg! 0, dst := lhs, region := ← mkFalseFn,
                  mem := ← mkAppM ``memEq_of_mem_eq #[hm] }
  -- `{ a with stackSp := p }` and other record updates that keep `a.mem`
  if rhs.isAppOf ``SvmState.mk then
    if let some a := stateOfMem? (rhs.getArg! 0) then
      let hm ← mkAppM ``congrArg #[mkConst ``SvmState.mem, h]
      return some { src := a, dst := lhs, region := ← mkFalseFn,
                    mem := ← mkAppM ``memEq_of_mem_eq #[hm] }
  return none
where
  mkFalseFn : MetaM Expr :=
    withLocalDeclD `x (mkConst ``UInt64) fun x => mkLambdaFVars #[x] (mkConst ``False)

/-- Index the memory transitions visible in the local context. -/
def collectEdges : MetaM (Array Edge) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if let some e ← edgeOf? d.toExpr t then out := out.push e
  return out

/-- Simple paths from `src` to `dst`, shortest first. -/
def paths (edges : Array Edge) (src dst : Expr) (undirected : Bool)
    (needFrame : Bool := false) : Array (List (Edge × Bool)) := Id.run do
  let mut out : Array (List (Edge × Bool)) := #[]
  let mut queue : Array (Expr × List (Edge × Bool) × List Expr) := #[(src, [], [src])]
  let mut i := 0
  while i < queue.size && queue.size < 4096 && out.size < 16 do
    let (cur, path, seen) := queue[i]!
    i := i + 1
    if path.length ≥ 64 then continue
    for e in edges do
      if needFrame && e.frame?.isNone then continue
      for fwd in (if undirected || e.reverseFrame?.isSome then [true, false] else [true]) do
        let (u, v) := if fwd then (e.src, e.dst) else (e.dst, e.src)
        unless u == cur do continue
        if seen.contains v then continue
        let path' := path ++ [(e, fwd)]
        if v == dst then out := out.push path'
        else queue := queue.push (v, path', v :: seen)
  return out

/-! #### Disjointness and inclusion -/

private def betaHyp (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← h.getType)
  let t' ← Core.betaReduce t
  if t == t' then return g
  g.replaceLocalDeclDefEq h t'

private theorem inSpan_of_wspan_valid {p n x : Ptr} (hv : SpanValid p n) (hx : WSpan p n.toNat x) :
    inSpan p n x :=
  (WSpan.iff_inSpan (Nat.le_of_lt hv.2)).mp hx

private theorem wspan_layout_false {b sz o q z x : Ptr} {n : Nat} (hv : SpanValid b sz)
    (fit : o.toNat + n ≤ sz.toNat) (hd : spansDisjoint b sz q z) (hx : inSpan q z x)
    (hw : WSpan (b + o) n x) : False := by
  have hv2 := hv.2
  have hbo : (b + o).toNat = b.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  have hw' := (WSpan.iff_inSpanNat (by omega)).mp hw
  unfold inSpanNat at hw'
  unfold inSpan at hx
  unfold spansDisjoint at hd
  omega

private theorem wspan_layout_false₀ {b sz q z x : Ptr} {n : Nat} (hv : SpanValid b sz)
    (fit : n ≤ sz.toNat) (hd : spansDisjoint b sz q z) (hx : inSpan q z x) (hw : WSpan b n x) :
    False := by
  have hv2 := hv.2
  have hw' := (WSpan.iff_inSpanNat (by omega)).mp hw
  unfold inSpanNat at hw'
  unfold inSpan at hx
  unfold spansDisjoint at hd
  omega

private theorem inSpan_layout_false {b sz o q z x w : Ptr} (hv : SpanValid b sz)
    (fit : o.toNat + w.toNat ≤ sz.toNat) (hd : spansDisjoint b sz q z) (hx : inSpan q z x)
    (hw : inSpan (b + o) w x) : False :=
  not_inSpan_of_spansDisjoint hd hx (hv.inSpan_sub fit hw)

private theorem inSpan_layout_false₀ {b sz q z x w : Ptr} (_hv : SpanValid b sz)
    (fit : w.toNat ≤ sz.toNat) (hd : spansDisjoint b sz q z) (hx : inSpan q z x)
    (hw : inSpan b w x) : False :=
  not_inSpan_of_spansDisjoint hd hx ⟨hw.1, Nat.lt_of_lt_of_le hw.2 (Nat.add_le_add_left fit _)⟩

/-- `False` from `x` in the read span `inside` and in a write `h` that lies inside a `SpanValid`
    account disjoint from the read span: both spans are layout facts, so no arithmetic search. -/
private def layoutFalse (g : MVarId) (inside h : FVarId) : TacticM Bool := g.withContext do
  let ht := (← instantiateMVars (← inside.getType)).consumeMData
  let t := (← instantiateMVars (← h.getType)).consumeMData
  unless ht.isAppOfArity ``inSpan 3 do return false
  let (q, z, x) := (ht.getArg! 0, ht.getArg! 1, ht.getArg! 2)
  let wspan := t.isAppOfArity ``WSpan 3
  unless (wspan || t.isAppOfArity ``inSpan 3) && t.getArg! 2 == x do return false
  let (a, n) := (t.getArg! 0, t.getArg! 1)
  let same (a b : Expr) : MetaM Bool := withReducible (isDefEq a b)
  let lctx ← getLCtx
  -- the read span must be one side of a local `spansDisjoint`; the other side is the account
  for dd in lctx do
    let td := (← instantiateMVars dd.type).consumeMData
    unless td.isAppOfArity ``spansDisjoint 4 do continue
    let (b, sz, hd) ← if (← same (td.getArg! 2) q) && (← same (td.getArg! 3) z) then
        pure (td.getArg! 0, td.getArg! 1, dd.toExpr)
      else if (← same (td.getArg! 0) q) && (← same (td.getArg! 1) z) then
        pure (td.getArg! 2, td.getArg! 3, ← mkAppM ``spansDisjoint_symm #[dd.toExpr])
      else continue
    -- the write is the account itself or `account + offset`
    let mut off? := none
    if ← same a b then off? := some none
    else if a.isAppOfArity ``HAdd.hAdd 6 then
      if ← same (a.getArg! 4) b then off? := some (some (a.getArg! 5))
    let some off := off? | continue
    let some dv ← lctx.findDeclM? fun dv => do
        let tv := (← instantiateMVars dv.type).consumeMData
        unless tv.isAppOfArity ``SpanValid 2 do return none
        unless (← same (tv.getArg! 0) b) && (← same (tv.getArg! 1) sz) do return none
        return some dv
      | continue
    let width := if wspan then n else mkApp (mkConst ``UInt64.toNat) n
    let szN := mkApp (mkConst ``UInt64.toNat) sz
    let fitTy ← match off with
      | some o => mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkApp (mkConst ``UInt64.toNat) o, width], szN]
      | none => mkAppM ``LE.le #[width, szN]
    if fitTy.hasFVar || fitTy.hasMVar then continue
    let saved ← saveState
    try
      unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} (← mkDecide fitTy)
        (mkConst ``Bool.true)) do continue
      let lemma := match wspan, off with
        | true, some _ => ``wspan_layout_false | true, none => ``wspan_layout_false₀
        | false, some _ => ``inSpan_layout_false | false, none => ``inSpan_layout_false₀
      let pf ← mkAppM lemma #[dv.toExpr, ← mkDecideProof fitTy, hd, mkFVar inside, mkFVar h]
      g.assign (← mkFalseElim (← g.getType) pf)
      return true
    catch _ => saved.restore
  return false

/-- Close `False` from the `∨`-tree `h` and membership in the read span. -/
private def splitOrFalse (inside : FVarId) : Nat → MVarId → FVarId → TacticM Bool
  | 0, _, _ => return false
  | fuel + 1, g, h => g.withContext do
    let t := (← instantiateMVars (← h.getType)).consumeMData
    if t.isConstOf ``False then
      g.assign (← mkFalseElim (← g.getType) (mkFVar h)); return true
    if t.isAppOfArity ``Or 2 then
      let subs ← g.cases h
      for sg in subs do
        let some (Expr.fvar f) := sg.fields[0]? | return false
        let g' ← betaHyp sg.mvarId f
        unless ← splitOrFalse inside fuel g' f do return false
      return true
    let ht := (← instantiateMVars (← inside.getType)).consumeMData
    if ht.isAppOfArity ``inSpan 3 then
      let x := ht.getArg! 2
      for d in ← getLCtx do
        let hAvoid := (← instantiateMVars d.type).consumeMData
        unless hAvoid.isAppOfArity ``WireAuto.CpiBufAuto.Avoids 3 do continue
        let readSpan ← mkAppM ``inSpan #[hAvoid.getArg! 0, hAvoid.getArg! 1, x]
        unless ← withReducible (isDefEq ht readSpan) do continue
        unless ← withReducible (isDefEq t (mkApp (hAvoid.getArg! 2) x).headBeta) do continue
        g.assign (mkApp3 d.toExpr x (mkFVar inside) (mkFVar h))
        return true
    if ← layoutFalse g inside h then return true
    if ← arithClose g then return true
    -- dirty-data footprints of canonical slots
    if !(← instantiateMVars (← h.getType)).isAppOf ``TxCommitFrame.dirtyData then return false
    runQuiet g (← `(tactic| exact absurd ‹_› (by svm_disj)))

/-- Close `Avoids p n R` (or `∀ x, inSpan p n x → ¬ R x`). -/
def avoidClose (g : MVarId) : TacticM Bool := do
  if ← g.assumptionCore then return true
  let saved ← saveState
  try
    let (fvs, g) ← g.introN 3
    let g ← betaHyp g fvs[2]!
    if ← splitOrFalse fvs[1]! 128 g fvs[2]! then return true
    saved.restore; return false
  catch _ => saved.restore; return false

/-- Try every target branch structurally before invoking the arithmetic solver. -/
private def disjClose (arithmetic : Bool) : Nat → MVarId → FVarId → TacticM Bool
  | 0, _, _ => return false
  | fuel + 1, g, h => g.withContext do
    let t ← Core.betaReduce (← instantiateMVars (← g.getType)).consumeMData
    let hTy ← instantiateMVars (← h.getType)
    if t == hTy || (← withReducible (isDefEq t hTy)) then g.assign (mkFVar h); return true
    if t.isAppOfArity ``Or 2 then
      let (l, r) := (t.getArg! 0, t.getArg! 1)
      for (side, thm) in [(l, ``Or.inl), (r, ``Or.inr)] do
        let saved ← saveState
        let m ← mkFreshExprSyntheticOpaqueMVar side
        if ← disjClose arithmetic fuel m.mvarId! h then
          g.assign (← mkAppOptM thm #[l, r, m]); return true
        saved.restore
      return false
    if t.consumeMData.isConstOf ``True then g.assign (mkConst ``True.intro); return true
    if t.isAppOfArity ``inSpan 3 && hTy.isAppOfArity ``WSpan 3 then
      let len ← mkAppM ``UInt64.toNat #[t.getArg! 1]
      let span ← mkAppM ``WSpan #[t.getArg! 0, len, t.getArg! 2]
      if ← withReducible (isDefEq span hTy) then
        let hvTy ← mkAppM ``SpanValid #[t.getArg! 0, t.getArg! 1]
        let hv ← mkFreshExprSyntheticOpaqueMVar hvTy
        if ← hv.mvarId!.assumptionCore then
          g.assign (← mkAppM ``inSpan_of_wspan_valid #[hv, mkFVar h]); return true
    if arithmetic then arithClose g else return false

/-- Close the target from a local `∀ y, Q y → P y` when the goal is `P x`. -/
private def viaHyp (g : MVarId) (h : FVarId) : TacticM Bool := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.getAppFn.isFVar do return false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (← instantiateMVars d.type).consumeMData.isForall do continue
    let saved ← saveState
    try
      let mut ok := true
      for g' in ← g.apply d.toExpr do
        unless (← g'.assumptionCore) || (← disjClose false 128 g' h) || (← arithClose g') do
          ok := false; break
      if ok then return true
      saved.restore
    catch _ => saved.restore
  return false

/-- A target `A ∨ B ∨ P x` closed through a local `∀ y, Q y → P y`. -/
private partial def orVia (g : MVarId) (h : FVarId) : TacticM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``Or 2 then
    let (l, r) := (t.getArg! 0, t.getArg! 1)
    for (side, thm) in [(l, ``Or.inl), (r, ``Or.inr)] do
      let saved ← saveState
      let m ← mkFreshExprSyntheticOpaqueMVar side
      if ← orVia m.mvarId! h then
        g.assign (← mkAppOptM thm #[l, r, m]); return true
      saved.restore
    return false
  viaHyp g h

/-- Split `∨`-hypotheses and close every branch structurally or arithmetically. -/
private def inclGo : Nat → MVarId → FVarId → TacticM Bool
  | 0, _, _ => return false
  | fuel + 1, g, h => g.withContext do
    let t := (← instantiateMVars (← h.getType)).consumeMData
    if t.isConstOf ``False then
      g.assign (← mkFalseElim (← g.getType) (mkFVar h)); return true
    if t.isAppOfArity ``Or 2 then
      let subs ← g.cases h
      for sg in subs do
        let some (Expr.fvar f) := sg.fields[0]? | return false
        let g' ← betaHyp sg.mvarId f
        unless ← inclGo fuel g' f do return false
      return true
    if ← disjClose false 128 g h then return true
    if ← orVia g h then return true
    if ← arithClose g then return true
    disjClose true 128 g h

/-- Close `∀ x, R x → T x`. -/
def inclClose (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let (fvs, g) ← g.introN 2
    let g ← betaHyp g fvs[1]!
    if ← inclGo 32 g fvs[1]! then return true
    saved.restore; return false
  catch _ => saved.restore; return false

/-- Close `¬ R x`: every branch of the footprint `R` misses `x`. -/
def notClose (g : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let (fvs, g) ← g.introN 1
    let g ← betaHyp g fvs[0]!
    if ← inclGo 32 g fvs[0]! then return true
    saved.restore; return false
  catch _ => saved.restore; return false

/-! #### Goals -/

private def proveSide (g : MVarId) : TacticM Unit := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOf ``WireAuto.CpiBufAuto.Avoids then
    if ← avoidClose g then return
  if ← closeSide g then return
  throwError "svm_frame_close: cannot prove{indentExpr t}"

/-- `AccMemUnchanged a b p n` along local frames. -/
def proveUnch (g : MVarId) (graph : Option (Array Edge) := none) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (a, b, p, n) := (t.getArg! 0, t.getArg! 1, t.getArg! 2, t.getArg! 3)
  if a == b then g.assign (← mkAppM ``AccMemUnchanged.refl #[a, p, n]); return
  if ← g.assumptionCore then return
  for path in paths (← graph.getDM collectEdges) a b true do
    let saved ← saveState
    try
      let mut acc : Option Expr := none
      for (e, fwd) in path do
        let av ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``WireAuto.CpiBufAuto.Avoids
          #[p, n, e.region])
        proveSide av.mvarId!
        let step ← mkAppM (if fwd then ``unch_fwd else ``unch_bwd) #[e.mem, av]
        acc ← match acc with
          | none => pure (some step)
          | some x => some <$> mkAppM ``AccMemUnchanged.trans #[x, step]
      let some pf := acc | throwError "empty path"
      unless ← isDefEq (← inferType pf) t do throwError "path mismatch"
      g.assign pf
      return
    catch _ => saved.restore
  throwError "svm_frame_close: no chain of local frames from{indentExpr a}\nto{indentExpr b}\n\
    avoids [{p}, {p} + {n})"

/-- `memEqOutside b.mem a.mem T` along local frames, widening every region into `T`. -/
def proveMemEq (g : MVarId) (a b T : Expr)
    (graph : Option (Array Edge) := none) : TacticM Unit := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  if ← g.assumptionCore then return
  if a == b then
    let mem ← mkAppM ``SvmState.mem #[a]
    g.assign (← mkAppM ``memEqOutside_refl #[mem, T])
    return
  for path in paths (← graph.getDM collectEdges) a b true do
    let saved ← saveState
    try
      let mut acc : Option Expr := none
      for (e, fwd) in path do
        let step ← if fwd then pure e.mem else mkAppM ``memEq_symm #[e.mem]
        acc ← match acc with
          | none => pure (some step)
          | some x => some <$> mkAppM ``memEq_trans #[x, step]
      let some pf := acc | throwError "empty path"
      let R := (← instantiateMVars (← inferType pf)).getArg! 2
      let subTy ← withLocalDeclD `x (mkConst ``UInt64) fun x => do
        mkForallFVars #[x] (← mkArrow (← Core.betaReduce (mkApp R x))
          (← Core.betaReduce (mkApp T x)))
      let sub ← mkFreshExprSyntheticOpaqueMVar subTy
      unless ← inclClose sub.mvarId! do throwError "inclusion"
      let pf ← mkAppM ``memEq_weaken #[pf, sub]
      unless ← isDefEq (← inferType pf) goal do throwError "path mismatch"
      g.assign pf
      return
    catch _ => saved.restore
  throwError "svm_frame_close: no chain of local frames from{indentExpr a}\nto{indentExpr b}\n\
    fits inside the footprint{indentExpr T}"

/-- `SymFrame W a b` along `SymFrame`-capable frames. -/
def proveFrame (g : MVarId) (graph : Option (Array Edge) := none) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let (W, a, b) := (t.getArg! 0, t.getArg! 1, t.getArg! 2)
  if a == b then g.assign (← mkAppM ``SymFrame.refl #[W, a]); return
  if ← g.assumptionCore then return
  for path in paths (← graph.getDM collectEdges) a b false (needFrame := true) do
    let saved ← saveState
    try
      let mut acc : Option Expr := none
      for (e, fwd) in path do
        let some fr := (if fwd then e.frame? else e.reverseFrame?) | throwError "no frame"
        acc ← match acc with
          | none => pure (some fr)
          | some x => some <$> mkAppM ``SymFrame.trans #[x, fr]
      let some pf := acc | throwError "empty path"
      let V := (← instantiateMVars (← inferType pf)).getArg! 0
      let sp ← mkAppM ``UInt64.toNat #[← mkAppM ``SvmState.stackSp #[a]]
      let T ← lamRegion sp W
      let subTy ← withLocalDeclD `x (mkConst ``UInt64) fun x => do
        mkForallFVars #[x] (← mkArrow (← Core.betaReduce (mkApp V x))
          (← Core.betaReduce (mkApp T x)))
      let sub ← mkFreshExprSyntheticOpaqueMVar subTy
      unless ← inclClose sub.mvarId! do throwError "inclusion"
      let pf ← mkAppM ``SymFrame.weaken_below #[pf, sub]
      unless ← isDefEq (← inferType pf) t do throwError "path mismatch"
      g.assign pf
      return
    catch _ => saved.restore
  throwError "svm_frame_close: no chain of `SymFrame`s from{indentExpr a}\nto{indentExpr b}\n\
    fits inside{indentExpr W}"

/-! #### State fields, pointwise memory and write footprints -/

/-- A state field `σ.f` (any `SvmState` projection except `mem`). -/
private def fieldProj? (e : Expr) : MetaM (Option (Name × Expr)) := do
  let e := e.consumeMData
  let .app (.const c _) a := e | return none
  unless c.getPrefix == ``SvmState && c != ``SvmState.mem do return none
  unless (← getEnv).isProjectionFn c do return none
  return some (c, a)

/-- Edges of local facts that preserve the field `c`: `b.c = a.c`, with the proof in `mem`. -/
def fieldEdges (c : Name) : MetaM (Array Edge) := do
  let proj := mkConst c
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t.isAppOfArity ``SymFrame 3 then
      if c == ``SvmState.slot then
        out := out.push { src := t.getArg! 1, dst := t.getArg! 2, region := proj
                          mem := ← mkAppM ``SymFrame.slotEq #[d.toExpr] }
      continue
    let mut pf := d.toExpr
    let mut ty := t
    if let some (_, _, fn, s, ok) := runParts? t then
      if fn.isAppOfArity ``pubkeyCopy 2 && ok.isAppOfArity ``SvmStep.ok 3 then
        pf ← mkAppM ``SymFrame.pubkeyCopy_state #[d.toExpr]
        ty ← instantiateMVars (← inferType pf)
      else if let some w ← writeEqOfRun? d.toExpr fn s ok then
        pf := w; ty ← instantiateMVars (← inferType w)
    let some (sty, b, rhs) := ty.eq? | continue
    unless sty.isConstOf ``SvmState do continue
    let v ← whnfD (mkApp proj rhs)
    let a ← match v.consumeMData with
      | .app (.const c' _) a => pure (if c' == c then some a else none)
      | .proj _ _ a => pure (some a)
      | _ => pure none
    let some a := a | continue
    unless ← isDefEq v (mkApp proj a) do continue
    let eq ← mkExpectedTypeHint (← mkAppM ``congrArg #[proj, pf])
      (← mkEq (mkApp proj b) (mkApp proj a))
    out := out.push { src := a, dst := b, region := proj, mem := eq }
  return out

/-- `b.f = a.f` along field-preserving local facts; `stackSp` also uses the stack-pointer bounds. -/
def proveField (g : MVarId) (c : Name) (a b : Expr) : TacticM Bool := g.withContext do
  let proj := mkConst c
  if a == b then g.assign (← mkEqRefl (mkApp proj a)); return true
  for path in paths (← fieldEdges c) a b true do
    let mut acc : Option Expr := none
    for (e, fwd) in path do
      let step ← if fwd then pure e.mem else mkEqSymm e.mem
      acc ← match acc with
        | none => pure (some step)
        | some x => some <$> mkEqTrans step x
    if let some pf := acc then
      g.assign pf
      return true
  if c == ``SvmState.stackSp then
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``UInt64.toNat #[mkApp proj b])
      (← mkAppM ``UInt64.toNat #[mkApp proj a]))
    if ← arithClose m.mvarId! then
      let iff ← mkAppOptM ``UInt64.toNat_inj #[some (mkApp proj b), some (mkApp proj a)]
      g.assign (← mkAppM ``Iff.mp #[iff, m])
      return true
  return false

/-- `b.mem x = a.mem x` along local frames whose footprints miss `x`. -/
def proveMemPoint (g : MVarId) (a b x : Expr) (graph : Option (Array Edge) := none) :
    TacticM Bool := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  if a == b then g.assign (← mkEqRefl goal.appFn!.appArg!); return true
  for path in paths (← graph.getDM collectEdges) a b true do
    let saved ← saveState
    try
      let mut acc : Option Expr := none
      for (e, fwd) in path do
        let step ← if fwd then pure e.mem else mkAppM ``memEq_symm #[e.mem]
        acc ← match acc with
          | none => pure (some step)
          | some y => some <$> mkAppM ``memEq_trans #[y, step]
      let some pf := acc | throwError "empty path"
      let R := (← instantiateMVars (← inferType pf)).getArg! 2
      let hn ← mkFreshExprSyntheticOpaqueMVar (mkNot (← Core.betaReduce (mkApp R x)))
      unless ← notClose hn.mvarId! do throwError "footprint"
      let pf := mkApp2 pf x hn
      unless ← isDefEq (← inferType pf) goal do throwError "path mismatch"
      g.assign pf
      return true
    catch _ => saved.restore
  return false

/-- `WritesWithin R m` for an action built from stores, `pubkeyCopy`, binds and branches. -/
partial def proveWritesWithin (g : MVarId) : TacticM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``WritesWithin 3 do return false
  if ← g.assumptionCore then return true
  let (α, R, m) := (t.getArg! 0, t.getArg! 1, (t.getArg! 2).consumeMData.headBeta)
  let sub (R' : Expr) : MetaM Expr := withLocalDeclD `x (mkConst ``UInt64) fun x => do
    mkForallFVars #[x] (← mkArrow (← Core.betaReduce (mkApp R' x)) (← Core.betaReduce (mkApp R x)))
  -- a leaf (lemma or local fact) with some footprint `R'`, weakened to `R`
  let leaf (e : Expr) (concl : Expr) : TacticM Bool := do
    unless concl.isAppOfArity ``WritesWithin 3 do return false
    unless (concl.getArg! 2).consumeMData.getAppFn.constName? == m.getAppFn.constName? do
      return false
    unless ← isDefEq (concl.getArg! 0) α <&&> isDefEq (concl.getArg! 2) m do return false
    let sg ← mkFreshExprSyntheticOpaqueMVar (← sub (← instantiateMVars (concl.getArg! 1)))
    unless ← inclClose sg.mvarId! do return false
    g.assign (← mkAppM ``WritesWithin.weaken #[sg, e])
    return true
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let saved ← saveState
    if ← leaf d.toExpr (← instantiateMVars d.type).consumeMData then return true
    saved.restore
  let leaves : List Name :=
    [``WritesWithin.rawStoreU8, ``WritesWithin.rawStoreU16, ``WritesWithin.rawStoreU32,
     ``WritesWithin.rawStoreU64, ``WritesWithin.storeU8, ``WritesWithin.storeU16,
     ``WritesWithin.storeU32, ``WritesWithin.storeU64, ``WritesWithin.addU64At,
     ``WritesWithin.subU64At, ``WritesWithin.pubkeyCopy]
  for thm in leaves do
    let saved ← saveState
    try
      let c ← mkConstWithFreshMVarLevels thm
      let (args, bis, concl) ← forallMetaTelescope (← inferType c)
      if ← leaf (mkAppN c args) concl then
        for i in [:args.size] do
          let mv := args[i]!.mvarId!
          if bis[i]! != .default || (← mv.isAssigned) then continue
          let m' ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← mv.getType))
          mv.assign m'
          unless ← closeSide m'.mvarId! do throwError "side condition"
        return true
      saved.restore
    catch _ => saved.restore
  let comb (thm : Name) (n : Nat) : TacticM Bool := do
    let saved ← saveState
    try
      let gs ← g.apply (← mkConstWithFreshMVarLevels thm)
      if gs.length != n then throwError "arity"
      for g' in gs do
        let (_, g') ← g'.intros
        unless ← proveWritesWithin g' do throwError "branch"
      return true
    catch _ => saved.restore; return false
  if m.isAppOfArity ``Bind.bind 6 then return ← comb ``WritesWithin.bind 2
  if m.isAppOfArity ``ite 5 then return ← comb ``WritesWithin.ite 2
  if m.isAppOfArity ``dite 5 then return ← comb ``WritesWithin.dite 2
  if m.isAppOfArity ``Pure.pure 4 then return ← comb ``WritesWithin.pure 0
  return false

/-- The transfer lemma for a read equality `R s' args = R s args`, if `R` is a known reader. -/
private def readLemma? (lhs rhs : Expr) : MetaM (Option Name) := do
  let lhs := lhs.consumeMData
  let rhs := rhs.consumeMData
  let some c := lhs.getAppFn.constName? | return none
  unless rhs.getAppFn.constName? == some c do return none
  let la := lhs.getAppArgs
  let ra := rhs.getAppArgs
  unless la.size == ra.size do return none
  -- every argument except the state must agree (up to unfolding)
  let sameExcept (st : Nat) : MetaM Bool := do
    for i in [:la.size] do
      if i != st then
        unless ← isDefEq la[i]! ra[i]! do return false
    return true
  let simple : List (Name × Name) :=
    [(``SvmState.readU8, ``readU8_of_unch), (``SvmState.readU16, ``readU16_of_unch),
     (``SvmState.readU32, ``readU32_of_unch), (``SvmState.readU64, ``readU64_of_unch),
     (``readPubkey, ``readPubkey_of_unch), (``SvmState.readI64, ``readI64_of_unch),
     (``accKey, ``accKey_of_unch),
     (``accOwner, ``accOwner_of_unch)]
  for (op, thm) in simple do
    if c == op && la.size == 2 then
      return if ← sameExcept 0 then some thm else none
  if c == ``TypedStructCodec.read && la.size == 4 then
    return if ← sameExcept 2 then some ``codecRead_of_unch else none
  if let .str ns "read" := c then
    let agree := ns ++ `read_eq_of_mem_agree
    if (← getEnv).contains agree && la.size == 2 then
      return if ← sameExcept 0 then some agree else none
  return none

private def proveRead (g : MVarId) (thm : Name)
    (graph : Option (Array Edge)) : TacticM Unit := g.withContext do
  let goal ← instantiateMVars (← g.getType)
  let c ← mkConstWithFreshMVarLevels thm
  let (args, bis, _) ← forallMetaTelescopeReducing (← inferType c)
  let e := mkAppN c args
  unless ← isDefEq (← inferType e) goal do throwError "svm_frame_close: read lemma mismatch"
  for i in [:args.size] do
    let m := args[i]!.mvarId!
    if bis[i]! != .default || (← m.isAssigned) then continue
    let ty := (← instantiateMVars (← m.getType)).consumeMData
    let m' ← mkFreshExprSyntheticOpaqueMVar ty
    m.assign m'
    if ty.isAppOf ``AccMemUnchanged then proveUnch m'.mvarId! graph
    else proveSide m'.mvarId!
  g.assign (← instantiateMVars e)

/-- Close read-preservation, `SymFrame`, `MemStackOr`, `MemBelowSpOr`, `MemBelowBoundOr`,
    `memEqOutside`, `AccMemUnchanged` and `HdrEq` goals from the local frames, exact state
    equations and stack facts, chaining intermediate states by breadth-first search. -/
def frameClose (g : MVarId) (graph : Option (Array Edge) := none) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if ← g.assumptionCore then return
  if t.isAppOfArity ``AccMemUnchanged 4 then return ← proveUnch g graph
  if t.isAppOfArity ``SymFrame 3 then return ← proveFrame g graph
  if t.isAppOfArity ``MemStackOr 3 then
    let hi ← mkAppM ``UInt64.toNat #[mkConst ``STACK_MEM_HI]
    return ← proveMemEq g (t.getArg! 0) (t.getArg! 1) (← lamRegion hi (t.getArg! 2)) graph
  if t.isAppOfArity ``MemBelowSpOr 3 then
    let a := t.getArg! 0
    let sp ← mkAppM ``UInt64.toNat #[← mkAppM ``SvmState.stackSp #[a]]
    return ← proveMemEq g a (t.getArg! 1) (← lamRegion sp (t.getArg! 2)) graph
  if t.isAppOfArity ``MemBelowBoundOr 4 then
    return ← proveMemEq g (t.getArg! 1) (t.getArg! 2) (← lamRegion (t.getArg! 0) (t.getArg! 3)) graph
  if t.isAppOfArity ``memEqOutside 3 then
    if let (some b, some a) := (stateOfMem? (t.getArg! 0), stateOfMem? (t.getArg! 1)) then
      return ← proveMemEq g a b (t.getArg! 2) graph
  if t.isAppOfArity ``WireAuto.CpiBufAuto.HdrEq 3 then
    let (s, s', acc) := (t.getArg! 0, t.getArg! 1, t.getArg! 2)
    let hv ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``SpanValid #[acc, ← mkNumeral
      (mkConst ``UInt64) 88])
    proveSide hv.mvarId!
    let hu ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``AccMemUnchanged #[s, s', acc,
      ← mkNumeral (mkConst ``UInt64) 88])
    proveUnch hu.mvarId! graph
    g.assign (← mkAppM ``WireAuto.CpiBufAuto.HdrEq.of_unchanged #[hv, hu])
    return
  if t.isAppOfArity ``WritesWithin 3 then
    if ← proveWritesWithin g then return
  if let some (_, lhs, rhs) := t.eq? then
    if lhs == rhs then g.assign (← mkEqRefl lhs); return
    if let (some (c, l), some (c', r)) := (← fieldProj? lhs, ← fieldProj? rhs) then
      if c == c' && (← proveField g c r l) then return
    if let (.app lf x, .app rf y) := (lhs.consumeMData, rhs.consumeMData) then
      if lf.isAppOfArity ``SvmState.mem 1 && rf.isAppOfArity ``SvmState.mem 1 && (← isDefEq x y) then
        if ← proveMemPoint g rf.appArg! lf.appArg! x graph then return
    if let some thm ← readLemma? lhs rhs then return ← proveRead g thm graph
    if ← readback g lhs graph then return
    if ← readback g rhs graph (symm := true) then return
  throwError "svm_frame_close: unsupported goal{indentExpr t}"
where
  /-- `R s' p = v` from a local write `b = a.writeXX p v` and preservation from `b` to `s'`. -/
  readback (g : MVarId) (lhs : Expr) (graph : Option (Array Edge)) (symm := false) : TacticM Bool := g.withContext do
    let lhs := lhs.consumeMData
    let readers : List (Name × Name × List Name) :=
      [(``SvmState.readU8, ``SvmState.writeU8, [``readU8_of_written]),
       (``SvmState.readU16, ``SvmState.writeU16, [``readU16_of_written]),
       (``SvmState.readU32, ``SvmState.writeU32, [``readU32_of_written]),
       (``SvmState.readU64, ``SvmState.writeU64, [``readU64_of_written]),
       (``SvmState.readI64, ``SvmState.writeU64, [``readI64_of_written_i64, ``readI64_of_written]),
       (``readPubkey, ``writePubkey, [``readPubkey_of_written])]
    for (rd, wr, thms) in readers do
      unless lhs.isAppOfArity rd 2 do continue
      let p := lhs.getArg! 1
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (_, _, w) := (← instantiateMVars d.type).eq? | continue
        let w := w.consumeMData
        unless w.isAppOfArity wr 3 do continue
        unless ← isDefEq (w.getArg! 1) p do continue
        for thm in thms do
          let saved ← saveState
          try
            let g' ← if symm then g.applySymm else pure g
            let c ← mkConstWithFreshMVarLevels thm
            let (args, bis, _) ← forallMetaTelescopeReducing (← inferType c)
            let e := mkAppN c args
            let hbIdx := args.size - (if rd == ``SvmState.readU8 then 2 else 3)
            unless ← isDefEq args[hbIdx]! d.toExpr do throwError "readback mismatch"
            unless ← isDefEq (← inferType e) (← g'.getType) do throwError "readback mismatch"
            for i in [:args.size] do
              let m := args[i]!.mvarId!
              if bis[i]! != .default || (← m.isAssigned) then continue
              let ty := (← instantiateMVars (← m.getType)).consumeMData
              let m' ← mkFreshExprSyntheticOpaqueMVar ty
              m.assign m'
              if ty.isAppOf ``AccMemUnchanged then proveUnch m'.mvarId! graph
              else proveSide m'.mvarId!
            g'.assign (← instantiateMVars e)
            return true
          catch _ => saved.restore
    if lhs.isAppOfArity ``readPubkey 2 then
      return ← readbackCopy g lhs graph symm
    return false
  /-- `readPubkey s' dst = readPubkey t src` from a local `pubkeyCopy dst src t = .ok () b` and
      preservation from `b` to `s'`; a different source state is reached by one more read transfer. -/
  readbackCopy (g : MVarId) (lhs : Expr) (graph : Option (Array Edge)) (symm : Bool) :
      TacticM Bool := g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, _, fn, _, ok) := runParts? (← instantiateMVars d.type).consumeMData | continue
      unless fn.isAppOfArity ``pubkeyCopy 2 && ok.isAppOfArity ``SvmStep.ok 3 do continue
      unless ← isDefEq (fn.getArg! 0) (lhs.getArg! 1) do continue
      let saved ← saveState
      try
        let g' ← if symm then g.applySymm else pure g
        let c ← mkConstWithFreshMVarLevels ``readPubkey_of_pubkeyCopy
        let (args, bis, concl) ← forallMetaTelescopeReducing (← inferType c)
        let e := mkAppN c args
        unless ← isDefEq args[args.size - 2]! d.toExpr do throwError "copy mismatch"
        unless ← isDefEq (concl.getArg! 1) lhs do throwError "copy mismatch"
        for i in [:args.size] do
          let m := args[i]!.mvarId!
          if bis[i]! != .default || (← m.isAssigned) then continue
          let ty := (← instantiateMVars (← m.getType)).consumeMData
          let m' ← mkFreshExprSyntheticOpaqueMVar ty
          m.assign m'
          if ty.isAppOf ``AccMemUnchanged then proveUnch m'.mvarId! graph
          else proveSide m'.mvarId!
        let e ← instantiateMVars e
        let goal ← instantiateMVars (← g'.getType)
        let some (_, _, rhs) := goal.eq? | throwError "not an equation"
        let have_ ← instantiateMVars (concl.getArg! 2)
        if ← isDefEq have_ rhs then g'.assign e
        else
          let tr ← mkFreshExprSyntheticOpaqueMVar (← mkEq have_ rhs)
          proveRead tr.mvarId! ``readPubkey_of_unch graph
          g'.assign (← mkEqTrans e tr)
        return true
      catch _ => saved.restore
    return false

end FrameClose

/-- Close `s'.readU8/16/32/64 p = s.readU… p`, `readPubkey`, `accKey`, `accOwner`, typed struct
    reads, `AccMemUnchanged`, `HdrEq`, `SymFrame W s s'`, `MemStackOr s s' W`, `MemBelowSpOr` and
    `memEqOutside` goals. Local `SymFrame`/`MemBelowSpOr`/`MemStackOr`/`memEqOutside` frames and
    exact state equations (`s₁ = s.writeU64 …`) and successful stores and pubkey copies are chained
    by breadth-first search. Footprint disjointness and inclusion use `Avoids`, span geometry, and
    the stack pointers of intermediate states. It also closes `s'.f = s.f` for every non-memory
    state field, `s'.mem x = s.mem x` outside every footprint, `readI64`/`readPubkey` readback
    (including after `pubkeyCopy`) and `WritesWithin P m` for store/bind/`if` actions. -/
elab (name := svmFrameClose) "svm_frame_close" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  FrameClose.frameClose g
  Lean.Elab.Tactic.replaceMainGoal []

/-- Synonym for `svm_frame_close`. -/
macro (name := svmCloseMem) "svm_close_mem" : tactic => `(tactic| svm_frame_close)

/-! ### 9. Self-tests -/

namespace SelfTest

/-! #### Test 1: a 25-step deposit handler in one `svm_symexec` and five `svm_frame_close` -/

svm_struct Vault where
  | magic : u32 @ 0
  | flag : u8 @ 4
  | total : u64 @ 8
  | fee : u64 @ 16
  | shares : u64 @ 24
  | authority : pubkey @ 32

/-- Parse, five account checks, two key comparisons, checked add/sub and `mulDiv64`,
    `zeroWords`, four `svm_struct` stores, `pubkeyCopy`, a stack buffer, a `u64` store and a
    log: 25 `SolanaM` steps. -/
private def handleDeposit (input admin : Ptr) : SolanaM Unit := do
  let (user, vault, tok, ix, prog) ← Input.parseStrict3 input
  checkSigner user
  checkWritable vault
  checkOwned vault prog 64
  let len ← AccountView.dataLen vault
  SolanaM.require (len == 64) 20
  checkMagic vault 0xCAFE
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tok) admin) 21
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr user) (AccountView.keyPtr vault))) 22
  let amt ← loadU64 ix.ptr 1
  let total ← Vault.get_total (AccountView.dataPtr vault)
  let newTotal ← checkedAdd64 total amt
  let fee ← Math.mulDiv64 amt 30 10000
  let net ← checkedSub64 amt fee
  CPI.zeroWords (AccountView.dataPtr vault) 40 3
  Vault.set_total (AccountView.dataPtr vault) newTotal
  Vault.set_fee (AccountView.dataPtr vault) fee
  Vault.set_shares (AccountView.dataPtr vault) net
  Vault.set_flag (AccountView.dataPtr vault) 1
  pubkeyCopy (AccountView.dataPtr vault + 32) (AccountView.keyPtr user)
  let buf ← stackAlloc 40
  storeU64 buf 0 net
  log64 amt fee net newTotal 0

/-- Serialized layout of the two accounts the handler touches. -/
private structure DepositLayout (user vault : AccountView) : Prop where
  vaultValid : SpanValid (AccountView.dataPtr vault) 64
  userValid : WireAuto.CpiBufAuto.inAccMem user 88
  disjoint : spansDisjoint user 88 (AccountView.dataPtr vault) 64

private theorem deposit_spec (input admin : Ptr) (s s' : SvmState)
    (hroom : MathSpecs.StackRoom s 4096)
    (hlay : ∀ user vault tok ix prog,
      Input.parseStrict3 input Err.invalidAccountData s = .ok (user, vault, tok, ix, prog) s →
        DepositLayout user vault)
    (h : handleDeposit input admin s = .ok () s') :
    ∃ user vault tok ix prog,
      Input.parseStrict3 input Err.invalidAccountData s = .ok (user, vault, tok, ix, prog) s ∧
      SymFrame (inSpan (AccountView.dataPtr vault) 64) s s' ∧
      MemStackOr s s' (inSpan (AccountView.dataPtr vault) 64) ∧
      WireAuto.CpiBufAuto.HdrEq s s' user ∧
      s'.readU32 (AccountView.dataPtr vault) = 0xCAFE ∧
      s'.readU64 (AccountView.dataPtr vault + 8) =
        s.readU64 (AccountView.dataPtr vault + 8) + s.readU64 (ix.ptr + 1) := by
  unfold handleDeposit at h
  svm_symexec h
  obtain ⟨_, _, _⟩ := hlay _ _ _ _ _ hparse
  refine ⟨_, _, _, _, _, hparse, ?_, ?_, ?_, ?_, ?_⟩
  · svm_frame_close
  · svm_frame_close
  · svm_frame_close
  · exact (show _ = _ by svm_frame_close).trans hmagic
  · svm_frame_close

/-! #### Test 2: a four-step transitive chain `s₀ → s₁ → s₂ → s₃ → s₄`

Each edge has a different form: a `SymFrame`, an exact write, a `MemStackOr` and a raw
`memEqOutside`. Every goal is closed by one call. -/

section Chain

variable {s₀ s₁ s₂ s₃ s₄ : SvmState} {base other : Ptr} {v : UInt64}

private theorem chain_reads (hv : SpanValid base 128) (ho : SpanValid other 64)
    (hd : spansDisjoint base 128 other 64) (hroom : MathSpecs.StackRoom s₀ 64)
    (h₁ : SymFrame (WSpan (base + 0) 8) s₀ s₁) (h₂ : s₂ = s₁.writeU64 (base + 16) v)
    (h₃ : MemStackOr s₂ s₃ (inSpan (base + 64) 32))
    (h₄ : memEqOutside s₄.mem s₃.mem (inSpan other 8)) :
    s₄.readU64 (base + 8) = s₀.readU64 (base + 8) ∧
      readPubkey s₄ (other + 16) = readPubkey s₀ (other + 16) ∧
      MemStackOr s₀ s₄ (fun x => inSpan base 128 x ∨ inSpan other 8 x) := by
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

private theorem chain_frame (hv : SpanValid base 128) (h₁ : SymFrame (WSpan (base + 0) 8) s₀ s₁)
    (h₂ : s₂ = s₁.writeU64 (base + 16) v) (h₃ : SymFrame (inSpan (base + 64) 32) s₂ s₃)
    (h₄ : s₄ = s₃.writeU64 (base + 120) v) :
    SymFrame (inSpan base 128) s₀ s₄ := by
  svm_frame_close

private theorem chain_readback (hv : SpanValid base 128)
    (h₂ : s₂ = s₁.writeU64 (base + 16) v) (h₃ : MemStackOr s₂ s₃ (inSpan (base + 64) 32))
    (h₄ : s₄ = s₃.writeU64 (base + 120) v) :
    s₄.readU64 (base + 16) = v := by
  svm_frame_close

end Chain

/-! #### Test 3: a program helper summarised by a rule -/

/-- A helper the engine does not inline on its own. -/
private def bumpCounter (p : Ptr) : SolanaM Unit := do
  let c ← loadU64 p 0
  storeU64 p 0 (c + 1)

/-- The rule for `bumpCounter`, itself proved by `svm_symexec`. -/
private theorem bumpCounter_rule {p : Ptr} {s s' : SvmState} (h : bumpCounter p s = .ok () s') :
    s' = s.writeU64 (p + 0) (s.readU64 (p + 0) + 1) ∧ SymFrame (WSpan (p + 0) 8) s s' ∧
      MathSpecs.StackStep s s' 0 := by
  unfold bumpCounter at h
  svm_symexec h
  exact ⟨hs₁, hframe, hstack⟩

private def handleBump (acc : AccountView) (p : Ptr) : SolanaM Unit := do
  checkSigner acc
  bumpCounter (p + 0)
  bumpCounter (p + 8)
  log64 0 0 0 0 0

private theorem bump_spec (acc : AccountView) (p : Ptr) (s s' : SvmState) (hv : SpanValid p 64)
    (hroom : MathSpecs.StackRoom s 0) (h : handleBump acc p s = .ok () s') :
    s'.readU64 (p + 16) = s.readU64 (p + 16) ∧ MemStackOr s s' (inSpan p 16) ∧
      s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 := by
  unfold handleBump at h
  svm_symexec h using [bumpCounter_rule]
  exact ⟨by svm_frame_close, by svm_frame_close, hsigner⟩

attribute [svm_symexec_rule] bumpCounter_rule

/-- Inlining a helper definition instead, with renamed accumulators. -/
private theorem bump_inline (acc : AccountView) (p : Ptr) (s s' : SvmState)
    (hv : SpanValid p 64) (h : handleBump acc p s = .ok () s') :
    SymFrame (inSpan p 16) s s' ∧ MathSpecs.StackStep s s' 0 := by
  unfold handleBump at h
  svm_symexec h using [bumpCounter] with hF hS
  fail_if_success (have := hbumpCounter)
  exact ⟨by svm_frame_close, hS⟩

/-! #### Test 4: rejections, each with an accepted twin -/

/-- Reading the written field is rejected; the neighbouring field is accepted. -/
private theorem reject_aliased (base : Ptr) (s s' : SvmState) (v : UInt64)
    (hv : SpanValid base 64) (h : storeU64 base 8 v s = .ok () s') :
    s'.readU64 (base + 16) = s.readU64 (base + 16) := by
  svm_symexec h
  fail_if_success (have : s'.readU64 (base + 8) = s.readU64 (base + 8) := by svm_frame_close)
  svm_frame_close

/-- A write to another account is not framed without a disjointness fact. -/
private theorem reject_missing_disjoint (a b : Ptr) (s s' : SvmState) (v : UInt64)
    (ha : SpanValid a 64) (_hb : SpanValid b 64) (h : storeU64 a 0 v s = .ok () s') :
    s'.readU64 (a + 8) = s.readU64 (a + 8) := by
  svm_symexec h
  fail_if_success (have : s'.readU64 b = s.readU64 b := by svm_frame_close)
  svm_frame_close

private theorem accept_with_disjoint (a b : Ptr) (s s' : SvmState) (v : UInt64)
    (ha : SpanValid a 64) (hb : SpanValid b 64) (hd : spansDisjoint a 64 b 64)
    (h : storeU64 a 0 v s = .ok () s') : s'.readU64 b = s.readU64 b := by
  svm_symexec h
  svm_frame_close

/-- A footprint that misses a write is rejected. -/
private theorem reject_small_footprint (base : Ptr) (s s' : SvmState) (v : UInt64)
    (hv : SpanValid base 64) (h : storeU64 base 8 v s = .ok () s') :
    SymFrame (inSpan base 16) s s' := by
  svm_symexec h
  fail_if_success (have : SymFrame (inSpan base 8) s s' := by svm_frame_close)
  svm_frame_close

/-- An opaque frame below the stack pointer is not a `MemStackOr` frame unless the stack
    pointer lies in stack memory. -/
private theorem reject_stack_bound (base : Ptr) (s s' : SvmState)
    (hF : SymFrame (inSpan base 8) s s') (hroom : MathSpecs.StackRoom s 0) :
    MemStackOr s s' (inSpan base 8) := by
  fail_if_success (have : MemStackOr s s' (inSpan base 8) := by clear hroom; svm_frame_close)
  svm_frame_close

/-- The engine stops at an undecided branch, and takes the branch its guard decides. -/
private def branchy (p : Ptr) : SolanaM Unit := do
  let t ← loadU8 p 0
  if t == 1 then storeU8 p 1 7
  storeU8 p 2 9

example (p : Ptr) (s s' : SvmState) (h : branchy p s = .ok () s') :
    branchy p s = .ok () s' := by
  have h' := h
  unfold branchy at h'
  svm_symexec h'
  -- nothing past the branch ran: no frame was accumulated
  fail_if_success (have := hframe)
  exact h

private theorem branch_decided (p : Ptr) (s s' : SvmState) (ht : s.readU8 (p + 0) = 1)
    (h : branchy p s = .ok () s') : s'.readU8 (p + 1) = 7 ∧ s'.readU8 (p + 2) = 9 := by
  unfold branchy at h
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close⟩

private theorem branch_split (p : Ptr) (s s' : SvmState) (h : branchy p s = .ok () s') :
    s'.readU8 (p + 2) = 9 := by
  unfold branchy at h
  svm_symexec +split h
  all_goals svm_frame_close

/-! #### Every `svm_frame_close` goal kind over one chain -/

private abbrev vaultCodec : TypedStructCodec Vault := svm_codec Vault

/-- Fifteen steps including account guards, a registered helper, account writes and stack writes. -/
private def updateVault (acc : AccountView) (base source delta : UInt64) : SolanaM Unit := do
  checkSigner acc
  checkWritable base
  bumpCounter base
  let count ← loadU64 base 0
  let total ← checkedAdd64 count delta
  storeU64 base 8 total
  storeU8 base 16 1
  storeU16 base 18 2
  rawStoreU32 (base + 20) 3
  pubkeyCopy (base + 24) (source + 32)
  let buf ← stackAlloc 24
  storeU64 buf 0 count
  storeU64 buf 8 total
  storeU64 base 56 delta
  log64 count total delta 0 0

private theorem updateVault_frame (acc : AccountView) (base other delta : UInt64) (s s' : SvmState)
    (hw : SpanValid base 64) (hv : SpanValid other Vault.size)
    (hd : spansDisjoint base 64 other Vault.size) (hr : MathSpecs.StackRoom s 24)
    (h : updateVault acc base other delta s = .ok () s') :
    SymFrame (inSpan base 64) s s' ∧ MemStackOr s s' (inSpan base 64) ∧
      AccMemUnchanged s s' other Vault.size ∧ s'.readU64 other = s.readU64 other ∧
      readPubkey s' (other + 32) = readPubkey s (other + 32) ∧
      Vault.read s' other = Vault.read s other ∧ vaultCodec.read s' other = vaultCodec.read s other := by
  unfold updateVault at h
  svm_symexec h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> svm_frame_close

/-- Chain raw successful writes, a symbolic footprint and a state alias, using the earlier stack bound. -/
private theorem mixed_writes {α : Type} (codec : TypedStructCodec α) {s₀ s₁ s₂ s₃ s₄ s₅ s₆ : SvmState}
    {base other len : Ptr} {u : Unit} (hv : SpanValid base len) (hr : MathSpecs.StackRoom s₀ 0)
    (hs : MathSpecs.StackStep s₀ s₁ 8) (ho : SpanValid other codec.size)
    (hd : spansDisjoint base len other codec.size) (hlen : 64 ≤ len.toNat)
    (h₁ : SymFrame (WSpan base len.toNat) s₁ s₂) (h₂ : storeU64 base 8 5 s₂ = .ok () s₃)
    (h₃ : pubkeyCopy (base + 16) other s₃ = .ok u s₄) (h₄ : s₄ = s₅)
    (h₅ : SymFrame (WSpan (base + 48) 8) s₅ s₆) :
    SymFrame (inSpan base len) s₁ s₆ ∧ MemStackOr s₁ s₆ (inSpan base len) ∧
      AccMemUnchanged s₁ s₆ other codec.size ∧ codec.read s₆ other = codec.read s₁ other := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> svm_close_mem

private theorem small_reads {s₀ s₁ s₂ : SvmState} {base : Ptr} (hv : SpanValid base 32)
    (h : rawStoreU32 base 7 s₀ = .ok () s₁) (he : s₂ = s₁.writeU16 (base + 4) 9) :
    s₂.readU8 (base + 8) = s₀.readU8 (base + 8) ∧
      s₂.readU16 (base + 8) = s₀.readU16 (base + 8) ∧
      s₂.readU32 (base + 8) = s₀.readU32 (base + 8) := by
  refine ⟨?_, ?_, ?_⟩ <;> svm_close_mem

private theorem opaque_footprint {α : Type} (codec : TypedStructCodec α) {W : Ptr → Prop}
    {p : Ptr} {s t : SvmState} (hv : SpanValid p codec.size) (hs : MathSpecs.StackRoom s 0)
    (hf : SymFrame W s t) (hw : WireAuto.CpiBufAuto.Avoids p codec.size W) :
    codec.read t p = codec.read s p := by
  svm_frame_close

private theorem goal_kinds {s₀ s₁ s₂ s₃ s₄ : SvmState} {base other : Ptr} {acc : AccountView}
    {v : UInt64} (hv : SpanValid base 256) (ho : SpanValid other 64)
    (hd : spansDisjoint base 256 other 64) (ha : WireAuto.CpiBufAuto.inAccMem acc 88)
    (hda : spansDisjoint acc 88 base 256) (hdo : spansDisjoint acc 88 other 64)
    (hroom : MathSpecs.StackRoom s₀ 64)
    (h₁ : SymFrame (WSpan (base + 0) 8) s₀ s₁) (h₂ : s₂ = s₁.writeU64 (base + 16) v)
    (h₃ : MemStackOr s₂ s₃ (inSpan (base + 64) 32))
    (h₄ : memEqOutside s₄.mem s₃.mem (inSpan other 8)) :
    Vault.read s₄ (base + 128) = Vault.read s₀ (base + 128) ∧
      vaultCodec.read s₄ (base + 128) = vaultCodec.read s₀ (base + 128) ∧
      accKey s₄ acc = accKey s₀ acc ∧ accOwner s₄ acc = accOwner s₀ acc ∧
      WireAuto.CpiBufAuto.HdrEq s₀ s₄ acc ∧ AccMemUnchanged s₀ s₄ (base + 200) 16 ∧
      MemBelowBoundOr STACK_MEM_HI.toNat s₀ s₄ (fun x => inSpan base 256 x ∨ inSpan other 8 x) ∧
      memEqOutside s₄.mem s₀.mem
        (fun x => x.toNat < STACK_MEM_HI.toNat ∨ inSpan base 256 x ∨ inSpan other 8 x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> svm_frame_close

/-- `MemBelowSpOr` needs frames bounded by the pre-state stack pointer: a `MemStackOr` edge
    (bounded by `STACK_MEM_HI`) is rejected, a `SymFrame` chain is accepted. -/
private theorem belowSp {s₀ s₁ s₂ : SvmState} {base : Ptr} {v : UInt64} (hv : SpanValid base 64)
    (h₁ : SymFrame (WSpan (base + 0) 8) s₀ s₁) (h₂ : s₂ = s₁.writeU64 (base + 16) v)
    (h₃ : MemStackOr s₀ s₁ (inSpan base 8)) :
    MemBelowSpOr s₀ s₂ (inSpan base 64) := by
  fail_if_success (have : MemBelowSpOr s₀ s₁ (inSpan base 8) := by clear h₁; svm_frame_close)
  have _ := h₃
  svm_frame_close

/-! #### Resumed, stepwise and control-flow runs -/

private def fiveStores (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 1
  storeU64 p 8 2
  let _ ← pure (1 : UInt64)
  let _ ← SolanaM.pure (2 : UInt64)
  storeU64 p 16 3
  storeU64 p 24 4

/-- A run in two parts continues the state numbering and still ends at `s'`. -/
private theorem resumed (p : Ptr) (s s' : SvmState) (hv : SpanValid p 64)
    (h : fiveStores p s = .ok () s') :
    s'.slot = s.slot ∧ s'.readU64 (p + 32) = s.readU64 (p + 32) := by
  unfold fiveStores at h
  svm_symexec h 2
  svm_symexec h
  exact ⟨hframe.slotEq, by svm_frame_close⟩

private theorem stepwise (p : Ptr) (s s' : SvmState) (h : fiveStores p s = .ok () s') :
    s'.slot = s.slot := by
  unfold fiveStores at h
  repeat svm_symexec_step h
  exact hframe.slotEq

private def branchAct (p : Ptr) (b : Bool) : SolanaM Unit := do
  (if b then storeU8 p 0 1 else storeU8 p 0 2) >>= fun _ => storeU8 p 1 3
  if _hb : b = true then storeU8 p 2 4 else storeU8 p 2 6

/-- An `if` in action position and a dependent `if`, both decided by `hb`. -/
private theorem branch_action (p : Ptr) (b : Bool) (s s' : SvmState) (hb : b = true)
    (h : branchAct p b s = .ok () s') : s'.readU8 (p + 0) = 1 ∧ s'.readU8 (p + 2) = 4 := by
  unfold branchAct at h
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close⟩

private def twice (p : Ptr) : SolanaM Unit := do
  storeU64 p 0 7
  storeU64 p 8 7

/-- A rule in bind form, itself proved with the engine. -/
@[svm_symexec_rule]
private theorem twice_bind_rule {β : Type} {p : Ptr} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (twice p >>= f) s = .ok r s') :
    ∃ s₁, twice p s = .ok () s₁ ∧ SymFrame (WSpan p 16) s s₁ ∧ f () s₁ = .ok r s' := by
  obtain ⟨u, s₁, h1, h2⟩ := (bind_ok_iff _ f r s s').mp h
  cases u
  refine ⟨s₁, h1, ?_, h2⟩
  have h1' := h1
  unfold twice at h1'
  svm_symexec h1'
  svm_frame_close

private def useTwice (p : Ptr) : SolanaM Unit := do
  twice p
  storeU64 p 16 9

private theorem bind_rule_runs (p : Ptr) (s s' : SvmState) (hv : SpanValid p 64)
    (h : useTwice p s = .ok () s') : SymFrame (inSpan p 24) s s' := by
  unfold useTwice at h
  svm_symexec h
  svm_frame_close

/-- A rule without a continuation stops the run instead of looping. -/
private theorem twice_no_cont {β : Type} {p : Ptr} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (_h : (twice p >>= f) s = .ok r s') : s.stackSp.toNat < UInt64.size :=
  s.stackSp.toBitVec.isLt

example (p : Ptr) (s s' : SvmState)
    (h : useTwice p s = .ok () s') : useTwice p s = .ok () s' := by
  have h' := h
  unfold useTwice at h'
  svm_symexec h' using [twice_no_cont]
  fail_if_success (have := hframe)
  exact h

/-! #### Rule-table sweep: every dispatch key, alias and the `PureOp` fallback -/

svm_struct Acct where
  | bal : u64 @ 0
  | owner : pubkey @ 8

private def sweepParse (input : Ptr) : SolanaM Unit := do
  let _ ← Input.parseIxOnly input
  let _ ← Input.parse0 input
  let _ ← Input.parse1 input
  let _ ← Input.parse2 input
  let _ ← Input.parse3 input
  let _ ← Input.parse4 input
  let _ ← Input.parse5 input
  let _ ← Input.parse6 input
  let _ ← Input.parse7 input
  let _ ← Input.parse8 input
  let _ ← Input.parse9 input
  let _ ← Input.parseStrict1 input
  let _ ← Input.parseStrict2 input
  let _ ← Input.parseStrict3 input
  let _ ← Input.parseStrict4 input
  let _ ← Input.parseStrict5 input
  let _ ← Input.parseStrict6 input
  let _ ← Input.parseStrict7 input
  let _ ← Input.parseStrict8 input
  let _ ← unpack1 input
  let _ ← unpack2 input
  let _ ← unpack3 input
  let _ ← unpack4 input
  let _ ← unpack5 input
  let _ ← unpack6 input
  let _ ← unpack7 input
  let _ ← unpack8 input
  SolanaM.pure ()

/-- `hpost` exists only if execution reached the final `pure`. -/
private theorem sweepParse_runs (input : Ptr) (s s' : SvmState)
    (h : sweepParse input s = .ok () s') : s' = s := by
  unfold sweepParse at h
  svm_symexec h
  exact hpost

private def sweepChecks (a b : AccountView) (p : Ptr) (ix : LeanSVM.ByteSlice) :
    SolanaM Unit := do
  let _ ← loadU8 p 0
  let _ ← loadU16 p 1
  let _ ← loadU32 p 2
  let _ ← loadU64 p 3
  let _ ← rawLoadU8 p
  let _ ← rawLoadU16 p
  let _ ← rawLoadU32 p
  let _ ← rawLoadU64 p
  let _ ← AccountView.dataLen a
  let _ ← AccountView.lamports a
  let _ ← AccountView.isSigner a
  let _ ← AccountView.isWritable a
  let _ ← AccountView.isExecutable a
  let _ ← AccountView.nextCursor a
  let _ ← pubkeyEq p (p + 32)
  let _ ← PeelFrameAuto.pubkeyIsZero p
  requireKeyEq (AccountView.keyPtr a) (AccountView.keyPtr b)
  requireKeyNe (AccountView.keyPtr a) p
  checkSigner a
  AccountView.requireSigner b
  checkWritable a
  AccountView.requireWritable b
  checkOwned a p 64
  checkExecutable b
  CPI.checkSystemProg b
  CPI.checkTokenProg a
  CPI.checkTokenOr2022Prog a
  checkMagic a 7
  checkOwnedMagic a p 64 7
  checkUninit b
  checkUninitErr b 3
  let _ ← AccountView.readDataU8 a 1
  let _ ← AccountView.readDataU32 a 2
  let _ ← AccountView.readDataU64 a 3
  let _ ← readIxTag ix
  let _ ← readIxU8 ix 1
  let _ ← readIxU64 ix 2
  let _ ← loadPubkeyAt p 8
  let _ ← checkedAdd64 1 2
  let _ ← checkedSub64 3 2
  let _ ← checkedMul64 2 3
  requireNonDup a
  let _ ← pure (1 : UInt64)
  let _ ← SolanaM.pure (2 : UInt64)
  Acct.require_owner (AccountView.dataPtr a) p
  sysLogComputeUnits
  logComputeUnits
  pure ()

private theorem sweepChecks_runs (a b : AccountView) (p : Ptr) (ix : LeanSVM.ByteSlice)
    (s s' : SvmState) (h : sweepChecks a b p ix s = .ok () s') : s' = s := by
  unfold sweepChecks at h
  svm_symexec h
  exact hpost

private def sweepStores (a p q : Ptr) (k : Pubkey) : SolanaM Unit := do
  storeU8 p 0 1
  storeU16 p 2 1
  storeU32 p 4 1
  storeU64 p 8 1
  rawStoreU8 q 1
  rawStoreU16 (q + 2) 1
  rawStoreU32 (q + 4) 1
  rawStoreU64 (q + 8) 1
  storePubkeyAt p 16 k
  let _ ← addU64At p 8 1
  let _ ← addU64AtErr p 8 1 9
  let _ ← subU64At p 8 1 9
  let _ ← Acct.add_bal a 1
  let _ ← Acct.sub_bal a 1
  Acct.copy_owner a q
  pubkeyCopy (p + 48) q
  CPI.zeroWords p 0 2
  let r ← Math.mulDiv64 3 4 5
  let buf ← stackAlloc 16
  storeU64 buf 0 r
  log64 1 2 3 4 5
  sysLog64 1 2 3 4 5

/-- `hframe : SymFrame _ s s'` ends at `s'` only if every step ran. -/
private theorem sweepStores_runs (a p q : Ptr) (k : Pubkey) (s s' : SvmState)
    (hroom : MathSpecs.StackRoom s 64) (h : sweepStores a p q k s = .ok () s') :
    s'.slot = s.slot := by
  unfold sweepStores at h
  svm_symexec h
  exact hframe.slotEq

/-! #### Undischarged stack room becomes side goals -/

private def Room (s : SvmState) : Prop := 32 ≤ s.stackSp.toNat

private def roomy (a b : UInt64) : SolanaM Unit := do
  let q ← Math.mulDiv64 a b 7
  let buf ← stackAlloc 24
  storeU64 buf 0 q

/-- `Room` is opaque to the engine, so the two room premises are left as side goals:
    `8 ≤ s.stackSp.toNat` and `24 ≤ s₁.stackSp.toNat`. -/
private theorem roomy_side (a b : UInt64) (s s' : SvmState) (hr : Room s)
    (h : roomy a b s = .ok () s') : s'.slot = s.slot := by
  unfold roomy at h
  svm_symexec h
  · exact hframe.slotEq
  all_goals (unfold Room at hr; (try unfold MathSpecs.StackStep at *); omega)

private theorem clockAndCeilAndCpi (a b d ip : UInt64) (s s' : SvmState)
    (room : 8 ≤ s.stackSp.toNat)
    (run : (do
      let rc ← sysGetClock 0
      SolanaM.require (rc == 1) 1
      let _ ← Math.mulDiv64Ceil a b d
      let rc ← sysInvokeSignedC ip 0 0 0 0
      SolanaM.require (rc == 0) 1) s = .ok () s') :
    s'.slot = s.slot := by
  svm_symexec run
  · exact hframe.slotEq
  all_goals first | assumption | omega

/-! #### Public API manifest (fails to elaborate if a symbol is missing) -/

open Lean in
run_cmd do
  let _ : List Name :=
    [``WSpan, ``MemBelowBoundOr, ``MemBelowSpOr, ``SymFrame, ``withStackSp,
     ``SymFrame.refl, ``SymFrame.trans, ``SymFrame.weaken, ``SymFrame.weaken_below,
     ``SymFrame.to_memStackOr, ``SymFrame.of_pureM, ``SymFrame.of_memEqOutside,
     ``SymFrame.of_storeU8, ``SymFrame.of_storeU16, ``SymFrame.of_storeU32, ``SymFrame.of_storeU64,
     ``SymFrame.of_rawStoreU8, ``SymFrame.of_rawStoreU16, ``SymFrame.of_rawStoreU32,
     ``SymFrame.of_rawStoreU64, ``SymFrame.of_addU64AtErr, ``SymFrame.of_subU64AtErr,
     ``SymFrame.of_pubkeyCopy, ``SymFrame.of_zeroWords, ``SymFrame.of_stackAlloc,
     ``SymFrame.of_if, ``SymFrame.of_sysInvokeSignedC, ``SymFrame.of_sysInvokeSignedC_stackOnly,
     ``SymFrame.of_mulDiv64, ``SymFrame.of_log64, ``SymFrame.of_writesWithin,
     ``SymFrame.readU8_preserved, ``SymFrame.readU16_preserved, ``SymFrame.readU32_preserved,
     ``SymFrame.readU64_preserved, ``SymFrame.readPubkey_preserved,
     ``SymFrame.readStruct_preserved, ``SymFrame.accHeader_preserved,
     ``step_require, ``step_pure, ``step_loadU8, ``step_loadU16, ``step_loadU32, ``step_loadU64,
     ``step_rawLoadU8, ``step_rawLoadU16, ``step_rawLoadU32, ``step_rawLoadU64, ``step_dataLen,
     ``step_isSigner, ``step_isWritable, ``step_isExecutable, ``step_lamports, ``step_nextCursor,
     ``step_pubkeyEq, ``step_pubkeyIsZero, ``step_requireKeyEq, ``step_requireKeyNe,
     ``step_checkSigner, ``step_checkWritable, ``step_checkOwned, ``step_checkExecutable,
     ``step_checkSystemProg, ``step_checkTokenProg, ``step_checkedAdd64, ``step_checkedSub64,
     ``step_checkedMul64, ``step_mulDiv64, ``step_mulDiv64Ceil, ``step_parseIxOnly,
     ``step_parseStrict1, ``step_parseStrict2, ``step_parseStrict3, ``step_parseStrict4,
     ``step_parseStrict5, ``step_parseStrict6, ``step_parseStrict7, ``step_parseStrict8,
     ``step_parse0, ``step_parse1, ``step_parse2, ``step_parse3, ``step_parse4, ``step_parse5,
     ``step_parse6, ``step_parse7, ``step_parse8, ``step_parse9,
     ``step_unpack1, ``step_unpack2, ``step_unpack3, ``step_unpack4, ``step_unpack5,
     ``step_unpack6, ``step_unpack7, ``step_unpack8,
     ``step_storeU8, ``step_storeU16, ``step_storeU32, ``step_storeU64,
     ``step_rawStoreU8, ``step_rawStoreU16, ``step_rawStoreU32, ``step_rawStoreU64,
     ``step_storePubkeyAt, ``step_addU64At, ``step_addU64AtErr, ``step_subU64AtErr,
     ``step_pubkeyCopy, ``step_zeroWords, ``step_stackAlloc, ``step_log64,
     ``cpiWriteback, ``step_sysInvokeSignedC, ``step_sysGetClock,
     ``step_sysLogComputeUnits, ``step_setField, ``step_bind, ``step_terminal, ``step_final]
  pure ()

/-! #### v3: state fields, pointwise memory, raw readback and `WritesWithin` over a 12-store chain -/

/-- Twelve stores and a `pubkeyCopy`, like a PDA-seed writer. -/
private def storeChain (p src : Ptr) : SolanaM Unit := do
  storeU64 p 0 1
  storeU64 p 8 2
  storeU8 p 16 3
  storeU16 p 18 4
  storeU32 p 20 5
  storeU64 p 24 6
  pubkeyCopy (p + 32) src
  storeU64 p 64 7
  storeU64 p 72 8
  storeU64 p 80 9
  storeU64 p 88 10
  storeU64 p 96 11

/-- 1. Every non-memory field survives the chain (`stackSp` in both directions). -/
private theorem storeChain_fields (p src : Ptr) (s s' : SvmState)
    (h : storeChain p src s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s.stackSp = s'.stackSp ∧ s'.slot = s.slot ∧ s'.logs = s.logs ∧
      s'.cpiTrace = s.cpiTrace ∧ s'.rent = s.rent ∧ s.callerProgramId = s'.callerProgramId ∧
      s'.returnData = s.returnData ∧ s'.cpiHandler = s.cpiHandler := by
  unfold storeChain at h
  svm_symexec h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> svm_frame_close

/-- 2. Pointwise equality outside every written span, in both directions. -/
private theorem storeChain_points (p src : Ptr) (s s' : SvmState) (hv : SpanValid p 128)
    (x : Ptr) (hx : x.toNat < p.toNat ∨ p.toNat + 128 ≤ x.toNat)
    (hlo : s.stackSp.toNat ≤ x.toNat) (h : storeChain p src s = .ok () s') :
    s'.mem x = s.mem x ∧ s.mem x = s'.mem x := by
  unfold storeChain at h
  svm_symexec h
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have : ¬ inSpan p 128 x := by unfold inSpan; omega
  refine ⟨?_, ?_⟩ <;> svm_frame_close

/-- 3. Raw words and the copied key read back across the later disjoint writes. -/
private theorem storeChain_readback (p src : Ptr) (s s' : SvmState) (hv : SpanValid p 128)
    (hsv : SpanValid src 32) (hd : spansDisjoint p 128 src 32) (hr : MathSpecs.StackRoom s 0)
    (h : storeChain p src s = .ok () s') :
    s'.readU64 (p + 0) = 1 ∧ s'.readU64 (p + 8) = 2 ∧ s'.readU8 (p + 16) = 3 ∧
      s'.readU16 (p + 18) = 4 ∧ s'.readU32 (p + 20) = 5 ∧ 6 = s'.readU64 (p + 24) ∧
      readPubkey s' (p + 32) = readPubkey s src ∧ s'.readU64 (p + 96) = 11 ∧
      s'.readI64 (p + 64) = (7 : UInt64).toInt64 := by
  unfold storeChain at h
  svm_symexec h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> svm_frame_close

/-- 3b. Signed readback and a `writePubkey` key survive disjoint writes, a later overlap is refused. -/
private theorem signed_readback {s₀ s₁ s₂ s₃ : SvmState} {base : Ptr} {v : Int64} {k : Pubkey}
    (hv : SpanValid base 128) (h₁ : s₁ = s₀.writeU64 (base + 8) v.toUInt64)
    (h₂ : s₂ = writePubkey s₁ (base + 32) k) (h₃ : s₃ = s₂.writeU64 (base + 96) 7) :
    s₃.readI64 (base + 8) = v ∧ readPubkey s₃ (base + 32) = k := by
  refine ⟨?_, ?_⟩ <;> svm_frame_close

private theorem overlap_refused {s₀ s₁ s₂ : SvmState} {base : Ptr}
    (h₁ : s₁ = s₀.writeU64 (base + 8) 1) (h₂ : s₂ = s₁.writeU64 (base + 12) 7) :
    s₂.stackSp = s₀.stackSp := by
  fail_if_success (have : s₂.readU64 (base + 8) = 1 := by svm_frame_close)
  fail_if_success (have : s₂.mem (base + 8) = s₀.mem (base + 8) := by svm_frame_close)
  svm_frame_close

/-- 4. `WritesWithin P` for a predicate known only through `hP`, over the whole chain. -/
private theorem storeChain_writes (p src : Ptr) (P : Ptr → Prop) (hv : SpanValid p 128)
    (hP : ∀ y, inSpan p 128 y → P y) : WritesWithin P (storeChain p src) := by
  unfold storeChain
  svm_frame_close

private theorem branch_writes (p : Ptr) (b : Bool) (P : Ptr → Prop) (hv : SpanValid p 64)
    (hP : ∀ y, inSpan p 64 y → P y) :
    WritesWithin P (do (if b then storeU8 p 0 1 else storeU16 p 2 3); storeU64 p 8 4) := by
  svm_frame_close

/-- 4b. The state-relation form, with a footprint only known through `hP`. -/
private theorem chain_below {s₀ s₁ s₂ : SvmState} {base : Ptr} (P : Ptr → Prop)
    (hv : SpanValid base 64) (hr : MathSpecs.StackRoom s₀ 0) (hP : ∀ y, inSpan base 64 y → P y)
    (h₁ : SymFrame (WSpan (base + 0) 8) s₀ s₁) (h₂ : s₂ = s₁.writeU64 (base + 16) 5) :
    MemStackOr s₀ s₂ P ∧ MemBelowSpOr s₀ s₂ P := by
  refine ⟨?_, ?_⟩ <;> svm_frame_close

end SelfTest

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.SymExec."

end LeanSVM.Verify.SymExec

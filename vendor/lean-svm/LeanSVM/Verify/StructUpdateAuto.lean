import LeanSVM.Verify.SymExec
import LeanSVM.Verify.HandlerFootprint

namespace LeanSVM.Verify.StructUpdateAuto

open SymExec WireAuto.CpiBufAuto

/-! Kernel-checked readback and preservation for symbolic chains of account writes. -/

/-- Signed stores use the same little-endian bytes as unsigned stores. -/
@[inline] def storeI64 (base off : Ptr) (v : Int64) : SolanaM Unit :=
  storeU64 base off v.toUInt64

/-- Clear exactly `len` bytes through the runtime's byte-fill syscall. -/
@[inline] def zeroBytes (dst len : Ptr) : SolanaM Unit :=
  memset dst 0 len

/-- The successful behavior of a store, parameterized by its reader and byte width. -/
structure FieldUpdate {β : Type} (read : SvmState → Ptr → β) (width : Ptr) where
  store : Ptr → Ptr → β → SolanaM Unit
  writes : ∀ p o v, (p + o).toNat + width.toNat ≤ 2 ^ 64 →
    WritesWithin (inSpan (p + o) width) (store p o v)
  readback : ∀ p o v {s t}, (p + o).toNat + width.toNat ≤ 2 ^ 64 →
    store p o v s = .ok () t → read t (p + o) = v

/-- A codec projection backed by a reader at a fixed byte offset. -/
structure StructLens {α β : Type} (c : TypedStructCodec α) (read : SvmState → Ptr → β) where
  get : α → β
  off : Ptr
  get_read : ∀ s p, get (c.read s p) = read s (p + off)

theorem StructLens.after_store {α β : Type} {c : TypedStructCodec α} {read : SvmState → Ptr → β}
    {width p : Ptr} {v : β} {s t : SvmState}
    (lens : StructLens c read) (update : FieldUpdate read width)
    (hv : SpanValid p c.size) (fit : lens.off.toNat + width.toNat ≤ c.size.toNat)
    (h : update.store p lens.off v s = .ok () t) :
    lens.get (c.read t p) = v ∧ memEqOutside t.mem s.mem (inSpan p c.size) :=
  ⟨(lens.get_read t p).trans (update.readback p lens.off v (hv.field_noWrap fit).2.1 h),
    memEqOutside_weaken (update.writes p lens.off v (hv.field_noWrap fit).2.1 s () t h)
      (fun _ => hv.inSpan_sub fit)⟩

theorem codec_preserved {α β : Type} (c : TypedStructCodec α) {p : Ptr} {s t : SvmState}
    {R : Ptr → Prop} {op : SolanaM β} {v : β}
    (hv : SpanValid p c.size) (ha : Avoids p c.size R)
    (hw : WritesWithin R op) (h : op s = .ok v t) : c.read t p = c.read s p :=
  c.read_local hv (unch_fwd (hw s v t h) ha)

theorem StructLens.preserved {α β : Type} {c : TypedStructCodec α} {read : SvmState → Ptr → β}
    (lens : StructLens c read) {width p : Ptr} {s t : SvmState} {R : Ptr → Prop}
    (localRead : ∀ {s t p}, p.toNat + width.toNat ≤ 2 ^ 64 →
      AccMemUnchanged s t p width → read t p = read s p)
    (hv : SpanValid p c.size) (fit : lens.off.toNat + width.toNat ≤ c.size.toNat)
    (h : memEqOutside t.mem s.mem R) (ha : Avoids (p + lens.off) width R) :
    lens.get (c.read t p) = lens.get (c.read s p) :=
  (lens.get_read t p).trans ((localRead (hv.field_noWrap fit).2.1 (unch_fwd h ha)).trans
    (lens.get_read s p).symm)

namespace FieldUpdate

def u8 : FieldUpdate SvmState.readU8 1 where
  store := storeU8
  writes p o v _ := WritesWithin.storeU8 p o v
  readback p o v {s t} _ h := (readU8_of_written ((storeU8_ok_iff p o v () s t).mp h))
    (fun _ _ => rfl)

def u16 : FieldUpdate SvmState.readU16 2 where
  store := storeU16
  writes := WritesWithin.storeU16
  readback p o v {s t} hw h := readU16_of_written ((storeU16_ok_iff p o v () s t).mp h) hw
    (fun _ _ => rfl)

def u32 : FieldUpdate SvmState.readU32 4 where
  store := storeU32
  writes := WritesWithin.storeU32
  readback p o v {s t} hw h := readU32_of_written ((storeU32_ok_iff p o v () s t).mp h) hw
    (fun _ _ => rfl)

def u64 : FieldUpdate SvmState.readU64 8 where
  store := storeU64
  writes := WritesWithin.storeU64
  readback p o v {s t} hw h := readU64_of_written ((storeU64_ok_iff p o v () s t).mp h) hw
    (fun _ _ => rfl)

def i64 : FieldUpdate SvmState.readI64 8 where
  store := storeI64
  writes p o v hw := WritesWithin.storeU64 p o v.toUInt64 hw
  readback p o v {s t} _ h := by
    have eq := (storeU64_ok_iff p o v.toUInt64 () s t).mp h
    rw [eq, SvmState.readI64, SvmState.readU64_writeU64_same, Int64.toInt64_toUInt64]

def pubkey : FieldUpdate readPubkey 32 where
  store := storePubkeyAt
  writes _ _ _ hw := storePubkeyAt_writesWithin_span hw
  readback p o v {s t} hw h :=
    readPubkey_of_written ((storePubkeyAt_ok_iff p o v s t).mp h) hw (fun _ _ => rfl)

end FieldUpdate

@[svm_symexec_rule] theorem storeI64_step {p o : Ptr} {v : Int64} {s t : SvmState}
    (h : storeI64 p o v s = .ok () t) :
    t = s.writeU64 (p + o) v.toUInt64 ∧ SymFrame (WSpan (p + o) 8) s t :=
  ⟨(storeU64_ok_iff p o v.toUInt64 () s t).mp h, SymFrame.of_storeU64 h⟩

private theorem avoidOr {p w : Ptr} {A B : Ptr → Prop}
    (a : Avoids p w A) (b : Avoids p w B) : Avoids p w (fun x => A x ∨ B x) :=
  Avoids.or a b

private theorem avoidBelow {p w : Ptr} {n : Nat} (h : n ≤ p.toNat) :
    Avoids p w (fun x => x.toNat < n) :=
  fun _ hx hn => Nat.not_lt_of_ge (Nat.le_trans h hx.1) hn

private theorem fieldAvoids {p sz o w o' w' : Ptr}
    (hv : SpanValid p sz) (h : o.toNat + w.toNat ≤ sz.toNat) (h' : o'.toNat + w'.toNat ≤ sz.toNat)
    (hd : FieldSpan.disjoint ⟨o, w⟩ ⟨o', w'⟩ = true) :
    Avoids (p + o) w (inSpan (p + o') w') :=
  fun _ hx => hv.field_disj h h' hd hx

private theorem spanAvoids {p w q z : Ptr} (h : spansDisjoint p w q z) :
    Avoids p w (inSpan q z) :=
  fun _ hx => not_inSpan_of_spansDisjoint h.symm hx

private theorem wrapAvoids {p w q : Ptr} {n : Nat} (h : q.toNat + n ≤ 2 ^ 64)
    (avoid : ∀ x, inSpan p w x → ¬ inSpanNat q n x) : Avoids p w (WSpan q n) :=
  fun x hx hw => avoid x hx ((WSpan.iff_inSpanNat h).mp hw)

private theorem spanAvoids_of_sub {p w q z p' w' q' z' : Ptr}
    (h : spansDisjoint p' w' q' z')
    (a : ∀ x, inSpan p w x → inSpan p' w' x)
    (b : ∀ x, inSpan q z x → inSpan q' z' x) : Avoids p w (inSpan q z) :=
  fun x hx hy => spanAvoids h x (a x hx) (b x hy)

private theorem spanSub {p off w z : Ptr} (hv : SpanValid p z) (fit : off.toNat + w.toNat ≤ z.toNat) :
    ∀ x, inSpan (p + off) w x → inSpan p z x :=
  fun _ => hv.inSpan_sub fit

private theorem spanMono {p w z : Ptr} (fit : w.toNat ≤ z.toNat) :
    ∀ x, inSpan p w x → inSpan p z x :=
  fun _ hx => ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left fit _)⟩

private theorem range_mem {s t : SvmState} {p w : Ptr} (h : AccMemUnchanged s t p w) :
    memEqOutside t.mem s.mem (fun x => ¬ inSpan p w x) :=
  fun x hx => (h x (Classical.not_not.mp hx)).symm

private theorem avoid_complement {p w q z : Ptr} (sub : ∀ x, inSpan p w x → inSpan q z x) :
    Avoids p w (fun x => ¬ inSpan q z x) :=
  fun x hx hn => hn (sub x hx)

private theorem spanNoWrap {p w z : Ptr} (hv : SpanValid p z) (fit : w.toNat ≤ z.toNat) :
    p.toNat + w.toNat ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left fit _) hv.2)

private theorem fieldNoWrap {p o w sz : Ptr} (hv : SpanValid p sz)
    (fit : o.toNat + w.toNat ≤ sz.toNat) : (p + o).toNat + w.toNat ≤ 2 ^ 64 :=
  (hv.field_noWrap fit).2.1

private theorem fieldAbove {p o w sz : Ptr} (hv : SpanValid p sz)
    (fit : o.toNat + w.toNat ≤ sz.toNat) : STACK_MEM_HI.toNat ≤ (p + o).toNat :=
  (hv.field_noWrap fit).2.2

private theorem spanAbove {p sz : Ptr} (hv : SpanValid p sz) : STACK_MEM_HI.toNat ≤ p.toNat :=
  hv.1

private theorem avoidNone (p w : Ptr) : Avoids p w (fun _ => False) := fun _ _ h => h

private theorem readI64_of_unch {s t : SvmState} {p : Ptr}
    (hnw : p.toNat + 8 ≤ 2 ^ 64) (h : AccMemUnchanged s t p 8) : t.readI64 p = s.readI64 p :=
  (readI64_eq_of_memEqRange hnw h).symm

private theorem readI64_of_written {s t : SvmState} {p : Ptr} {v : UInt64}
    (h : t = s.writeU64 p v) : t.readI64 p = v.toInt64 := by
  rw [h, SvmState.readI64, SvmState.readU64_writeU64_same]

private theorem readU8_of_eq_write {s t : SvmState} {p : Ptr} {v : UInt8}
    (h : t = s.writeU8 p v) : t.readU8 p = v := h ▸ readU8_writeU8_same s p v

private theorem readU16_of_eq_write {s t : SvmState} {p : Ptr} {v : UInt16}
    (h : t = s.writeU16 p v) : t.readU16 p = v := h ▸ readU16_writeU16_same s p v

private theorem readU32_of_eq_write {s t : SvmState} {p : Ptr} {v : UInt32}
    (h : t = s.writeU32 p v) : t.readU32 p = v := h ▸ readU32_writeU32_same s p v

private theorem readU64_of_eq_write {s t : SvmState} {p v : Ptr}
    (h : t = s.writeU64 p v) : t.readU64 p = v := h ▸ SvmState.readU64_writeU64_same s p v

private theorem readPubkey_of_eq_write {s t : SvmState} {p : Ptr} {v : Pubkey}
    (h : t = writePubkey s p v) (hnw : p.toNat + 32 ≤ 2 ^ 64) : readPubkey t p = v :=
  h ▸ readPubkey_writePubkey_same s p v hnw


/-- Effect of a byte operation. The write footprint is always wrap-aware.
    The byte readback is available when the operation's address bounds hold. -/
structure ByteEffect (dst len : Ptr) (s t : SvmState) (bounds : Prop) (bytes : Nat → UInt8) : Prop where
  mem : memEqOutside t.mem s.mem (WSpan dst len.toNat)
  stack : t.stackSp = s.stackSp
  slot : t.slot = s.slot
  byte : bounds → ∀ i, i < len.toNat → t.mem (dst + UInt64.ofNat i) = bytes i

theorem ByteEffect.frame {dst len : Ptr} {s t : SvmState} {bounds : Prop} {bytes : Nat → UInt8}
    (h : ByteEffect dst len s t bounds bytes) : SymFrame (WSpan dst len.toNat) s t :=
  ⟨fun x hx => h.mem x (fun hw => hx (Or.inr hw)), Nat.le_of_eq (congrArg UInt64.toNat h.stack), h.slot⟩

private def byteLoop (dst len : Ptr) (byte : SvmState → Nat → UInt8) :
    Nat → SvmState → SvmState
  | 0, s => s
  | i + 1, s =>
    let off := len.toNat - (i + 1)
    byteLoop dst len byte i (s.writeU8 (dst + UInt64.ofNat off) (byte s off))

private theorem ofNat_exact {i : Nat} (h : i < 2 ^ 64) : (UInt64.ofNat i).toNat = i := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem loop_frame (dst len : Ptr) (byte : SvmState → Nat → UInt8)
    (i : Nat) (s : SvmState) (hi : i ≤ len.toNat) :
    let t := byteLoop dst len byte i s
    memEqOutside t.mem s.mem (WSpan dst len.toNat) ∧ t.stackSp = s.stackSp ∧ t.slot = s.slot := by
  induction i generalizing s with
  | zero => exact ⟨fun _ _ => rfl, rfl, rfl⟩
  | succ i ih =>
    simp only [byteLoop]
    obtain ⟨hm, hs, ht⟩ := ih _ (by omega)
    refine ⟨fun x hx => (hm x hx).trans (mem_writeU8_ne _ _ _ _ ?_), hs, ht⟩
    intro he
    apply hx
    rw [he]
    apply WSpan.add_self
    have := len.toNat_lt
    rw [ofNat_exact (by omega)]
    omega

private theorem loop_bytes (dst len : Ptr) (byte : SvmState → Nat → UInt8)
    (i : Nat) (s start : SvmState) (hi : i ≤ len.toNat)
    (hnw : dst.toNat + len.toNat ≤ 2 ^ 64)
    (hf : memEqOutside s.mem start.mem (WSpan dst len.toNat))
    (hd : ∀ st, memEqOutside st.mem start.mem (WSpan dst len.toNat) →
      ∀ j, j < len.toNat → byte st j = byte start j)
    (hp : ∀ j, j < len.toNat - i → s.mem (dst + UInt64.ofNat j) = byte start j) :
    ∀ j, j < len.toNat → (byteLoop dst len byte i s).mem (dst + UInt64.ofNat j) = byte start j := by
  induction i generalizing s with
  | zero => exact hp
  | succ i ih =>
    let k := len.toNat - (i + 1)
    have hk : k < len.toNat := by omega
    simp only [byteLoop]
    apply ih _ (by omega)
    · intro x hx
      have hne : x ≠ dst + UInt64.ofNat k := by
        intro he
        apply hx
        rw [he]
        apply WSpan.add_self
        rw [ofNat_exact (Nat.lt_trans hk len.toNat_lt)]
        exact hk
      exact (mem_writeU8_ne _ _ _ _ hne).trans (hf x hx)
    · intro j hj
      by_cases he : j = k
      · subst j
        exact (mem_writeU8_same ..).trans (hd s hf k hk)
      · have hj' : j < k := by omega
        have hn : ∀ a, a < len.toNat → (dst + UInt64.ofNat a).toNat = dst.toNat + a := by
          intro a ha
          have hv : (UInt64.ofNat a).toNat = a := ofNat_exact (Nat.lt_trans ha len.toNat_lt)
          rw [u64_add_toNat_noWrap (by
            rw [hv]
            omega), hv]
        have hne : dst + UInt64.ofNat j ≠ dst + UInt64.ofNat k := by
          intro eq
          apply he
          have eq := congrArg UInt64.toNat eq
          rw [hn j (by omega), hn k hk] at eq
          omega
        exact (mem_writeU8_ne _ _ _ _ hne).trans (hp j hj')

private theorem memset_loop (dst val len : Ptr) (i : Nat) (s : SvmState) :
    sysMemset.loop dst val len i s = byteLoop dst len (fun _ _ => val.toUInt8) i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih _

private theorem memcpy_loop (dst src len : Ptr) (i : Nat) (s : SvmState) :
    sysMemcpy.loop dst src len i s =
      byteLoop dst len (fun st j => st.readU8 (src + UInt64.ofNat j)) i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih _

@[svm_symexec_rule] theorem sysMemset_step {dst val len : Ptr} {s t : SvmState}
    (h : sysMemset dst val len s = .ok () t) :
    ByteEffect dst len s t (dst.toNat + len.toNat ≤ 2 ^ 64) (fun _ => val.toUInt8) := by
  unfold sysMemset at h
  rw [memset_loop] at h
  cases h
  obtain ⟨hm, hs, ht⟩ := loop_frame dst len (fun _ _ => val.toUInt8) len.toNat s (Nat.le_refl _)
  exact ⟨hm, hs, ht, fun hn =>
    loop_bytes _ _ _ _ _ _ (Nat.le_refl _) hn (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ hj => False.elim (by omega))⟩

@[svm_symexec_rule] theorem memset_step {dst val len : Ptr} {s t : SvmState}
    (h : memset dst val len s = .ok () t) :
    ByteEffect dst len s t (dst.toNat + len.toNat ≤ 2 ^ 64) (fun _ => val.toUInt8) :=
  sysMemset_step h

@[svm_symexec_rule] theorem zeroBytes_step {dst len : Ptr} {s t : SvmState}
    (h : zeroBytes dst len s = .ok () t) :
    ByteEffect dst len s t (dst.toNat + len.toNat ≤ 2 ^ 64) (fun _ => 0) :=
  sysMemset_step h

@[svm_symexec_rule] theorem sysMemcpy_step {dst src len : Ptr} {s t : SvmState}
    (h : sysMemcpy dst src len s = .ok () t) :
    ByteEffect dst len s t (dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64)
      (fun j => s.mem (src + UInt64.ofNat j)) := by
  unfold sysMemcpy at h
  split at h
  · cases h
  next guard =>
    rw [memcpy_loop] at h
    cases h
    obtain ⟨hm, hs, ht⟩ := loop_frame dst len (fun st j => st.readU8 (src + UInt64.ofNat j))
      len.toNat s (Nat.le_refl _)
    refine ⟨hm, hs, ht, fun hn => loop_bytes _ _ _ _ _ _ (Nat.le_refl _) hn.1 (fun _ _ => rfl)
      (fun st hf j hj => ?_) (fun _ hj => False.elim (by omega))⟩
    have hne : len ≠ 0 := fun e => by
      rw [e] at hj
      exact Nat.not_lt_zero _ hj
    have hd : spansDisjoint dst len src len := by
      unfold spansDisjoint
      have g : src.toNat < dst.toNat + len.toNat → src.toNat + len.toNat ≤ dst.toNat := by
        simpa [bne_iff_ne, hne, Bool.not_eq_true'] using guard
      omega
    have hj' : (UInt64.ofNat j).toNat = j := ofNat_exact (Nat.lt_trans hj len.toNat_lt)
    have haddr : (src + UInt64.ofNat j).toNat = src.toNat + j := by
      rw [u64_add_toNat_noWrap (by
        rw [hj']
        omega), hj']
    exact hf _ fun hw => not_inSpan_of_spansDisjoint hd (by
      unfold inSpan
      omega) ((WSpan.iff_inSpan hn.1).mp hw)

@[svm_symexec_rule] theorem memcpy_step {dst src len : Ptr} {s t : SvmState}
    (h : memcpy dst src len s = .ok () t) :
    ByteEffect dst len s t (dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64)
      (fun j => s.mem (src + UInt64.ofNat j)) :=
  sysMemcpy_step h

theorem zeroBytes_writesWithin {dst len : Ptr} (hnw : dst.toNat + len.toNat ≤ 2 ^ 64) :
    WritesWithin (inSpan dst len) (zeroBytes dst len) :=
  fun _ u _ h x hx => by
    cases u
    exact (zeroBytes_step h).mem x (fun hw => hx ((WSpan.iff_inSpan hnw).mp hw))

theorem memcpy_writesWithin {dst src len : Ptr} (hnw : dst.toNat + len.toNat ≤ 2 ^ 64) :
    WritesWithin (inSpan dst len) (memcpy dst src len) :=
  fun _ u _ h x hx => by
    cases u
    exact (memcpy_step h).mem x (fun hw => hx ((WSpan.iff_inSpan hnw).mp hw))


private def WindowAgree (s t : SvmState) (p q : Ptr) (n : Nat) : Prop :=
  ∀ i, i < n → s.mem (p + UInt64.ofNat i) = t.mem (q + UInt64.ofNat i)

private theorem WindowAgree.shift {s t : SvmState} {p q : Ptr} {n off w : Nat}
    (h : WindowAgree s t p q n) (hf : off + w ≤ n) :
    WindowAgree s t (p + UInt64.ofNat off) (q + UInt64.ofNat off) w := by
  intro i hi
  simpa only [UInt64.ofNat_add, u64_add_assoc] using h (off + i) (by omega)

private theorem readU8_of_window {s t : SvmState} {p q : Ptr} (h : WindowAgree s t p q 1) :
    s.readU8 p = t.readU8 q := by
  have h0 : s.mem (p + 0) = t.mem (q + 0) := h 0 (by decide)
  simpa only [UInt64.add_zero, SvmState.readU8] using h0

private theorem readU16_of_window {s t : SvmState} {p q : Ptr} (h : WindowAgree s t p q 2) :
    s.readU16 p = t.readU16 q := by
  have h0 := h 0 (by decide)
  change s.mem (p + 0) = t.mem (q + 0) at h0
  rw [UInt64.add_zero, UInt64.add_zero] at h0
  have h1 : s.mem (p + 1) = t.mem (q + 1) := h 1 (by decide)
  unfold SvmState.readU16
  rw [h0, h1]

private theorem readU32_of_window {s t : SvmState} {p q : Ptr} (h : WindowAgree s t p q 4) :
    s.readU32 p = t.readU32 q := by
  have h0 := h 0 (by decide)
  change s.mem (p + 0) = t.mem (q + 0) at h0
  rw [UInt64.add_zero, UInt64.add_zero] at h0
  have h1 : s.mem (p + 1) = t.mem (q + 1) := h 1 (by decide)
  have h2 : s.mem (p + 2) = t.mem (q + 2) := h 2 (by decide)
  have h3 : s.mem (p + 3) = t.mem (q + 3) := h 3 (by decide)
  unfold SvmState.readU32
  rw [h0, h1, h2, h3]

private theorem readU64_of_window {s t : SvmState} {p q : Ptr} (h : WindowAgree s t p q 8) :
    s.readU64 p = t.readU64 q := by
  have h0 : WindowAgree s t p q 4 := fun i hi => h i (by omega)
  have h4 : WindowAgree s t (p + 4) (q + 4) 4 := h.shift (off := 4) (by decide)
  unfold SvmState.readU64
  rw [readU32_of_window h0, readU32_of_window h4]

private theorem readI64_of_window {s t : SvmState} {p q : Ptr} (h : WindowAgree s t p q 8) :
    s.readI64 p = t.readI64 q :=
  congrArg UInt64.toInt64 (readU64_of_window h)

private theorem readPubkey_of_window {s t : SvmState} {p q : Ptr} (h : WindowAgree s t p q 32) :
    readPubkey s p = readPubkey t q := by
  have h0 : WindowAgree s t p q 8 := fun i hi => h i (by omega)
  have h8 : WindowAgree s t (p + 8) (q + 8) 8 := h.shift (off := 8) (by decide)
  have h16 : WindowAgree s t (p + 16) (q + 16) 8 := h.shift (off := 16) (by decide)
  have h24 : WindowAgree s t (p + 24) (q + 24) 8 := h.shift (off := 24) (by decide)
  unfold readPubkey
  rw [readU64_of_window h0, readU64_of_window h8, readU64_of_window h16, readU64_of_window h24]

private theorem copied_window {s t : SvmState} {p dst src len : Ptr} {off w : Nat} {bounds : Prop}
    (h : ByteEffect dst len s t bounds (fun i => s.mem (src + UInt64.ofNat i)))
    (hn : bounds) (ha : p = dst + UInt64.ofNat off) (hf : off + w ≤ len.toNat) :
    WindowAgree t s p (src + UInt64.ofNat off) w := by
  intro i hi
  rw [ha]
  simpa only [UInt64.ofNat_add, u64_add_assoc] using h.byte hn (off + i) (by omega)

private def fillState (v : UInt8) : SvmState := { SvmState.empty with mem := fun _ => v }

private theorem filled_window {s t : SvmState} {p dst len : Ptr} {off w : Nat}
    {bounds : Prop} {v : UInt8}
    (h : ByteEffect dst len s t bounds (fun _ => v)) (hn : bounds)
    (ha : p = dst + UInt64.ofNat off) (hf : off + w ≤ len.toNat) : WindowAgree t (fillState v) p 0 w := by
  intro i hi
  rw [ha]
  simpa only [fillState, UInt64.ofNat_add, u64_add_assoc] using h.byte hn (off + i) (by omega)

section Tactics

open Lean Meta Elab Tactic

private def call (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args
private def toNat (e : Expr) : Expr := call ``UInt64.toNat #[e]
private def plus (a b : Expr) : Expr := call ``Nat.add #[a, b]
private def ptr (n : Nat) : MetaM Expr := mkNumeral (mkConst ``UInt64) n

private def same (a b : Expr) : MetaM Bool :=
  if a == b then pure true else withReducible (isDefEq a b)

private def side (ty : Expr) (solve : MVarId → TacticM Bool := Engine.closeSide) :
    TacticM (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  if ← solve g.mvarId! then return some (← instantiateMVars g)
  return none

private def closedProof (ty : Expr) : MetaM (Option Expr) := do
  if ty.hasFVar || ty.hasExprMVar then return none
  try
    if ← withDefault (isDefEq (← mkDecide ty) (mkConst ``Bool.true)) then
      return some (← mkDecideProof ty)
    return none
  catch _ => return none

private structure LayoutSpan where
  base : Expr
  size : Expr
  width : Expr
  offset? : Option Expr
  valid : Expr
  fits : Expr

private structure Context where
  edges : Array FrameClose.Edge
  valid : Array (Expr × Expr × Expr)
  disjoint : Array (Expr × Expr × Expr × Expr × Expr)
  preReads : Array Expr
  bulk : Array Expr
  rewrites : Array Expr := #[]
  /-- Successful runs `op s = .ok v t` as `(op, s, t, proof)`. -/
  runs : Array (Expr × Expr × Expr × Expr) := #[]

private def addParts (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HAdd.hAdd 6 then some (e.getArg! 4, e.getArg! 5) else none

private def isReader (e : Expr) : Bool :=
  e.isAppOfArity ``TypedStructCodec.read 4 ||
    (e.getAppNumArgs == 2 && (e.getAppFn.constName?.any fun
      | .str _ "read" => true
      | _ => false))

private def runtimeByteRules : Std.HashMap Name Name := .ofList [
  (``memcpy, ``memcpy_step), (``sysMemcpy, ``sysMemcpy_step), (``memset, ``memset_step),
  (``sysMemset, ``sysMemset_step), (``zeroBytes, ``zeroBytes_step)]

private def addBulk (ctx : Context) (h ty : Expr) : MetaM Context := do
  let a := ty.getAppArgs
  let e : FrameClose.Edge := {
    src := a[2]!, dst := a[3]!, region := call ``WSpan #[a[0]!, toNat a[1]!]
    mem := ← mkAppM ``ByteEffect.mem #[h], frame? := some (← mkAppM ``ByteEffect.frame #[h]) }
  return { ctx with edges := ctx.edges.push e, bulk := ctx.bulk.push h }

private def run? (ty : Expr) : Option (Expr × Expr × Expr × Expr) := do
  let (_, lhs, rhs) ← ty.eq?
  guard (rhs.isAppOfArity ``SvmStep.ok 3 && lhs.isApp)
  return (lhs.appFn!, lhs.appArg!, rhs.getArg! 1, rhs.getArg! 2)

private theorem writesWithin_mem {α : Type} {R : Ptr → Prop} {m : SolanaM α} {s t : SvmState} {v : α}
    (w : WritesWithin R m) (h : m s = .ok v t) : memEqOutside t.mem s.mem R :=
  w s v t h

private def offsetValue (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar then return none
  let n ← whnfD (toNat e)
  return n.rawNatLit? <|> n.nat?

/-- `zeroWords b 0 n` over a whole `SpanValid b z` span with `8 * n = z`: a frame on `inSpan b z`. -/
private def zeroSpanEdge (ctx : Context) (op s t h : Expr) : MetaM (Option FrameClose.Edge) := do
  unless op.isAppOfArity ``CPI.zeroWords 3 do return none
  unless (← offsetValue (op.getArg! 1)) == some 0 do return none
  let some n ← offsetValue (op.getArg! 2) | return none
  for (b, z, hv) in ctx.valid do
    unless (← same b (op.getArg! 0)) && (← offsetValue z) == some (8 * n) do continue
    let c ← mkConstWithFreshMVarLevels ``zeroWords_span
    let (args, _, _) ← forallMetaTelescope (← inferType c)
    unless args.size == 7 do return none
    for (m, v) in args.zip #[b, z, s, t, hv] do m.mvarId!.assign v
    args[5]!.mvarId!.assign (← mkDecideProof (← instantiateMVars (← inferType args[5]!)))
    -- the word count equals `z >>> 3` by evaluation; the kernel checks it
    args[6]!.mvarId!.assign (← mkExpectedTypeHint h (← instantiateMVars (← inferType args[6]!)))
    let pf ← instantiateMVars (mkAppN c args)
    let mem ← mkAppM ``And.left #[← mkAppM ``And.right #[pf]]
    return some { src := s, dst := t, region := mkApp2 (mkConst ``inSpan) b z, mem }
  return none

private def getContext : MetaM Context := do
  let mut ctx : Context := ⟨← FrameClose.collectEdges, #[], #[], #[], #[], #[], #[]⟩
  let mut runs := #[]
  let mut footprints := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let mut ty ← instantiateMVars d.type
    let mut proof := d.toExpr
    if let some (carrier, lhs, rhs) := ty.eq? then
      if (carrier.isConstOf ``SvmState && lhs.isApp && rhs.isFVar) ||
          (lhs.isAppOfArity ``SvmStep.ok 3 && rhs.isApp && !rhs.isAppOf ``SvmStep.ok) then
        proof ← mkEqSymm proof
        ty ← inferType proof
        if let some e ← FrameClose.edgeOf? proof ty then
          ctx := { ctx with edges := ctx.edges.push e }
    if ty.isAppOfArity ``SpanValid 2 then
      ctx := { ctx with valid := ctx.valid.push (ty.getArg! 0, ty.getArg! 1, proof) }
    if ty.isAppOfArity ``spansDisjoint 4 then
      let a := ty.getAppArgs
      ctx := { ctx with disjoint := ctx.disjoint.push (a[0]!, a[1]!, a[2]!, a[3]!, proof) }
    if ty.isAppOfArity ``ByteEffect 6 then
      ctx ← addBulk ctx proof ty
    if ty.isAppOfArity ``AccMemUnchanged 4 then
      let a := ty.getAppArgs
      let e : FrameClose.Edge := {
        src := a[0]!, dst := a[1]!, mem := ← mkAppM ``range_mem #[proof]
        region := mkLambda `x .default (mkConst ``UInt64)
          (call ``Not #[call ``inSpan #[a[2]!, a[3]!, .bvar 0]]) }
      ctx := { ctx with edges := ctx.edges.push e }
    if ty.isAppOfArity ``WritesWithin 3 then footprints := footprints.push (ty, proof)
    if let some (op, s, v, t) := run? ty then
      runs := runs.push (op, s, t, proof)
      if let some head := op.getAppFn.constName? then
        if ← same v (mkConst ``Unit.unit) then
          if let some rule := runtimeByteRules[head]? then
            let h ← mkAppM rule #[proof]
            ctx ← addBulk ctx h (← inferType h)
          else if head == ``storeI64 then
            let h ← mkAppM ``And.left #[← mkAppM ``storeI64_step #[proof]]
            if let some e ← FrameClose.edgeOf? h (← inferType h) then
              ctx := { ctx with edges := ctx.edges.push e }
          else if head == ``pubkeyCopy then
            let h ← mkAppM ``SymFrame.of_pubkeyCopy #[proof]
            if let some e ← FrameClose.edgeOf? h (← inferType h) then
              let duplicate := ctx.edges.any fun old =>
                old.src == e.src && old.dst == e.dst && old.region == e.region
              unless duplicate do
                ctx := { ctx with edges := ctx.edges.push e }
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isFVar && isReader lhs then
        ctx := { ctx with preReads := ctx.preReads.push proof }
      else if lhs.isFVar && isReader rhs then
        ctx := { ctx with preReads := ctx.preReads.push (← mkEqSymm proof) }
  for (ty, w) in footprints do
    for (op, s, t, h) in runs do
      if ← same (ty.getArg! 2) op then
        let e : FrameClose.Edge := {
          src := s, dst := t, region := ty.getArg! 1, mem := ← mkAppM ``writesWithin_mem #[w, h] }
        ctx := { ctx with edges := ctx.edges.push e }
  for (op, s, t, h) in runs do
    if let some e ← zeroSpanEdge ctx op s t h then
      ctx := { ctx with edges := ctx.edges.push e }
  let w32 ← ptr 32
  for (op, s, t, h) in runs do
    unless op.isAppOfArity ``pubkeyCopy 2 do continue
    let dst := op.getArg! 0
    let src := op.getArg! 1
    let mut disj? := none
    for (a, b, c, d, pf) in ctx.disjoint do
      let okAB ← same dst a
      let okCD ← same src c
      let okB ← withDefault (isDefEq b w32)
      let okD ← withDefault (isDefEq d w32)
      if okAB && okCD && okB && okD then
        disj? := some pf
        break
    let some disj := disj? | continue
    let mut dstNW? := none
    let mut srcNW? := none
    for (base, size, hv) in ctx.valid do
      let ok32 ← withDefault (isDefEq size w32)
      unless ok32 do continue
      if dstNW?.isNone && (← same dst base) then
        dstNW? := some (← mkAppM ``Nat.le_of_lt #[← mkAppM ``And.right #[hv]])
      if srcNW?.isNone && (← same src base) then
        srcNW? := some (← mkAppM ``Nat.le_of_lt #[← mkAppM ``And.right #[hv]])
    let some dstNW := dstNW? | continue
    let some srcNW := srcNW? | continue
    let iff ← mkAppM ``pubkeyCopy_ok_iff #[dst, src, s, t, disj, dstNW, srcNW]
    let eq ← mkAppM ``Iff.mp #[iff, h]
    if let some e ← FrameClose.edgeOf? eq (← inferType eq) then
      ctx := { ctx with edges := ctx.edges.push e }
  return { ctx with runs }

private def layoutSpan (ctx : Context) (p w : Expr) : MetaM (Option LayoutSpan) := do
  for (base, size, valid) in ctx.valid do
    let mut o := none
    if !(← same p base) then
      let some (b, offset) := addParts p | continue
      unless ← same b base do continue
      o := some offset
    let len := o.elim (toNat w) fun offset => plus (toNat offset) (toNat w)
    let some fits ← closedProof (← mkAppM ``LE.le #[len, toNat size]) | continue
    return some ⟨base, size, w, o, valid, fits⟩
  return none

private def LayoutSpan.noWrap (s : LayoutSpan) : MetaM Expr :=
  mkAppM (if s.offset?.isSome then ``fieldNoWrap else ``spanNoWrap) #[s.valid, s.fits]

private def LayoutSpan.above (s : LayoutSpan) : MetaM Expr :=
  if s.offset?.isSome then mkAppM ``fieldAbove #[s.valid, s.fits]
  else mkAppM ``spanAbove #[s.valid]

private def LayoutSpan.subset (s : LayoutSpan) : MetaM Expr :=
  if s.offset?.isSome then mkAppM ``spanSub #[s.valid, s.fits]
  else mkAppOptM ``spanMono #[s.base, s.width, s.size, s.fits]

private def noWrap (ctx : Context) (p w : Expr) : TacticM (Option Expr) := do
  if let some s ← layoutSpan ctx p w then return some (← s.noWrap)
  let ty ← mkAppM ``LE.le #[plus (toNat p) (toNat w), mkNatLit (2 ^ 64)]
  if let some h ← closedProof ty then return some h
  side ty

private def findDisjoint (ctx : Context) (p w q z : Expr) : MetaM (Option Expr) := do
  for (a, b, c, d, pf) in ctx.disjoint do
    if (← same a p) && (← same c q) && (← same b w) && (← same d z) then return some pf
    if (← same c p) && (← same a q) && (← same d w) && (← same b z) then
      return some (← mkAppM ``spansDisjoint_symm #[pf])
  return none

private def avoidSpan (ctx : Context) (p w q z : Expr) : MetaM (Option Expr) := do
  if let some h ← findDisjoint ctx p w q z then return some (← mkAppM ``spanAvoids #[h])
  let some a ← layoutSpan ctx p w | return none
  let some b ← layoutSpan ctx q z | return none
  if let (some o, some o') := (a.offset?, b.offset?) then
    if (← same a.base b.base) && (← same a.size b.size) then
      let f := call ``FieldSpan.mk #[o, w]
      let f' := call ``FieldSpan.mk #[o', z]
      if let some h ← closedProof (← mkEq (call ``FieldSpan.disjoint #[f, f']) (mkConst ``Bool.true)) then
        return some (← mkAppM ``fieldAvoids #[a.valid, a.fits, b.fits, h])
  if let some h ← findDisjoint ctx a.base a.size b.base b.size then
    return some (← mkAppM ``spanAvoids_of_sub #[h, ← a.subset, ← b.subset])
  return none

private def natWidth (n : Expr) : Expr :=
  if n.isAppOfArity ``UInt64.toNat 1 then n.appArg! else call ``UInt64.ofNat #[n]

/-- Common span cases use layout proofs directly. The graph closer handles other predicates. -/
private partial def fastAvoid (ctx : Context) (p w region : Expr) : MetaM (Option Expr) := do
  let body := if region.isLambda then region.bindingBody!.headBeta else mkApp region (.bvar 0)
  if body.isConstOf ``False then return some (call ``avoidNone #[p, w])
  if body.isAppOfArity ``Or 2 then
    let part (e : Expr) := mkLambda `x .default (mkConst ``UInt64) e
    let some a ← fastAvoid ctx p w (part (body.getArg! 0)) | return none
    let some b ← fastAvoid ctx p w (part (body.getArg! 1)) | return none
    return some (← mkAppM ``avoidOr #[a, b])
  if body.isAppOfArity ``LT.lt 4 && body.getArg! 2 == toNat (.bvar 0) then
    if ← same (body.getArg! 3) (toNat (mkConst ``STACK_MEM_HI)) then
      let some s ← layoutSpan ctx p w | return none
      return some (← mkAppOptM ``avoidBelow #[p, w, none, ← s.above])
  if body.isAppOfArity ``inSpan 3 && body.getArg! 2 == .bvar 0 then
    return ← avoidSpan ctx p w (body.getArg! 0) (body.getArg! 1)
  if body.isAppOfArity ``Not 1 && body.appArg!.isAppOfArity ``inSpan 3 then
    let a := body.appArg!.getAppArgs
    let some s ← layoutSpan ctx p w | return none
    if (← same s.base a[0]!) && (← same s.size a[1]!) then
      return some (← mkAppM ``avoid_complement #[← s.subset])
  if body.isAppOfArity ``WSpan 3 && body.getArg! 2 == .bvar 0 then
    let q := body.getArg! 0
    let n := body.getArg! 1
    let z := natWidth n
    let some a ← avoidSpan ctx p w q z | return none
    let some s ← layoutSpan ctx q z | return none
    return some (← mkAppOptM ``wrapAvoids #[p, w, q, n, ← s.noWrap, a])
  return none

private def preserves (ctx : Context) (p w : Expr) (e : FrameClose.Edge) (fwd : Bool) :
    TacticM (Option Expr) := do
  let h ← match ← fastAvoid ctx p w e.region with
    | some h => pure (some h)
    | none => side (call ``Avoids #[p, w, e.region]) FrameClose.avoidClose
  return ← h.mapM fun h => mkAppM (if fwd then ``unch_fwd else ``unch_bwd) #[e.mem, h]

private structure Reader where
  name : Name
  width : Nat
  write : Name
  written : Name
  preserved : Name
  window : Name
  deriving Inhabited

private def readers : Array Reader := #[
  ⟨``SvmState.readU8, 1, ``SvmState.writeU8, ``readU8_of_eq_write, ``readU8_of_unch, ``readU8_of_window⟩,
  ⟨``SvmState.readU16, 2, ``SvmState.writeU16, ``readU16_of_eq_write, ``readU16_of_unch, ``readU16_of_window⟩,
  ⟨``SvmState.readU32, 4, ``SvmState.writeU32, ``readU32_of_eq_write, ``readU32_of_unch, ``readU32_of_window⟩,
  ⟨``SvmState.readU64, 8, ``SvmState.writeU64, ``readU64_of_eq_write, ``readU64_of_unch, ``readU64_of_window⟩,
  ⟨``SvmState.readI64, 8, ``SvmState.writeU64, ``readI64_of_written, ``readI64_of_unch, ``readI64_of_window⟩,
  ⟨``readPubkey, 32, ``writePubkey, ``readPubkey_of_eq_write, ``readPubkey_of_unch, ``readPubkey_of_window⟩]

private def reader? (e : Expr) : Option Reader :=
  readers.find? fun r => e.isAppOfArity r.name 2

/-- Relate the two common spellings of a zero-offset address without unfolding the reader. -/
private def sameAddress (a b : Expr) : MetaM (Option Expr) := do
  if ← same a b then return some (← mkEqRefl a)
  let z ← ptr 0
  if let some (p, o) := addParts a then
    if (← same p b) && (← same o z) then return some (← mkAppM ``UInt64.add_zero #[p])
  if let some (p, o) := addParts b then
    if (← same p a) && (← same o z) then return some (← mkEqSymm (← mkAppM ``UInt64.add_zero #[p]))
  return none

private def readback (ctx : Context) (r : Reader) (state address width : Expr)
    (e : FrameClose.Edge) : TacticM (Option Expr) := do
  let some h := e.writeEq? | return none
  let some (_, _, wr) := (← inferType h).eq? | return none
  unless e.dst == state && wr.isAppOfArity r.write 3 do return none
  let writtenAt := wr.getArg! 1
  let some eq ← sameAddress address writtenAt | return none
  let pf ← if r.width == 32 then do
    let some hnw ← noWrap ctx writtenAt width | return none
    mkAppM r.written #[h, hnw]
  else mkAppM r.written #[h]
  if eq.isAppOf ``Eq.refl then return some pf
  return some (← mkEqTrans (← mkCongrArg (call r.name #[state]) eq) pf)

private def addressOffset (p dst : Expr) : MetaM (Option (Nat × Expr)) := do
  if ← same p dst then
    return some (0, ← mkEqSymm (← mkAppM ``UInt64.add_zero #[p]))
  let some (pBase, pOff) := addParts p | return none
  let some total ← offsetValue pOff | return none
  if ← same pBase dst then return some (total, ← mkEqRefl p)
  let some (base, o) := addParts dst | return none
  unless ← same base pBase do return none
  let some off ← offsetValue o | return none
  if off > total then return none
  let delta := call ``UInt64.ofNat #[mkNatLit (total - off)]
  return some (total - off, ← mkEqSymm (← mkAppM ``UInt64.add_assoc #[base, o, delta]))

private def bulkRead (ctx : Context) (r : Reader) (state p : Expr) (h : Expr) :
    TacticM (Option Expr) := do
  let a := (← inferType h).getAppArgs
  unless a[3]! == state do return none
  let some (offset, addr) ← addressOffset p a[0]! | return none
  let fitTy ← mkAppM ``LE.le #[mkNatLit (offset + r.width), toNat a[1]!]
  let fit ← if let some proof ← closedProof fitTy then pure (some proof)
    else if fitTy.hasFVar then side fitTy else pure none
  let some fit := fit | return none
  let some dstNW ← noWrap ctx a[0]! a[1]! | return none
  let .lam _ _ body _ := a[5]! | return none
  let args := #[a[2]!, a[3]!, p, a[0]!]
  let suffix := #[a[1]!, mkNatLit offset, mkNatLit r.width, a[4]!]
  let (window, copied) ← if !body.hasLooseBVars then do
    let args := args ++ suffix ++ #[body, h, dstNW, addr, fit]
    pure (← mkAppOptM ``filled_window (args.map some), false)
  else if a[4]!.isAppOfArity ``And 2 && body.isAppOfArity ``SvmState.mem 2 then do
    let some (src, _) := addParts body.appArg! | return none
    let some srcNW ← noWrap ctx src a[1]! | return none
    let bounds ← mkAppM ``And.intro #[dstNW, srcNW]
    let args := args.push src ++ suffix ++ #[h, bounds, addr, fit]
    pure (← mkAppOptM ``copied_window (args.map some), true)
  else return none
  let proof ← mkAppM r.window #[window]
  if offset != 0 || !copied then return some proof
  let value := (← inferType proof).eq?.get!.2.2
  let src := (addParts (value.getArg! 1)).get!.1
  let addr ← mkAppM ``UInt64.add_zero #[src]
  return some (← mkEqTrans proof (← mkCongrArg (call r.name #[value.getArg! 0]) addr))

private def edgesAt (ctx : Context) (state : Expr) : MetaM (Array FrameClose.Edge) := do
  let state ← zetaReduce state
  let h ← mkEqRefl state
  if let some e ← FrameClose.edgeOf? h (← inferType h) then return ctx.edges.push e
  return ctx.edges

private partial def solveRaw (ctx : Context) (r : Reader) (lhs rhs : Expr)
    (seen : List Expr := []) : TacticM (Option Expr) := do
  if ← same lhs rhs then return some (← mkEqRefl lhs)
  let state ← zetaReduce (lhs.getArg! 0)
  if seen.contains lhs || seen.length ≥ 128 then return none
  let p := lhs.getArg! 1
  if rhs.isAppOfArity r.name 2 && state == rhs.getArg! 0 then
    if let some h ← sameAddress p (rhs.getArg! 1) then
      return some (← mkCongrArg (call r.name #[state]) h)
  let w ← ptr r.width
  let edges ← edgesAt ctx state
  for e in edges do
    if let some pf ← readback ctx r state p w e then
      let value := (← inferType pf).eq?.get!.2.2
      if ← withDefault (isDefEq value rhs) then return some pf
      if let some r' := reader? value then
        if let some tail ← solveRaw ctx r' value rhs (lhs :: seen) then
          return some (← mkEqTrans pf tail)
  for h in ctx.bulk do
    if let some pf ← bulkRead ctx r state p h then
      let value := (← inferType pf).eq?.get!.2.2
      if ← isDefEq value rhs then return some pf
      if let some r' := reader? value then
        if let some tail ← solveRaw ctx r' value rhs (lhs :: seen) then
          return some (← mkEqTrans pf tail)
  for e in edges do
    let fwd := e.dst == state
    unless fwd || e.src == state do continue
    let next := if fwd then e.src else e.dst
    if next == state then continue
    let nextRead := call r.name #[next, p]
    if (lhs :: seen).contains nextRead then continue
    let some h ← preserves ctx p w e fwd | continue
    let step ← if r.width == 1 then mkAppM r.preserved #[h] else do
      let some hnw ← noWrap ctx p w | continue
      mkAppM r.preserved #[hnw, h]
    if let some tail ← solveRaw ctx r nextRead rhs (lhs :: seen) then
      return some (← mkEqTrans step tail)
  return none

private partial def reduceValue (e : Expr) : MetaM Expr := do
  let e ← zetaReduce e.consumeMData
  if reader? e |>.isSome then return e
  if let some name := e.getAppFn.constName? then
    if let some info ← getProjectionFnInfo? name then
      let args := e.getAppArgs
      if args.size == info.numParams + 1 then
        if let some proj ← unfoldDefinition? e then
          let reduced ← reduceValue proj
          if reduced != proj then return reduced
  if let .proj _ i s := e then
    if let some val ← project? s i then return ← reduceValue val
  return e

private def rewriteValue (ctx : Context) (e : Expr) : TacticM (Expr × Option Expr) := do
  let some n := e.getAppFn.constName? | return (e, none)
  unless (← getProjectionFnInfo? n).isSome do return (e, none)
  for rule in ctx.rewrites do
    let saved ← saveState
    try
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq e e)
      let r ← m.mvarId!.rewrite e rule (config := { transparency := .default })
      if r.mvarIds.isEmpty then return (r.eNew, some (← instantiateMVars r.eqProof))
    catch _ => pure ()
    saved.restore
  return (e, none)

private def recordView (e : Expr) : MetaM Expr := do
  let value ← whnf e
  let env ← getEnv
  if (value.getAppFn.constName?.bind env.find?).any (· matches .ctorInfo _) then return value
  let ty ← whnf (← inferType e)
  let .const n levels := ty.getAppFn | return value
  unless isStructure env n do return value
  let ctor := getStructureCtor env n
  let fields ← (getStructureFields env n).mapM (mkProjection e)
  return mkAppN (mkConst ctor.name levels) (ty.getAppArgs.extract 0 ctor.numParams ++ fields)

/-- Build a record equality with constructor congruence, leaving byte reads folded. -/
private partial def valueEq (ctx : Context) (lhs rhs : Expr) : TacticM (Option Expr) := do
  if ← same lhs rhs then return some (← mkEqRefl lhs)
  let lhs ← reduceValue lhs
  let rhs ← reduceValue rhs
  if ← same lhs rhs then return some (← mkEqRefl lhs)
  if !ctx.rewrites.isEmpty then
    let (lhs', h₁) ← rewriteValue ctx lhs
    let (rhs', h₂) ← rewriteValue ctx rhs
    if h₁.isSome || h₂.isSome then
      let some pf ← valueEq { ctx with rewrites := #[] } lhs' rhs' | return none
      let pf ← if let some h := h₁ then mkEqTrans h pf else pure pf
      return some (← if let some h := h₂ then mkEqTrans pf (← mkEqSymm h) else pure pf)
  if let some r := reader? lhs then
    if let some h ← solveRaw ctx r lhs rhs then return some h
  if let some r := reader? rhs then
    if let some h ← solveRaw ctx r rhs lhs then return some (← mkEqSymm h)
  if (reader? lhs).isSome || (reader? rhs).isSome then return none
  let lhs ← if ctx.rewrites.isEmpty then whnf lhs else recordView lhs
  let rhs ← if ctx.rewrites.isEmpty then whnf rhs else recordView rhs
  let fn := lhs.getAppFn
  let some name := fn.constName? | return none
  let some (.ctorInfo ctor) := (← getEnv).find? name | return none
  let as := lhs.getAppArgs
  let bs := rhs.getAppArgs
  unless rhs.getAppFn == fn && as.size == bs.size do return none
  let f := mkAppN fn (as.extract 0 ctor.numParams)
  unless ← same f (mkAppN fn (bs.extract 0 ctor.numParams)) do return none
  let mut h ← mkEqRefl f
  for i in [ctor.numParams:as.size] do
    let some arg ← valueEq ctx as[i]! bs[i]! | return none
    h ← mkCongr h arg
  return some h

private def usePreReads (g : MVarId) (ctx : Context) : MetaM MVarId := do
  let mut g := g
  for h in ctx.preReads do
    g ← g.withContext do
      let ty ← g.getType
      let v := (← inferType h).eq?.get!.2.2
      unless (ty.find? (· == v)).isSome do return g
      let rw ← g.rewrite ty h (symm := true)
      g.replaceTargetEq rw.eNew rw.eqProof
  return g

private def closeEq (g : MVarId) (ctx : Context) : TacticM Bool := do
  let saved ← saveState
  try
    let g ← usePreReads g ctx
    let ok ← g.withContext do
      let some (_, a, b) := (← g.getType).eq? | return false
      let some pf ← valueEq ctx a b | return false
      g.assign pf
      return true
    if ok then return true
  catch _ => pure ()
  saved.restore
  return false

private def closeUnchanged (g : MVarId) (ctx : Context) : TacticM Bool := do
  let a := (← g.getType).getAppArgs
  let (s, t, p, w) := (a[0]!, a[1]!, a[2]!, a[3]!)
  if s == t then
    g.assign (call ``AccMemUnchanged.refl #[s, p, w])
    return true
  for path in FrameClose.paths ctx.edges s t true do
    let mut acc := none
    let mut ok := true
    for (e, fwd) in path do
      let some h ← preserves ctx p w e fwd | do
        ok := false
        break
      acc ← match acc with
        | some h' => some <$> mkAppM ``AccMemUnchanged.trans #[h', h]
        | none => pure (some h)
    if ok then
      if let some h := acc then
        g.assign h
        return true
  return false

private def closeCodecPreserved (g : MVarId) (ctx : Context) (lhs rhs : Expr) : TacticM Bool := do
  unless lhs.isAppOfArity ``TypedStructCodec.read 4 && rhs.isAppOfArity ``TypedStructCodec.read 4 do
    return false
  let la := lhs.getAppArgs
  let ra := rhs.getAppArgs
  unless (← same la[1]! ra[1]!) && (← same la[3]! ra[3]!) do return false
  let c := la[1]!
  let p := la[3]!
  let w ← mkAppM ``TypedStructCodec.size #[c]
  let some (_, _, hv) ← ctx.valid.findSomeM? fun (q, z, h) => do
    return if (← same p q) && (← withDefault (isDefEq w z)) then some (q, z, h) else none
    | return false
  let t := call ``AccMemUnchanged #[ra[2]!, la[2]!, p, w]
  let h ← mkFreshExprSyntheticOpaqueMVar t
  unless ← closeUnchanged h.mvarId! ctx do return false
  g.assign (← mkAppM ``codecRead_of_unch #[c, hv, h])
  return true

/-! #### Whole-struct chaining for `svm_struct` reads

`S.read t p` is rewritten backwards with one generated lemma per step. Field writes use
`S.read_after_set_<f>`, disjoint frames use `S.read_eq_of_mem_agree`, and a whole-span
`zeroWords` uses `S.zeroWords_read`. The fields of `S.read` are never unfolded. -/

/-- The field table of an `svm_struct`, read from the body of `S.read`. -/
private structure StructInfo where
  ns : Name
  ctor : Expr
  fields : Array Name
  readers : Array Reader
  offsets : Array Expr
  offsetVals : Array Nat
  size : Expr

private def structInfo? (rd : Name) : MetaM (Option StructInfo) := do
  let .str ns "read" := rd | return none
  let env ← getEnv
  unless isStructure env ns && env.contains (ns ++ `read_eq_of_mem_agree) do return none
  let some (.defnInfo d) := env.find? rd | return none
  let ctor := getStructureCtor env ns
  unless ctor.numParams == 0 && d.levelParams.isEmpty do return none
  lambdaTelescope d.value fun xs body => do
    unless xs.size == 2 && body.isAppOfArity ctor.name ctor.numFields do return none
    let mut rs := #[]
    let mut offs := #[]
    let mut vals := #[]
    for a in body.getAppArgs do
      let some r := reader? a | return none
      unless a.getArg! 0 == xs[0]! do return none
      let some (b, o) := addParts (a.getArg! 1) | return none
      unless b == xs[1]! && !o.hasFVar do return none
      let some n ← offsetValue o | return none
      rs := rs.push r
      offs := offs.push o
      vals := vals.push n
    return some ⟨ns, mkConst ctor.name, getStructureFields env ns, rs, offs, vals, mkConst (ns ++ `size)⟩

/-- `S.read s p` (or a codec read that unfolds to it) as `(info, state, pointer)`. -/
private def structRead? (e : Expr) : MetaM (Option (StructInfo × Expr × Expr)) := do
  let e := e.consumeMData
  unless e.getAppNumArgs ≥ 2 do return none
  let args := e.getAppArgs
  let s := args[args.size - 2]!
  let p := args[args.size - 1]!
  let fn ← if e.getAppNumArgs == 2 then pure e.getAppFn
    else if e.isAppOfArity ``TypedStructCodec.read 4 then
      -- `svm_codec S` stores `S.read` in its `read` field
      let some rd ← projectCore? (← whnfD args[1]!) 1 | return none
      pure rd.eta
    else return none
  let some rd := fn.constName? | return none
  return (← structInfo? rd).map (·, s, p)

private def StructInfo.valid (info : StructInfo) (ctx : Context) (p : Expr) : MetaM (Option Expr) :=
  ctx.valid.findSomeM? fun (q, z, h) => do
    return if (← same p q) && (← withDefault (isDefEq z info.size)) then some h else none

/-- `S.read t p = S.mk vals`, from `step : S.read t p = F (S.read s p)` and the chain below `s`. -/
private def chainUpdate (step ih : Expr) (vals : Array Expr) (info : StructInfo) (t p : Expr) :
    MetaM Expr := do
  let some (_, _, r) := (← inferType step).eq? | throwError "svm_struct_update: bad step"
  -- `{ x with f := v }` binds `x` with `have` unless every field is overwritten
  let update := match r with
    | .letE n ty _ body _ => .lam n ty body .default
    | _ => .lam `x (mkConst info.ns) r .default
  let pf ← mkEqTrans step (← mkCongrArg update ih)
  let goal ← mkEq (mkApp2 (mkConst (info.ns ++ `read)) t p) (mkAppN info.ctor vals)
  mkExpectedTypeHint pf goal

/-- A field write `t = s.writeX a v` that lands exactly on field `i` of the struct at `p`. -/
private def fieldWrite? (info : StructInfo) (p h : Expr) :
    MetaM (Option (Nat × Expr × Expr × Expr)) := do
  let some (_, t, w) := (← inferType h).eq? | return none
  let w := w.consumeMData
  unless w.getAppNumArgs == 3 do return none
  let some op := w.getAppFn.constName? | return none
  let (s, a, v) := (w.getArg! 0, w.getArg! 1, w.getArg! 2)
  let off ← if ← same a p then pure (some 0) else do
    let some (b, o) := addParts a | return none
    unless ← same b p do return none
    offsetValue o
  let some off := off | return none
  for i in [:info.fields.size] do
    unless info.offsetVals[i]! == off && info.readers[i]!.write == op do continue
    let target ← mkAppM ``HAdd.hAdd #[p, info.offsets[i]!]
    let some eq ← sameAddress a target | return none
    let h ← if eq.isAppOf ``Eq.refl then pure h else
      mkEqTrans h (← mkCongrFun (← mkCongrArg (mkApp (mkConst op) s) eq) v)
    let iff ← if op == ``writePubkey then
        mkAppM ``storePubkeyAt_ok_iff #[p, info.offsets[i]!, v, s, t]
      else
        let store := match info.readers[i]!.width with
          | 1 => ``storeU8_ok_iff | 2 => ``storeU16_ok_iff | 4 => ``storeU32_ok_iff | _ => ``storeU64_ok_iff
        pure (mkAppN (mkConst store) #[p, info.offsets[i]!, v, mkConst ``Unit.unit, s, t])
    return some (i, s, v, ← mkAppM ``Iff.mpr #[iff, h])
  return none

private def pubkeyCopyWriteEq? (ctx : Context) (h : Expr) : TacticM (Option Expr) := do
  let some (op, s, t, run) := run? (← inferType h) | return none
  unless op.isAppOfArity ``pubkeyCopy 2 do return none
  let dst := op.getArg! 0
  let src := op.getArg! 1
  let w32 ← ptr 32
  let some disj ← findDisjoint ctx dst w32 src w32 | return none
  let some hd ← noWrap ctx dst w32 | return none
  let some hs ← noWrap ctx src w32 | return none
  let iff ← mkAppM ``pubkeyCopy_ok_iff #[dst, src, s, t, disj, hd, hs]
  return some (← mkAppM ``Iff.mp #[iff, run])

/-- `S.read t p = S.zero` from a run `zeroWords p 0 n s = .ok () t` with `8 * n = S.size`. -/
private def zeroBase (ctx : Context) (info : StructInfo) (hv p t : Expr) :
    MetaM (Option (Array Expr × Expr)) := do
  let lemma := info.ns ++ `zeroWords_read
  unless (← getEnv).contains lemma do return none
  let some size ← offsetValue info.size | return none
  for (op, s, t', h) in ctx.runs do
    unless t' == t && op.isAppOfArity ``CPI.zeroWords 3 do continue
    unless (← same (op.getArg! 0) p) && (← offsetValue (op.getArg! 1)) == some 0 do continue
    unless (← offsetValue (op.getArg! 2)).map (· * 8) == some size do continue
    let some z ← unfoldDefinition? (mkConst (info.ns ++ `zero)) | return none
    let z ← whnfCore z
    unless z.isAppOf info.ctor.constName! do return none
    -- the run's word count equals `S.size >>> 3` by evaluation; the kernel checks it
    let (args, _, _) ← forallMetaTelescope (← inferType (mkConst lemma))
    unless args.size == 5 do return none
    for (m, v) in args.zip #[p, s, t, hv] do m.mvarId!.assign v
    let run ← instantiateMVars (← inferType args[4]!)
    let pf := mkAppN (mkConst lemma) #[p, s, t, hv, ← mkExpectedTypeHint h run]
    let vals := z.getAppArgs
    let read := mkApp2 (mkConst (info.ns ++ `read)) t p
    return some (vals, ← mkExpectedTypeHint pf (← mkEq read (mkAppN info.ctor vals)))
  return none

/-- Walk backwards from `t`, returning the field values of `S.read t p` and a proof. -/
private partial def structChain (ctx : Context) (info : StructInfo) (hv p : Expr)
    (stops : Array (Expr × Expr)) (t : Expr) (seen : List Expr) :
    TacticM (Array Expr × Expr) := do
  let read := mkApp2 (mkConst (info.ns ++ `read)) t p
  let base (src : Expr) : MetaM (Array Expr × Expr) := do
    let vals := info.fields.map fun f => mkApp (mkConst (info.ns ++ f)) src
    return (vals, ← mkExpectedTypeHint (← mkEqRefl read) (← mkEq read (mkAppN info.ctor vals)))
  if let some (_, src) := stops.find? (·.1 == t) then return ← base src
  if seen.length ≥ 256 then return ← base read
  if let some r ← zeroBase ctx info hv p t then return r
  let edges := (← edgesAt ctx t).filter fun e => e.dst == t && e.src != t && !seen.contains e.src
  for e in edges do
    let some h := e.writeEq? | continue
    let some (i, s, v, run) ← fieldWrite? info p h | continue
    let lemma := info.ns ++ Name.mkSimple ("read_after_set_" ++ info.fields[i]!.toString)
    let step ← mkAppM ``And.left #[mkAppN (mkConst lemma) #[p, v, s, t, hv, run]]
    let (vals, ih) ← structChain ctx info hv p stops s (t :: seen)
    let vals := vals.set! i v
    return (vals, ← chainUpdate step ih vals info t p)
  for (_, _, t', h) in ctx.runs do
    unless t' == t do continue
    let some eq ← pubkeyCopyWriteEq? ctx h | continue
    let some (i, s, v, run) ← fieldWrite? info p eq | continue
    let lemma := info.ns ++ Name.mkSimple ("read_after_set_" ++ info.fields[i]!.toString)
    let step ← mkAppM ``And.left #[mkAppN (mkConst lemma) #[p, v, s, t, hv, run]]
    let (vals, ih) ← structChain ctx info hv p stops s (t :: seen)
    let vals := vals.set! i v
    return (vals, ← chainUpdate step ih vals info t p)
  for e in edges do
    let some hu ← preserves ctx p info.size e true | continue
    let step := mkAppN (mkConst (info.ns ++ `read_eq_of_mem_agree)) #[e.src, t, p, hv, hu]
    let (vals, ih) ← structChain ctx info hv p stops e.src (t :: seen)
    return (vals, ← mkEqTrans step ih)
  base read

/-- `x.f` for a structure projection `f` (not a class method), as `(x, field index)`. -/
private def projection? (e : Expr) : MetaM (Option (Expr × Nat)) := do
  let e := e.consumeMData
  if let .proj n i x := e then
    return if isClass (← getEnv) n then none else some (x, i)
  let some fn := e.getAppFn.constName? | return none
  let some info ← getProjectionFnInfo? fn | return none
  unless !info.fromClass && e.getAppNumArgs == info.numParams + 1 do return none
  return some (e.appArg!, info.i)

/-- A proof of `lhs = rhs` where `lhs` is `S.read t p` or one of its fields. -/
private def structEq (ctx : Context) (lhs rhs : Expr) : TacticM (Option Expr) := do
  let (read, field?) := match ← projection? lhs with
    | some (x, i) => (x, some i)
    | none => (lhs, none)
  let some (info, t, p) ← structRead? read | return none
  let some hv ← info.valid ctx p | return none
  if field?.isNone then
    if let some (info', s, q) ← structRead? rhs then
      if info'.ns == info.ns && (← same p q) then
        let u ← mkFreshExprSyntheticOpaqueMVar (call ``AccMemUnchanged #[s, t, p, info.size])
        if ← closeUnchanged u.mvarId! ctx then
          let pf := mkAppN (mkConst (info.ns ++ `read_eq_of_mem_agree)) #[s, t, p, hv, u]
          return some (← mkExpectedTypeHint pf (← mkEq lhs rhs))
  let occ ← IO.mkRef (#[] : Array (Expr × Expr))
  forEachExpr rhs fun e => do
    if let some (info', s, q) ← structRead? e then
      if info'.ns == info.ns && (← same p q) then occ.modify (·.push (s, e))
  let (vals, pf) ← structChain ctx info hv p (← occ.get) t []
  match field? with
  | none =>
    let some tail ← valueEq ctx (mkAppN info.ctor vals) rhs | return none
    return some (← mkExpectedTypeHint (← mkEqTrans pf tail) (← mkEq lhs rhs))
  | some i =>
    let some v := vals[i]? | return none
    let some tail ← valueEq ctx v rhs | return none
    let proj ← mkCongrArg (mkConst (info.ns ++ info.fields[i]!)) pf
    let head ← mkExpectedTypeHint proj (← mkEq lhs v)
    return some (← mkEqTrans head tail)

/-- Close `S.read t p = rhs` (or a field of it) by struct-level chaining, and
    `S.read t p = S.read s p` by one frame. -/
private def closeStruct (g : MVarId) (ctx : Context) : TacticM Bool := do
  let saved ← saveState
  try
    let g ← usePreReads g ctx
    let ok ← g.withContext do
      let goal ← g.getType
      let some (_, lhs, rhs) := goal.eq? | return false
      if let some pf ← structEq ctx lhs rhs then
        g.assign (← mkExpectedTypeHint pf goal)
        return true
      if let some pf ← structEq ctx rhs lhs then
        g.assign (← mkExpectedTypeHint (← mkEqSymm pf) goal)
        return true
      return false
    if ok then return true
  catch _ => pure ()
  saved.restore
  return false

/-- Close `S.read t p = rhs`, `S.read t p = S.read s p`, or an equation on one field of `S.read t p`
    for an `svm_struct` `S`, by whole-struct chaining over the local context. Returns `false` and
    leaves `g` unassigned for any other goal. -/
def closeStructRead (g : MVarId) : TacticM Bool := g.withContext do
  closeStruct g (← getContext)

private partial def close (g : MVarId) (ctx : Context) (split : Bool) : TacticM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOfArity ``And 2 && split then
    let a ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0)
    let b ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1)
    close a.mvarId! ctx split
    close b.mvarId! ctx split
    g.assign (← mkAppM ``And.intro #[a, b])
    return
  if ← g.assumptionCore then return
  if ty.isAppOfArity ``AccMemUnchanged 4 then
    if ← closeUnchanged g ctx then return
  if let some (_, lhs, rhs) := ty.eq? then
    if ← closeCodecPreserved g ctx lhs rhs then return
    if ← closeStruct g ctx then return
    if ← closeEq g ctx then return
  if ty.isAppOfArity ``WritesWithin 3 then
    let (fvs, g) ← g.introN 4
    let saved ← saveState
    try
      close g (← g.withContext getContext) split
      return
    catch _ => saved.restore
    let name ← g.withContext fvs[3]!.getUserName
    let goals ← Tactic.run g (Engine.runSymexec {} (mkIdent name) #[] none none)
    for goal in goals do
      FrameClose.frameClose goal (some (← goal.withContext getContext).edges)
    return
  FrameClose.frameClose g (some ctx.edges)

private def runCloser (split : Bool) (rules : Array Term) : TacticM Unit := withMainContext do
  let rewrites ← rules.mapM (elabTerm · none)
  close (← getMainGoal) { (← getContext) with rewrites } split
  replaceMainGoal []

/-- Prove a record update or field equality from successful writes and intermediate frames.
    Use `using [lemma, ...]` to supply projection equations for opaque codecs. -/
syntax (name := svmStructUpdate) "svm_struct_update" (" using " "[" term,* "]")? : tactic

/-- Close a conjunction of field readbacks, unchanged accounts, and handler write footprints. -/
syntax (name := svmPresClose) "svm_pres_close" (" using " "[" term,* "]")? : tactic

/-- Specialized alias for whole-struct initialization goals: exact readback plus frame. -/
syntax (name := svmStructInit) "svm_struct_init" (" using " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| svm_struct_update $[using [$ts,*]]?) =>
    runCloser false ((ts.map (·.getElems)).getD #[])
  | `(tactic| svm_pres_close $[using [$ts,*]]?) =>
    runCloser true ((ts.map (·.getElems)).getD #[])
  | `(tactic| svm_struct_init $[using [$ts,*]]?) =>
    runCloser true ((ts.map (·.getElems)).getD #[])

end Tactics

end LeanSVM.Verify.StructUpdateAuto

namespace LeanSVM.Verify.StructUpdateAuto.Bench

open Lean Elab Command

local elab "measure_struct_update " c:command : command => do
  let (_, n) ← Lean.withHeartbeats
    (withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand c))
  logInfo m!"StructUpdateAuto elaboration: {n / 1000} heartbeats"
  if n ≥ 15000 * 1000 then throwError "StructUpdateAuto exceeded its 15,000 heartbeat budget"

local elab "measure_struct_init " c:command : command => do
  let (_, n) ← Lean.withHeartbeats
    (withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand c))
  logInfo m!"StructInitAuto elaboration: {n / 1000} heartbeats"
  if n ≥ 2000 * 1000 then throwError "StructInitAuto exceeded its 2,000 heartbeat budget"

svm_struct Book where
  | tag : u8 @ 0
  | status : u8 @ 1
  | flags : u16 @ 2
  | revision : u32 @ 4
  | total : u64 @ 8
  | count : u64 @ 16
  | fee : u64 @ 24
  | owner : pubkey @ 32
  | mint : pubkey @ 64
  | limit : u64 @ 96
  | rate : u64 @ 104
  | expires : u64 @ 112

private def codec : TypedStructCodec Book := svm_codec Book

svm_struct Init20 where
  f0 : u64
  f1 : u64
  f2 : u64
  f3 : u64
  f4 : u64
  f5 : u64
  f6 : u64
  f7 : u64
  f8 : u64
  f9 : u64
  f10 : u64
  f11 : u64
  f12 : u64
  f13 : u64
  f14 : u64
  f15 : u64
  f16 : u64
  f17 : u64
  f18 : u64
  f19 : u64

measure_struct_init private theorem init20_struct_init
    (p : Ptr)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : SvmState)
    (s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 : SvmState)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : UInt64)
    (v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : UInt64)
    (hp : SpanValid p Init20.size)
    (h0 : CPI.zeroWords p 0 (Init20.size >>> 3) s0 = .ok () s1)
    (h1 : Init20.set_f0 p v0 s1 = .ok () s2)
    (h2 : Init20.set_f1 p v1 s2 = .ok () s3)
    (h3 : Init20.set_f2 p v2 s3 = .ok () s4)
    (h4 : Init20.set_f3 p v3 s4 = .ok () s5)
    (h5 : Init20.set_f4 p v4 s5 = .ok () s6)
    (h6 : Init20.set_f5 p v5 s6 = .ok () s7)
    (h7 : Init20.set_f6 p v6 s7 = .ok () s8)
    (h8 : Init20.set_f7 p v7 s8 = .ok () s9)
    (h9 : Init20.set_f8 p v8 s9 = .ok () s10)
    (h10 : Init20.set_f9 p v9 s10 = .ok () s11)
    (h11 : Init20.set_f10 p v10 s11 = .ok () s12)
    (h12 : Init20.set_f11 p v11 s12 = .ok () s13)
    (h13 : Init20.set_f12 p v12 s13 = .ok () s14)
    (h14 : Init20.set_f13 p v13 s14 = .ok () s15)
    (h15 : Init20.set_f14 p v14 s15 = .ok () s16)
    (h16 : Init20.set_f15 p v15 s16 = .ok () s17)
    (h17 : Init20.set_f16 p v16 s17 = .ok () s18)
    (h18 : Init20.set_f17 p v17 s18 = .ok () s19)
    (h19 : Init20.set_f18 p v18 s19 = .ok () s20)
    (h20 : Init20.set_f19 p v19 s20 = .ok () s21) :
    Init20.read s21 p =
      ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16,
        v17, v18, v19⟩ := by
  svm_struct_init

private theorem init20_struct_frame
    (p : Ptr)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : SvmState)
    (s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 : SvmState)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : UInt64)
    (v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : UInt64)
    (hp : SpanValid p Init20.size)
    (h0 : CPI.zeroWords p 0 (Init20.size >>> 3) s0 = .ok () s1)
    (h1 : Init20.set_f0 p v0 s1 = .ok () s2)
    (h2 : Init20.set_f1 p v1 s2 = .ok () s3)
    (h3 : Init20.set_f2 p v2 s3 = .ok () s4)
    (h4 : Init20.set_f3 p v3 s4 = .ok () s5)
    (h5 : Init20.set_f4 p v4 s5 = .ok () s6)
    (h6 : Init20.set_f5 p v5 s6 = .ok () s7)
    (h7 : Init20.set_f6 p v6 s7 = .ok () s8)
    (h8 : Init20.set_f7 p v7 s8 = .ok () s9)
    (h9 : Init20.set_f8 p v8 s9 = .ok () s10)
    (h10 : Init20.set_f9 p v9 s10 = .ok () s11)
    (h11 : Init20.set_f10 p v10 s11 = .ok () s12)
    (h12 : Init20.set_f11 p v11 s12 = .ok () s13)
    (h13 : Init20.set_f12 p v12 s13 = .ok () s14)
    (h14 : Init20.set_f13 p v13 s14 = .ok () s15)
    (h15 : Init20.set_f14 p v14 s15 = .ok () s16)
    (h16 : Init20.set_f15 p v15 s16 = .ok () s17)
    (h17 : Init20.set_f16 p v16 s17 = .ok () s18)
    (h18 : Init20.set_f17 p v17 s18 = .ok () s19)
    (h19 : Init20.set_f18 p v18 s19 = .ok () s20)
    (h20 : Init20.set_f19 p v19 s20 = .ok () s21) :
    Init20.read s21 p =
      ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16,
        v17, v18, v19⟩ ∧
    MemStackOr s0 s21 (inSpan p Init20.size) := by
  constructor
  · exact init20_struct_init p s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17
      s18 s19 s20 s21 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
      hp h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  · svm_struct_init

private def init20Handler (p : Ptr)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : UInt64)
    (v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : UInt64) : SolanaM Unit := do
  CPI.zeroWords p 0 (Init20.size >>> 3)
  Init20.set_f0 p v0
  Init20.set_f1 p v1
  Init20.set_f2 p v2
  Init20.set_f3 p v3
  Init20.set_f4 p v4
  Init20.set_f5 p v5
  Init20.set_f6 p v6
  Init20.set_f7 p v7
  Init20.set_f8 p v8
  Init20.set_f9 p v9
  Init20.set_f10 p v10
  Init20.set_f11 p v11
  Init20.set_f12 p v12
  Init20.set_f13 p v13
  Init20.set_f14 p v14
  Init20.set_f15 p v15
  Init20.set_f16 p v16
  Init20.set_f17 p v17
  Init20.set_f18 p v18
  Init20.set_f19 p v19

private theorem init20_handler_writes (p : Ptr)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : UInt64)
    (v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : UInt64)
    (hp : SpanValid p Init20.size) :
    WritesWithin (inSpan p Init20.size)
      (init20Handler p v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19) := by
  unfold init20Handler
  svm_struct_init

measure_struct_update private theorem mixed_update
    (p : Ptr) (s₀ s₁ s₂ s₃ s₄ s₅ : SvmState) (pre : Book) (v u : UInt64)
    (flag : UInt8) (key : Pubkey) (hv : SpanValid p 120) (hpre : codec.read s₀ p = pre)
    (h₁ : storeU8 p 0 flag s₀ = .ok () s₁)
    (h₂ : storeU64 p 8 v s₁ = .ok () s₂)
    (h₃ : storePubkeyAt p 32 key s₂ = .ok () s₃)
    (h₄ : storeU64 p 112 u s₃ = .ok () s₄)
    (h₅ : storeU8 p 1 flag s₄ = .ok () s₅) :
    codec.read s₅ p = { pre with tag := flag, total := v, owner := key, expires := u, status := flag } := by
  svm_struct_update

measure_struct_update private theorem handler_closer (p q r u v : Ptr) (a b c d e f : SvmState) (pre : Book)
    (flag : UInt8) (total expires : UInt64) (key : Pubkey)
    (hp : SpanValid p 120) (hq : SpanValid q 120) (_hr : SpanValid r 120)
    (_hu : SpanValid u 120) (_hv : SpanValid v 120)
    (dq : spansDisjoint p 120 q 120) (dr : spansDisjoint p 120 r 120)
    (du : spansDisjoint p 120 u 120) (dv : spansDisjoint p 120 v 120)
    (hpre : Book.read a p = pre)
    (h1 : storeU8 p 0 flag a = .ok () b) (h2 : c = b.writeU64 (p + 8) total)
    (h3 : storePubkeyAt p 32 key c = .ok () d) (h4 : e = d.writeU64 (p + 112) expires)
    (h5 : storeU8 p 1 flag e = .ok () f) :
    Book.read f p = { pre with tag := flag, status := flag, total := total, owner := key, expires := expires } ∧
    (Book.read f p).limit = pre.limit ∧ f.readU64 (p + 8) = total ∧ readPubkey f (p + 32) = key ∧
    Book.read f q = Book.read a q ∧
    AccMemUnchanged a f r 120 ∧ AccMemUnchanged a f u 120 ∧ AccMemUnchanged a f v 120 ∧
    MemStackOr a f (inSpan p 120) := by
  svm_pres_close

/-- A 35-field, 344-byte market record: twenty `u64`, five keys, four `u32`, two `u16`, four `u8`. -/
svm_struct Market where
  seq : u64
  baseLots : u64
  quoteLots : u64
  bidCount : u64
  askCount : u64
  feeBps : u64
  makerFee : u64
  takerFee : u64
  openInterest : u64
  fundingRate : u64
  lastPrice : u64
  markPrice : u64
  indexPrice : u64
  insurance : u64
  totalLong : u64
  totalShort : u64
  cumFunding : u64
  lastUpdate : u64
  minSize : u64
  tickSize : u64
  admin : pubkey
  baseMint : pubkey
  quoteMint : pubkey
  oracle : pubkey
  vault : pubkey
  bidsHead : u32
  asksHead : u32
  eventHead : u32
  eventTail : u32
  decimals : u16
  flags : u16
  tag : u8
  status : u8
  bump : u8
  version : u8

-- Zero-initialize a market, write fifteen fields, and read back both accounts.
measure_struct_update private theorem market_init (p q : Ptr)
    (s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : SvmState)
    (s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ : SvmState)
    (seq bl ql fee mk tk lp mp ms ts : UInt64) (admin mint : Pubkey) (head : UInt32)
    (dec : UInt16) (tag : UInt8) (hp : SpanValid p Market.size) (_hq : SpanValid q Market.size)
    (hd : spansDisjoint p Market.size q Market.size)
    (h₀ : CPI.zeroWords p 0 (Market.size >>> 3) s₀ = .ok () s₁)
    (h₁ : Market.set_seq p seq s₁ = .ok () s₂) (h₂ : Market.set_baseLots p bl s₂ = .ok () s₃)
    (h₃ : Market.set_quoteLots p ql s₃ = .ok () s₄) (h₄ : Market.set_feeBps p fee s₄ = .ok () s₅)
    (h₅ : Market.set_makerFee p mk s₅ = .ok () s₆) (h₆ : Market.set_takerFee p tk s₆ = .ok () s₇)
    (h₇ : Market.set_lastPrice p lp s₇ = .ok () s₈) (h₈ : Market.set_markPrice p mp s₈ = .ok () s₉)
    (h₉ : Market.set_minSize p ms s₉ = .ok () s₁₀) (h₁₀ : Market.set_tickSize p ts s₁₀ = .ok () s₁₁)
    (h₁₁ : Market.set_admin p admin s₁₁ = .ok () s₁₂)
    (h₁₂ : Market.set_baseMint p mint s₁₂ = .ok () s₁₃)
    (h₁₃ : Market.set_bidsHead p head s₁₃ = .ok () s₁₄)
    (h₁₄ : Market.set_decimals p dec s₁₄ = .ok () s₁₅)
    (h₁₅ : Market.set_tag p tag s₁₅ = .ok () s₁₆) :
    Market.read s₁₆ p = { Market.zero with
      seq, baseLots := bl, quoteLots := ql, feeBps := fee, makerFee := mk, takerFee := tk,
      lastPrice := lp, markPrice := mp, minSize := ms, tickSize := ts, admin, baseMint := mint,
      bidsHead := head, decimals := dec, tag } ∧
    Market.read s₁₆ q = Market.read s₀ q ∧
    (Market.read s₁₆ p).openInterest = 0 ∧ (Market.read s₁₆ p).oracle = Pubkey.zero ∧
    (Market.read s₁₆ p).feeBps = fee := by
  svm_pres_close

private def initMarket (p : Ptr) (seq fee : UInt64) (admin : Pubkey) (tag : UInt8) :
    SolanaM Unit := do
  CPI.zeroWords p 0 (Market.size >>> 3)
  Market.set_seq p seq
  Market.set_feeBps p fee
  Market.set_admin p admin
  Market.set_tag p tag

-- The same readback after symbolic execution of a handler.
measure_struct_update private theorem market_handler (p q : Ptr) (s t : SvmState)
    (seq fee : UInt64) (admin : Pubkey) (tag : UInt8)
    (hp : SpanValid p Market.size) (_hq : SpanValid q Market.size)
    (hd : spansDisjoint p Market.size q Market.size)
    (h : initMarket p seq fee admin tag s = .ok () t) :
    Market.read t p = { Market.zero with seq, feeBps := fee, admin, tag } ∧
    Market.read t q = Market.read s q := by
  unfold initMarket at h
  svm_symexec h
  svm_pres_close

-- `svm_struct_update` on the record alone, with a literal word count.
measure_struct_update private theorem market_update (p : Ptr)
    (s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ : SvmState)
    (s₁₀ s₁₁ s₁₂ s₁₃ s₁₄ s₁₅ s₁₆ : SvmState)
    (seq bl ql fee mk tk lp mp ms ts : UInt64) (admin mint : Pubkey) (head : UInt32)
    (dec : UInt16) (tag : UInt8) (hp : SpanValid p Market.size)
    (h₀ : CPI.zeroWords p 0 43 s₀ = .ok () s₁)
    (h₁ : Market.set_seq p seq s₁ = .ok () s₂) (h₂ : Market.set_baseLots p bl s₂ = .ok () s₃)
    (h₃ : Market.set_quoteLots p ql s₃ = .ok () s₄) (h₄ : Market.set_feeBps p fee s₄ = .ok () s₅)
    (h₅ : Market.set_makerFee p mk s₅ = .ok () s₆) (h₆ : Market.set_takerFee p tk s₆ = .ok () s₇)
    (h₇ : Market.set_lastPrice p lp s₇ = .ok () s₈) (h₈ : Market.set_markPrice p mp s₈ = .ok () s₉)
    (h₉ : Market.set_minSize p ms s₉ = .ok () s₁₀) (h₁₀ : Market.set_tickSize p ts s₁₀ = .ok () s₁₁)
    (h₁₁ : Market.set_admin p admin s₁₁ = .ok () s₁₂)
    (h₁₂ : Market.set_baseMint p mint s₁₂ = .ok () s₁₃)
    (h₁₃ : Market.set_bidsHead p head s₁₃ = .ok () s₁₄)
    (h₁₄ : Market.set_decimals p dec s₁₄ = .ok () s₁₅)
    (h₁₅ : Market.set_tag p tag s₁₅ = .ok () s₁₆) :
    Market.read s₁₆ p = { Market.zero with
      seq, baseLots := bl, quoteLots := ql, feeBps := fee, makerFee := mk, takerFee := tk,
      lastPrice := lp, markPrice := mp, minSize := ms, tickSize := ts, admin, baseMint := mint,
      bidsHead := head, decimals := dec, tag } := by
  svm_struct_update

private def marketCodec : TypedStructCodec Market := svm_codec Market

-- A codec read takes the same struct-level path as `Market.read`.
measure_struct_update private theorem market_codec (p : Ptr) (s₀ s₁ s₂ s₃ : SvmState) (pre : Market)
    (seq fee : UInt64) (admin : Pubkey) (hp : SpanValid p Market.size)
    (hpre : marketCodec.read s₀ p = pre)
    (h₁ : Market.set_seq p seq s₀ = .ok () s₁) (h₂ : Market.set_feeBps p fee s₁ = .ok () s₂)
    (h₃ : Market.set_admin p admin s₂ = .ok () s₃) :
    marketCodec.read s₃ p = { pre with seq, feeBps := fee, admin } ∧
    (marketCodec.read s₃ p).openInterest = pre.openInterest := by
  svm_pres_close

-- `svm_frame_close` keeps a disjoint record across `zeroWords` and four setters.
measure_struct_update private theorem market_frame_close (p q : Ptr) (s t : SvmState)
    (seq fee : UInt64) (admin : Pubkey) (tag : UInt8)
    (hp : SpanValid p Market.size) (hq : SpanValid q Market.size)
    (hd : spansDisjoint p Market.size q Market.size)
    (h : initMarket p seq fee admin tag s = .ok () t) : Market.read t q = Market.read s q := by
  unfold initMarket at h
  svm_symexec h
  svm_frame_close

end LeanSVM.Verify.StructUpdateAuto.Bench

namespace LeanSVM.Verify.StructUpdateAuto.Tests

open Bench

private theorem bulk_readbacks (p src : Ptr) (s t u v : SvmState) (z : Int64)
    (hp : SpanValid p 120) (hs : SpanValid src 32)
    (h₁ : memcpy (p + 32) src 32 s = .ok () t)
    (h₂ : zeroBytes (p + 8) 16 t = .ok () u)
    (h₃ : storeI64 p 24 z u = .ok () v) :
    readPubkey v (p + 32) = readPubkey s src ∧
    v.readU64 (p + 16) = 0 ∧ v.readI64 (p + 24) = z ∧
    (Book.read v p).revision = (Book.read s p).revision := by
  svm_pres_close

private def handler (p src : Ptr) (v : UInt16) : SolanaM Unit := do
  memcpy (p + 32) src 32
  zeroBytes (p + 8) 16
  Book.set_flags p v

private theorem bridge (p src : Ptr) (x : UInt16) (s t : SvmState)
    (hp : SpanValid p 120) (hs : SpanValid src 32) (h : handler p src x s = .ok () t) :
    (Book.read t p).owner = readPubkey s src ∧
    (Book.read t p).total = 0 ∧ (Book.read t p).flags = x ∧ MemStackOr s t (inSpan p 120) := by
  unfold handler at h
  svm_symexec h
  svm_pres_close

private theorem handler_writes (p src : Ptr) (x : UInt16) (hp : SpanValid p 120) :
    WritesWithin (inSpan p 120) (handler p src x) := by
  unfold handler
  svm_pres_close

private theorem copy_owner_init (p src : Ptr)
    (s0 s1 s2 s3 s4 s5 s6 : SvmState)
    (tag status : UInt8) (flags : UInt16) (total : UInt64)
    (hp : SpanValid p Bench.Book.size) (hs : SpanValid src 32)
    (hd : spansDisjoint p Bench.Book.size src 32)
    (h0 : CPI.zeroWords p 0 (Bench.Book.size >>> 3) s0 = .ok () s1)
    (h1 : storeU8 p 0 tag s1 = .ok () s2)
    (h2 : storeU8 p 1 status s2 = .ok () s3)
    (h3 : storeU16 p 2 flags s3 = .ok () s4)
    (h4 : storeU64 p 8 total s4 = .ok () s5)
    (h5 : pubkeyCopy (p + Bench.Book.ownerOff) src s5 = .ok () s6) :
    Bench.Book.read s6 p =
      ⟨tag, status, flags, 0, total, 0, 0, readPubkey s0 src, Pubkey.zero, 0, 0, 0⟩ ∧
    MemStackOr s0 s6 (inSpan p Bench.Book.size) := by
  have hd' : spansDisjoint (p + Bench.Book.ownerOff) 32 src 32 :=
    spansDisjoint_sub_left hp (by decide) hd
  have hs32 : SpanValid src 32 := hs
  have hcopy : s6 = writePubkey s5 (p + Bench.Book.ownerOff) (readPubkey s5 src) := by
    have hDstNW : (p + Bench.Book.ownerOff).toNat + 32 ≤ 2 ^ 64 :=
      (hp.field_noWrap (by decide)).2.1
    have hSrcNW : src.toNat + 32 ≤ 2 ^ 64 := Nat.le_of_lt hs32.2
    exact (pubkeyCopy_ok_iff (p + Bench.Book.ownerOff) src s5 s6 hd' hDstNW hSrcNW).mp h5
  have hsrc : readPubkey s5 src = readPubkey s0 src := by
    have hsEq : AccMemUnchanged s0 s5 src 32 := by
      svm_pres_close
    exact WireAuto.readPubkey_of_unchanged hs32 hsEq
  have hread :
      Bench.Book.read s6 p =
        ⟨tag, status, flags, 0, total, 0, 0, readPubkey s5 src, Pubkey.zero, 0, 0, 0⟩ := by
    have h0' : Bench.Book.read s1 p = Bench.Book.zero := Bench.Book.zeroWords_read p hp h0
    have h1' : Bench.Book.set_tag p tag s1 = .ok () s2 := by
      simpa [Bench.Book.set_tag] using h1
    have hTag : Bench.Book.read s2 p = { Bench.Book.zero with tag := tag } := by
      simpa [h0'] using Bench.Book.set_tag_read p tag hp h1'
    have h2' : Bench.Book.set_status p status s2 = .ok () s3 := by
      simpa [Bench.Book.set_status] using h2
    have hStatus : Bench.Book.read s3 p = { Bench.Book.zero with tag := tag, status := status } := by
      simpa [hTag] using Bench.Book.set_status_read p status hp h2'
    have h3' : Bench.Book.set_flags p flags s3 = .ok () s4 := by
      simpa [Bench.Book.set_flags] using h3
    have hFlags :
        Bench.Book.read s4 p = { Bench.Book.zero with tag := tag, status := status, flags := flags } := by
      simpa [hStatus] using Bench.Book.set_flags_read p flags hp h3'
    have h4' : Bench.Book.set_total p total s4 = .ok () s5 := by
      simpa [Bench.Book.set_total] using h4
    have hTotal :
        Bench.Book.read s5 p =
          { Bench.Book.zero with tag := tag, status := status, flags := flags, total := total } := by
      simpa [hFlags] using Bench.Book.set_total_read p total hp h4'
    have h5' : Bench.Book.set_owner p (readPubkey s5 src) s5 = .ok () s6 := by
      simpa [Bench.Book.set_owner] using
        (storePubkeyAt_ok_iff p Bench.Book.ownerOff (readPubkey s5 src) s5 s6).mpr hcopy
    simpa [hTotal, Bench.Book.zero] using Bench.Book.set_owner_read p (readPubkey s5 src) hp h5'
  have hframe : MemStackOr s0 s6 (inSpan p Bench.Book.size) := by
    have _ := hd'
    have _ := hs32
    svm_pres_close
  exact ⟨by simpa [hsrc] using hread, hframe⟩

end LeanSVM.Verify.StructUpdateAuto.Tests

namespace LeanSVM.Verify.StructUpdateAuto.Tests

private structure SignedRecord where
  net : Int64
  tag : UInt8

private theorem custom_codec (c : TypedStructCodec SignedRecord) (p : Ptr) (s t : SvmState)
    (pre : SignedRecord) (n : Int64) (hv : SpanValid p 9) (hpre : c.read s p = pre)
    (net : ∀ s p, (c.read s p).net = s.readI64 (p + 0))
    (tag : ∀ s p, (c.read s p).tag = s.readU8 (p + 8))
    (h : storeI64 p 0 n s = .ok () t) :
    c.read t p = { pre with net := n } := by
  svm_struct_update using [net, tag]

private theorem subframes (p q : Ptr) (s t u v : SvmState) (f : SolanaM Unit)
    (hp : SpanValid p 120) (_hq : SpanValid q 1) (hd : spansDisjoint p 120 q 1)
    (h : Bench.Book.set_flags p 7 s = .ok () t)
    (hw : WritesWithin (inSpan q 1) f) (hr : f t = .ok () u)
    (hf : MemStackOr u v (inSpan q 1)) :
    (Bench.Book.read v p).flags = 7 ∧ (Bench.Book.read v p).revision = (Bench.Book.read s p).revision := by
  svm_pres_close

private theorem reversed_writes (p : Ptr) (s t u : SvmState) (v : UInt8) (w : UInt64)
    (_hp : SpanValid p 16) (h₁ : (.ok () t : SvmStep Unit) = storeU8 p 0 v s)
    (h₂ : t.writeU64 (p + 8) w = u) : u.readU8 p = v ∧ u.readU64 (p + 8) = w := by
  svm_pres_close

example (p : Ptr) (s t : SvmState) (x : UInt8)
    (_hp : SpanValid p 120) (_h : storeU8 p 9 x s = .ok () t) :
    True := by
  fail_if_success
    have : t.readU64 (p + 8) = s.readU64 (p + 8) := by svm_struct_update
  trivial

example (p src : Ptr) (s0 s1 s2 s3 s4 s5 s6 : SvmState)
    (tag status : UInt8) (flags : UInt16) (total : UInt64)
    (hp : SpanValid p Bench.Book.size) (_hs : SpanValid src 32)
    (hd : spansDisjoint p Bench.Book.size src 32)
    (_h0 : CPI.zeroWords p 0 (Bench.Book.size >>> 3) s0 = .ok () s1)
    (_h1 : storeU8 p 0 tag s1 = .ok () s2)
    (_h2 : storeU8 p 1 status s2 = .ok () s3)
    (_h3 : storeU16 p 2 flags s3 = .ok () s4)
    (_h4 : storeU64 p 8 total s4 = .ok () s5)
    (_h5 : pubkeyCopy (p + Bench.Book.ownerOff) src s5 = .ok () s6) :
    True := by
  have hd' : spansDisjoint (p + Bench.Book.ownerOff) 32 src 32 :=
    spansDisjoint_sub_left hp (by decide) hd
  have _ := hd'
  fail_if_success
    have : (Bench.Book.read s6 p).owner = readPubkey s0 (src + 8) := by
      svm_struct_init
  trivial

end LeanSVM.Verify.StructUpdateAuto.Tests

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.StructUpdateAuto."

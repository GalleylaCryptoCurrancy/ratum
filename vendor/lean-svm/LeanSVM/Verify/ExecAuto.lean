import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedProgram
import LeanSVM.Verify.MathSpecs
import LeanSVM.Verify.Hygiene

/-!
Forward symbolic execution of `SolanaM`. Build a successful run and its postcondition
with `ExecOk`, or compose successful runs with a memory frame and a fixed stack pointer
using `ExecFramed`. Use `svm_step` and `svm_exec` for linear symbolic execution.
-/

namespace LeanSVM.Verify.ExecAuto

open LeanSVM LeanSVM.Verify MathSpecs SvmPeel

/-- A successful run from a known initial state, with a postcondition on its result and state. -/
def ExecOk {α : Type} (m : SolanaM α) (s : SvmState) (P : α → SvmState → Prop) : Prop :=
  ∃ r s', m s = .ok r s' ∧ P r s'

/-- A successful run whose writes are confined to stack memory or `W`, with a fixed stack pointer. -/
def ExecFramed {α : Type} (m : SolanaM α) (s : SvmState) (W : Ptr → Prop)
    (P : α → SvmState → Prop) : Prop :=
  ExecOk m s fun r s' => MemStackOr s s' W ∧ s'.stackSp = s.stackSp ∧ P r s'

namespace ExecOk

variable {α β : Type} {m n : SolanaM α} {s : SvmState}
  {P Q : α → SvmState → Prop} {R : β → SvmState → Prop} {f : α → SolanaM β}

theorem of_eq {a : α} {s' : SvmState} (h : m s = .ok a s') (hp : P a s') : ExecOk m s P :=
  ⟨a, s', h, hp⟩

theorem pure {a : α} (h : P a s) : ExecOk (Pure.pure a) s P :=
  of_eq rfl h

theorem bind (hm : ExecOk m s P) (hf : ∀ a s', P a s' → ExecOk (f a) s' R) :
    ExecOk (m >>= f) s R := by
  obtain ⟨a, s', ha, hp⟩ := hm
  obtain ⟨b, s'', hb, hr⟩ := hf a s' hp
  exact of_eq ((bind_ok_iff m f b s s'').mpr ⟨a, s', ha, hb⟩) hr

theorem congr (h : m s = n s) (hm : ExecOk m s P) : ExecOk n s P := by
  obtain ⟨a, s', ha, hp⟩ := hm
  exact of_eq (h.symm.trans ha) hp

theorem mono (h : ExecOk m s P) (hp : ∀ a s', P a s' → Q a s') : ExecOk m s Q := by
  obtain ⟨a, s', ha, hP⟩ := h
  exact of_eq ha (hp a s' hP)

theorem ite_true {c : Prop} [Decidable c] (hc : c) (h : ExecOk m s P) :
    ExecOk (if c then m else n) s P := by
  rwa [ite_eq_left hc]

theorem ite_false {c : Prop} [Decidable c] (hc : ¬ c) (h : ExecOk n s P) :
    ExecOk (if c then m else n) s P := by
  rwa [ite_eq_right hc]

theorem ite {c : Prop} [Decidable c] (ht : c → ExecOk m s P) (hf : ¬ c → ExecOk n s P) :
    ExecOk (if c then m else n) s P := by
  by_cases hc : c
  · exact ite_true hc (ht hc)
  · exact ite_false hc (hf hc)

theorem dite {c : Prop} [Decidable c] {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ hc, ExecOk (t hc) s P) (hf : ∀ hc, ExecOk (e hc) s P) :
    ExecOk (if hc : c then t hc else e hc) s P := by
  by_cases hc : c
  · rw [dite_eq_left hc]
    exact ht hc
  · rw [dite_eq_right hc]
    exact hf hc

theorem require {c : Bool} {err : UInt64} {P : Unit → SvmState → Prop}
    (hc : c = true) (h : P () s) : ExecOk (SolanaM.require c err) s P :=
  of_eq (require_succeeds c err s hc) h

/-- A `PureOp` may fail. A success equation at any post-state suffices to recover the initial state. -/
theorem of_pureOp [hm : PureOp m] {a : α} {s' : SvmState}
    (h : m s = .ok a s') (hp : P a s) : ExecOk m s P := by
  cases hm.pureM s a s' h
  exact of_eq h hp

/-- Continue a bind at the exact result and state of its first action. -/
theorem bind_of_eq {a : α} {s' : SvmState} (h : m s = .ok a s') (hf : ExecOk (f a) s' R) :
    ExecOk (m >>= f) s R := by
  obtain ⟨b, s'', hb, hr⟩ := hf
  exact of_eq ((bind_ok_iff m f b s s'').mpr ⟨a, s', h, hb⟩) hr

end ExecOk

namespace ExecFramed

variable {α β : Type} {m : SolanaM α} {s : SvmState}
  {W V : Ptr → Prop} {P Q : α → SvmState → Prop} {R : β → SvmState → Prop} {f : α → SolanaM β}

theorem toExecOk (h : ExecFramed m s W P) : ExecOk m s P :=
  ExecOk.mono h fun _ _ hp => hp.2.2

theorem of_eq {a : α} {s' : SvmState} (h : m s = .ok a s')
    (hmem : MemStackOr s s' W) (hsp : s'.stackSp = s.stackSp) (hp : P a s') :
    ExecFramed m s W P :=
  ExecOk.of_eq h ⟨hmem, hsp, hp⟩

theorem of_writesWithin (hm : ExecOk m s P) (hw : WritesWithin W m) (hs : PreservesStackSp m) :
    ExecFramed m s W P := by
  obtain ⟨a, s', h, hp⟩ := hm
  exact of_eq h (MemStackOr.of_acc_writesWithin hw h) (hs s a s' h) hp

theorem pure {a : α} (h : P a s) : ExecFramed (Pure.pure a) s W P :=
  of_eq rfl (MemStackOr.refl s W) rfl h

theorem mono (h : ExecFramed m s W P) (hp : ∀ a s', P a s' → Q a s') : ExecFramed m s W Q :=
  ExecOk.mono h fun a s' ⟨hw, hs, hP⟩ => ⟨hw, hs, hp a s' hP⟩

theorem bind (hm : ExecFramed m s W P) (hf : ∀ a s', P a s' → ExecFramed (f a) s' W R) :
    ExecFramed (m >>= f) s W R :=
  ExecOk.bind hm fun a s' ⟨hmem, hsp, hp⟩ =>
    ExecOk.mono (hf a s' hp) fun _ _ ⟨hmem', hsp', hr⟩ => ⟨hmem.trans_same hmem', hsp'.trans hsp, hr⟩

theorem weaken (h : ExecFramed m s W P) (hSub : ∀ x, W x → V x) : ExecFramed m s V P :=
  ExecOk.mono h fun _ _ ⟨hw, hs, hp⟩ => ⟨hw.weaken hSub, hs, hp⟩

theorem bind_union (hm : ExecFramed m s W P) (hf : ∀ a s', P a s' → ExecFramed (f a) s' V R) :
    ExecFramed (m >>= f) s (fun x => W x ∨ V x) R :=
  bind (hm.weaken fun _ => Or.inl) fun a s' hp => (hf a s' hp).weaken fun _ => Or.inr

theorem of_pureOp [PureOp m] {a : α} {s' : SvmState}
    (h : m s = .ok a s') (hp : P a s) : ExecFramed m s W P :=
  ExecOk.of_pureOp h ⟨MemStackOr.refl s W, rfl, hp⟩

theorem require {c : Bool} {err : UInt64} {P : Unit → SvmState → Prop}
    (hc : c = true) (hp : P () s) : ExecFramed (SolanaM.require c err) s W P :=
  of_pureOp (require_succeeds c err s hc) hp

theorem ite {c : Prop} [Decidable c] {t e : SolanaM α}
    (ht : c → ExecFramed t s W P) (hf : ¬ c → ExecFramed e s W P) :
    ExecFramed (if c then t else e) s W P :=
  ExecOk.ite ht hf

/-- Recover any initial stack budget directly from the fixed stack pointer. -/
theorem stackRoom {need : Nat} (h : ExecFramed m s W P) (hr : StackRoom s need) :
    ExecFramed m s W (fun r s' => P r s' ∧ StackRoom s' need) :=
  ExecOk.mono h fun _ _ ⟨hw, hs, hp⟩ => ⟨hw, hs, hp, by simpa only [StackRoom, hs] using hr⟩

end ExecFramed

/-! ### Exact memory steps -/

theorem exec_rawLoadU8 (p : Ptr) (s : SvmState) :
    ExecFramed (rawLoadU8 p) s (fun _ => False) (fun r s' => r = s.readU8 p ∧ s' = s) :=
  ExecFramed.of_pureOp rfl ⟨rfl, rfl⟩

theorem exec_loadU8 (base off : UInt64) (s : SvmState) :
    ExecFramed (loadU8 base off) s (fun _ => False)
      (fun r s' => r = s.readU8 (base + off) ∧ s' = s) :=
  exec_rawLoadU8 (base + off) s

theorem exec_rawLoadU16 (p : Ptr) (s : SvmState) :
    ExecFramed (rawLoadU16 p) s (fun _ => False) (fun r s' => r = s.readU16 p ∧ s' = s) :=
  ExecFramed.of_pureOp rfl ⟨rfl, rfl⟩

theorem exec_loadU16 (base off : UInt64) (s : SvmState) :
    ExecFramed (loadU16 base off) s (fun _ => False)
      (fun r s' => r = s.readU16 (base + off) ∧ s' = s) :=
  exec_rawLoadU16 (base + off) s

theorem exec_rawLoadU32 (p : Ptr) (s : SvmState) :
    ExecFramed (rawLoadU32 p) s (fun _ => False) (fun r s' => r = s.readU32 p ∧ s' = s) :=
  ExecFramed.of_pureOp rfl ⟨rfl, rfl⟩

theorem exec_loadU32 (base off : UInt64) (s : SvmState) :
    ExecFramed (loadU32 base off) s (fun _ => False)
      (fun r s' => r = s.readU32 (base + off) ∧ s' = s) :=
  exec_rawLoadU32 (base + off) s

theorem exec_rawLoadU64 (p : Ptr) (s : SvmState) :
    ExecFramed (rawLoadU64 p) s (fun _ => False) (fun r s' => r = s.readU64 p ∧ s' = s) :=
  ExecFramed.of_pureOp rfl ⟨rfl, rfl⟩

theorem exec_loadU64 (base off : UInt64) (s : SvmState) :
    ExecFramed (loadU64 base off) s (fun _ => False)
      (fun r s' => r = s.readU64 (base + off) ∧ s' = s) :=
  exec_rawLoadU64 (base + off) s

theorem exec_rawStoreU8 (p : Ptr) (v : UInt8) (s : SvmState) :
    ExecFramed (rawStoreU8 p v) s (inSpan p 1)
      (fun _ s' => s' = s.writeU8 p v ∧ s'.readU8 p = v) :=
  ExecFramed.of_eq rfl (MemStackOr.of_acc_writesWithin (WritesWithin.rawStoreU8 p v) rfl) rfl
    ⟨rfl, readU8_writeU8_same s p v⟩

theorem exec_storeU8 (base off : UInt64) (v : UInt8) (s : SvmState) :
    ExecFramed (storeU8 base off v) s (inSpan (base + off) 1)
      (fun _ s' => s' = s.writeU8 (base + off) v ∧ s'.readU8 (base + off) = v) :=
  exec_rawStoreU8 (base + off) v s

theorem exec_rawStoreU16 (p : Ptr) (v : UInt16) (s : SvmState) (h : p.toNat + 2 ≤ 2 ^ 64) :
    ExecFramed (rawStoreU16 p v) s (inSpan p 2)
      (fun _ s' => s' = s.writeU16 p v ∧ s'.readU16 p = v) :=
  ExecFramed.of_eq rfl (MemStackOr.of_acc_writesWithin (WritesWithin.rawStoreU16 p v h) rfl) rfl
    ⟨rfl, readU16_writeU16_same s p v⟩

theorem exec_storeU16 (base off : UInt64) (v : UInt16) (s : SvmState)
    (h : (base + off).toNat + 2 ≤ 2 ^ 64) :
    ExecFramed (storeU16 base off v) s (inSpan (base + off) 2)
      (fun _ s' => s' = s.writeU16 (base + off) v ∧ s'.readU16 (base + off) = v) :=
  exec_rawStoreU16 (base + off) v s h

theorem exec_rawStoreU32 (p : Ptr) (v : UInt32) (s : SvmState) (h : p.toNat + 4 ≤ 2 ^ 64) :
    ExecFramed (rawStoreU32 p v) s (inSpan p 4)
      (fun _ s' => s' = s.writeU32 p v ∧ s'.readU32 p = v) :=
  ExecFramed.of_eq rfl (MemStackOr.of_acc_writesWithin (WritesWithin.rawStoreU32 p v h) rfl) rfl
    ⟨rfl, readU32_writeU32_same s p v⟩

theorem exec_storeU32 (base off : UInt64) (v : UInt32) (s : SvmState)
    (h : (base + off).toNat + 4 ≤ 2 ^ 64) :
    ExecFramed (storeU32 base off v) s (inSpan (base + off) 4)
      (fun _ s' => s' = s.writeU32 (base + off) v ∧ s'.readU32 (base + off) = v) :=
  exec_rawStoreU32 (base + off) v s h

theorem exec_rawStoreU64 (p : Ptr) (v : UInt64) (s : SvmState) (h : p.toNat + 8 ≤ 2 ^ 64) :
    ExecFramed (rawStoreU64 p v) s (inSpan p 8)
      (fun _ s' => s' = s.writeU64 p v ∧ s'.readU64 p = v) :=
  ExecFramed.of_eq rfl (MemStackOr.of_acc_writesWithin (WritesWithin.rawStoreU64 p v h) rfl) rfl
    ⟨rfl, SvmState.readU64_writeU64_same s p v⟩

theorem exec_storeU64 (base off : UInt64) (v : UInt64) (s : SvmState)
    (h : (base + off).toNat + 8 ≤ 2 ^ 64) :
    ExecFramed (storeU64 base off v) s (inSpan (base + off) 8)
      (fun _ s' => s' = s.writeU64 (base + off) v ∧ s'.readU64 (base + off) = v) :=
  exec_rawStoreU64 (base + off) v s h

theorem exec_loadPubkey (base off : UInt64) (s : SvmState) :
    ExecFramed (loadPubkeyAt base off) s (fun _ => False)
      (fun r s' => r = readPubkey s (base + off) ∧ s' = s) :=
  ExecFramed.of_eq ((loadPubkeyAt_ok_iff base off _ s s).mpr ⟨rfl, rfl⟩)
    (MemStackOr.refl s _) rfl ⟨rfl, rfl⟩

private theorem storePubkeyAt_eq (base off : UInt64) (v : Pubkey) (s : SvmState) :
    storePubkeyAt base off v s = .ok () (writePubkey s (base + off) v) := by
  simp only [storePubkeyAt, storeU64, rawStoreU64, Bind.bind, SolanaM.bind, writePubkey, u64_add_assoc]

theorem exec_storePubkey (base off : UInt64) (v : Pubkey) (s : SvmState)
    (h : (base + off).toNat + 32 ≤ 2 ^ 64) :
    ExecFramed (storePubkeyAt base off v) s (inSpan (base + off) 32)
      (fun _ s' => s' = writePubkey s (base + off) v ∧ readPubkey s' (base + off) = v) :=
  ExecFramed.of_eq (storePubkeyAt_eq base off v s)
    (fun x hx => mem_writePubkey_outside_span s (base + off) x v h (fun hw => hx (Or.inr hw))) rfl
    ⟨rfl, readPubkey_writePubkey_same s (base + off) v h⟩

/-- Copying from a disjoint source reads the original key, since the runtime interleaves loads and stores. -/
theorem exec_pubkeyCopy (dst src : Ptr) (s : SvmState) (hDisj : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64) :
    ExecFramed (pubkeyCopy dst src) s (inSpan dst 32)
      (fun _ s' => s' = writePubkey s dst (readPubkey s src) ∧ readPubkey s' dst = readPubkey s src) := by
  have hok := (pubkeyCopy_ok_iff dst src s _ hDisj hd hs).mpr rfl
  exact ExecFramed.of_eq hok (MemStackOr.of_acc_writesWithin (WritesWithin.pubkeyCopy dst src hd) hok)
    rfl ⟨rfl, readPubkey_writePubkey_same s dst _ hd⟩

private theorem zeroWords_total (base : Ptr) (n : Nat) :
    ∀ off count s, count.toNat = n → ExecOk (CPI.zeroWords base off count) s (fun _ _ => True) := by
  induction n with
  | zero =>
    intro off count s hn
    have h : count = 0 := UInt64.toNat_inj.mp hn
    subst count
    rw [CPI.zeroWords.eq_def]
    simp only [beq_self_eq_true, ↓reduceDIte]
    exact ExecOk.pure trivial
  | succ n ih =>
    intro off count s hn
    have hne : (count == 0) = false :=
      beq_false_of_ne (fun h => by subst count; exact Nat.noConfusion hn)
    have hOne : (1 : UInt64).toNat = 1 := rfl
    have hSub : (count - 1).toNat = n := by
      rw [u64_sub_toNat_noWrap (by omega), hOne, hn]
      omega
    rw [CPI.zeroWords.eq_def]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    exact ExecOk.bind_of_eq (show storeU64 base off 0 s = .ok () (s.writeU64 (base + off) 0) from rfl)
      (ih (off + 8) (count - 1) _ hSub)

theorem exec_zeroWords (base off count : UInt64) (s : SvmState)
    (h : base.toNat + off.toNat + count.toNat * 8 < 2 ^ 64) :
    ExecFramed (CPI.zeroWords base off count) s (inSpanNat (base + off) (count.toNat * 8))
      (fun _ s' =>
        (∀ x, inSpanNat (base + off) (count.toNat * 8) x → s'.readU8 x = 0) ∧
        (∀ p : Ptr, (base + off).toNat ≤ p.toNat → p.toNat + 8 ≤ (base + off).toNat + count.toNat * 8 →
          s'.readU64 p = 0)) := by
  obtain ⟨u, s', hok, _⟩ := zeroWords_total base count.toNat off count s rfl
  cases u
  have ⟨hsp, hzero, hout⟩ := CPI.zeroWords_exact base off count s s' h hok
  have hAddr := u64_add_toNat_noWrap (a := base) (b := off) (by omega)
  have hByte : ∀ x, inSpanNat (base + off) (count.toNat * 8) x → s'.mem x = 0 := by
    intro x ⟨hlo, hhi⟩
    rw [hAddr] at hlo hhi
    exact hzero x hlo hhi
  refine ExecFramed.of_eq hok (fun x hx => ?_) hsp ⟨hByte, ?_⟩
  · apply hout x
    have hw : ¬ inSpanNat (base + off) (count.toNat * 8) x := fun hw => hx (Or.inr hw)
    unfold inSpanNat at hw
    rw [hAddr] at hw
    omega
  · intro p hlo hhi
    have hEnd : p.toNat + 8 ≤ 2 ^ 64 := by rw [hAddr] at hhi; omega
    calc
      s'.readU64 p = ({ s' with mem := fun _ => 0 } : SvmState).readU64 p :=
        readU64_eq_of_mem_agree hEnd (fun x ⟨hxLo, hxHi⟩ => hByte x ⟨by omega, by omega⟩)
      _ = 0 := by
        dsimp only [SvmState.readU64, SvmState.readU32, SvmState.readU16, SvmState.readU8]
        decide

/-! ### Checked arithmetic and stack budgets -/

theorem exec_checkedAdd64 (a b : UInt64) (s : SvmState) (h : a.toNat + b.toNat < 2 ^ 64) :
    ExecFramed (checkedAdd64 a b) s (fun _ => False)
      (fun r s' => r = a + b ∧ r.toNat = a.toNat + b.toNat ∧ s' = s) :=
  ExecFramed.of_pureOp (checkedAdd64_succeeds a b s h) ⟨rfl, u64_add_toNat_noWrap h, rfl⟩

theorem exec_checkedSub64 (a b err : UInt64) (s : SvmState) (h : b.toNat ≤ a.toNat) :
    ExecFramed (checkedSub64 a b err) s (fun _ => False)
      (fun r s' => r = a - b ∧ r.toNat = a.toNat - b.toNat ∧ s' = s) :=
  ExecFramed.of_pureOp (checkedSub64_succeeds a b err s h) ⟨rfl, u64_sub_toNat_noWrap h, rfl⟩

theorem exec_checkedMul64 (a b : UInt64) (s : SvmState) (h : a.toNat * b.toNat < 2 ^ 64) :
    ExecFramed (checkedMul64 a b) s (fun _ => False)
      (fun r s' => r = a * b ∧ r.toNat = a.toNat * b.toNat ∧ s' = s) := by
  have hok := checkedMul64_succeeds a b s h
  have ⟨_, _, hNat, _⟩ := (checkedMul64_ok_iff a b (a * b) s s).mp hok
  exact ExecFramed.of_pureOp hok ⟨rfl, hNat, rfl⟩

theorem exec_addU64At (base off delta : UInt64) (s : SvmState)
    (h : (s.readU64 (base + off)).toNat + delta.toNat < 2 ^ 64)
    (hSpan : (base + off).toNat + 8 ≤ 2 ^ 64) :
    ExecFramed (addU64At base off delta) s (inSpan (base + off) 8)
      (fun r s' => r = s.readU64 (base + off) + delta ∧
        r.toNat = (s.readU64 (base + off)).toNat + delta.toNat ∧
        s' = s.writeU64 (base + off) r ∧ s'.readU64 (base + off) = r) := by
  have hn := u64_add_toNat_noWrap h
  have hok := (addU64At_ok_iff base off delta _ s _).mpr ⟨h, rfl, hn, rfl⟩
  exact ExecFramed.of_eq hok
    (MemStackOr.of_acc_writesWithin (WritesWithin.addU64At base off delta hSpan) hok)
    rfl ⟨rfl, hn, rfl, SvmState.readU64_writeU64_same s (base + off) _⟩

theorem exec_subU64At (base off delta err : UInt64) (s : SvmState)
    (h : delta.toNat ≤ (s.readU64 (base + off)).toNat)
    (hSpan : (base + off).toNat + 8 ≤ 2 ^ 64) :
    ExecFramed (subU64At base off delta err) s (inSpan (base + off) 8)
      (fun r s' => r = s.readU64 (base + off) - delta ∧
        r.toNat = (s.readU64 (base + off)).toNat - delta.toNat ∧
        s' = s.writeU64 (base + off) r ∧ s'.readU64 (base + off) = r) := by
  have hn := u64_sub_toNat_noWrap h
  have hok := (subU64At_ok_iff base off delta err _ s _).mpr ⟨h, rfl, hn, rfl⟩
  exact ExecFramed.of_eq hok
    (MemStackOr.of_acc_writesWithin (WritesWithin.subU64At base off delta err hSpan) hok)
    rfl ⟨rfl, hn, rfl, SvmState.readU64_writeU64_same s (base + off) _⟩

/-- The 128-bit path can consume eight bytes. `need` is the budget guaranteed after the call. -/
theorem exec_mulDiv64 (a b d : UInt64) (s : SvmState) {need : Nat}
    (hd : d ≠ 0) (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (hr : StackRoom s (need + 8)) :
    ExecOk (Math.mulDiv64 a b d) s (fun q s' =>
      q.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧
      MemStackOr s s' (fun _ => False) ∧
      (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧ StackRoom s' need) := by
  have hRoom : StackRoom s 8 := hr.mono (by omega)
  obtain ⟨q, s', hok, hval, hsp, _⟩ := Math.mulDiv64_succeeds a b d s hd hq hRoom.1
  have hmem := WritesWithin.mulDiv64_stack_frame a b d q s s' hRoom.1 hRoom.2 hok
  exact ExecOk.of_eq hok
    ⟨hval, MemStackOr.of_stack_writes _ hmem, hsp, (StackStep.of_mulDiv hRoom hsp).room_after hr⟩

theorem exec_mulDiv64Ceil (a b d : UInt64) (s : SvmState) {need : Nat}
    (hd : d ≠ 0) (hq : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (hr : StackRoom s (need + 8)) :
    ExecOk (Math.mulDiv64Ceil a b d) s (fun q s' =>
      q.toNat = ceilMulDiv a.toNat b.toNat d.toNat ∧
      MemStackOr s s' (fun _ => False) ∧
      (s'.stackSp = s.stackSp ∨ s'.stackSp = s.stackSp - 8) ∧ StackRoom s' need) := by
  have hRoom : StackRoom s 8 := hr.mono (by omega)
  obtain ⟨q, s', hok, hval, _, hstep, hmem, _⟩ := mulDiv64Ceil_succeeds_full a b d s hd hq hRoom
  have ⟨_, _, hsp, _⟩ := Math.mulDiv64Ceil_ok_spec a b d q s s' hRoom.1 hok
  exact ExecOk.of_eq hok ⟨hval, MemStackOr.of_stack_writes _ hmem, hsp, hstep.room_after hr⟩

/-! ### Forward loop induction -/

private theorem exec_forRangeAux {α : Type} {body : Nat → α → SolanaM α}
    {I : Nat → α → SvmState → Prop} {i n : Nat} {a : α} {s : SvmState}
    (hInit : I i a s)
    (hBody : ∀ j a st, i ≤ j → j < i + n → I j a st → ExecOk (body j a) st (I (j + 1))) :
    ExecOk (forRangeAux body i n a) s (I (i + n)) := by
  induction n generalizing i a s with
  | zero => exact ExecOk.pure hInit
  | succ n ih =>
    rw [forRangeAux]
    apply ExecOk.bind (hBody i a s (Nat.le_refl _) (by omega) hInit)
    intro a' s' hI
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact ih hI fun j a st hlo hhi => hBody j a st (by omega) (by omega)

/-- Totality for bounded loops with an arbitrary accumulator and state invariant. -/
theorem ExecOk.forRange {α : Type} {n : Nat} {body : Nat → α → SolanaM α}
    {init : α} {s : SvmState} {I : Nat → α → SvmState → Prop}
    (hInit : I 0 init s)
    (hBody : ∀ i a st, i < n → I i a st → ExecOk (body i a) st (I (i + 1))) :
    ExecOk (LeanSVM.Verify.forRange n body init) s (I n) := by
  simpa only [LeanSVM.Verify.forRange, Nat.zero_add] using
    (exec_forRangeAux hInit fun i a st _ hi => hBody i a st (by omega))

/-- Use an index-dependent budget for a loop whose body can allocate stack space. -/
theorem exec_forRange_budgeted {α : Type} {n : Nat} {body : Nat → α → SolanaM α}
    {init : α} {s : SvmState} {W : Ptr → Prop} {room : Nat → Nat} {I : Nat → α → SvmState → Prop}
    (hInit : I 0 init s) (hRoom : StackRoom s (room 0))
    (hBody : ∀ i a st, i < n → I i a st → StackRoom st (room i) →
      ExecOk (body i a) st (fun r st' => MemStackOr st st' W ∧ I (i + 1) r st' ∧ StackRoom st' (room (i + 1)))) :
    ExecOk (forRange n body init) s (fun r st => MemStackOr s st W ∧ I n r st ∧ StackRoom st (room n)) := by
  apply ExecOk.forRange (I := fun i a st => MemStackOr s st W ∧ I i a st ∧ StackRoom st (room i))
  · exact ⟨MemStackOr.refl s W, hInit, hRoom⟩
  · intro i a st hi ⟨hmem, hI, hr⟩
    exact ExecOk.mono (hBody i a st hi hI hr) fun _ _ ⟨hmem', hp⟩ => ⟨hmem.trans_same hmem', hp⟩

theorem exec_forU64_budgeted {α : Type} {start count : UInt64} {body : UInt64 → α → SolanaM α}
    {init : α} {s : SvmState} {W : Ptr → Prop} {room : Nat → Nat} {I : Nat → α → SvmState → Prop}
    (hInit : I 0 init s) (hRoom : StackRoom s (room 0))
    (hBody : ∀ i a st, i < count.toNat → I i a st → StackRoom st (room i) →
      ExecOk (body (start + UInt64.ofNat i) a) st
        (fun r st' => MemStackOr st st' W ∧ I (i + 1) r st' ∧ StackRoom st' (room (i + 1)))) :
    ExecOk (forU64 start count body init) s
      (fun r st => MemStackOr s st W ∧ I count.toNat r st ∧ StackRoom st (room count.toNat)) :=
  exec_forRange_budgeted hInit hRoom hBody

/-- Forward induction with a common write footprint and a reusable stack budget. -/
theorem exec_forRange {α : Type} {n : Nat} {body : Nat → α → SolanaM α}
    {init : α} {s : SvmState} {W : Ptr → Prop} {need : Nat} {I : Nat → α → SvmState → Prop}
    (hInit : I 0 init s) (hRoom : StackRoom s need)
    (hBody : ∀ i a st, i < n → I i a st → StackRoom st need → ExecFramed (body i a) st W (I (i + 1))) :
    ExecFramed (forRange n body init) s W (fun r st => I n r st ∧ StackRoom st need) := by
  refine ExecOk.mono (exec_forRange_budgeted (W := W) (room := fun _ => need)
    (I := fun i a st => st.stackSp = s.stackSp ∧ I i a st) ⟨rfl, hInit⟩ hRoom ?_) ?_
  · intro i a st hi ⟨hs, hI⟩ hr
    exact ExecOk.mono ((hBody i a st hi hI hr).stackRoom hr) fun _ _ ⟨hmem, hsp, hp⟩ =>
      ⟨hmem, ⟨hsp.trans hs, hp.1⟩, hp.2⟩
  · intro _ _ ⟨hmem, ⟨hsp, hI⟩, hr⟩
    exact ⟨hmem, hsp, hI, hr⟩

/-- The invariant is indexed by the iteration count. The body receives the runtime `UInt64` index. -/
theorem exec_forU64 {α : Type} {start count : UInt64} {body : UInt64 → α → SolanaM α}
    {init : α} {s : SvmState} {W : Ptr → Prop} {need : Nat} {I : Nat → α → SvmState → Prop}
    (hInit : I 0 init s) (hRoom : StackRoom s need)
    (hBody : ∀ i a st, i < count.toNat → I i a st → StackRoom st need →
      ExecFramed (body (start + UInt64.ofNat i) a) st W (I (i + 1))) :
    ExecFramed (forU64 start count body init) s W (fun r st => I count.toNat r st ∧ StackRoom st need) :=
  exec_forRange hInit hRoom hBody

/-! ### Typed accessor composition -/

/-- Lift a generated getter's `get_*_ok_iff` or a whole-record reader (`project := id`). -/
theorem exec_readStruct {α β : Type} (codec : TypedStructCodec α) (project : α → β)
    {base : Ptr} {s : SvmState} {m : SolanaM β}
    (h : ∀ r s', m s = .ok r s' ↔ r = project (codec.read s base) ∧ s' = s) :
    ExecFramed m s (fun _ => False) (fun r s' => r = project (codec.read s base) ∧ s' = s) :=
  ExecFramed.of_eq ((h _ s).mpr ⟨rfl, rfl⟩) (MemStackOr.refl s _) rfl ⟨rfl, rfl⟩

/-- Combine a setter's forward step with its generated `read_after_set_*` theorem. -/
theorem exec_writeField {α : Type} (codec : TypedStructCodec α) (update : α → α)
    {base : Ptr} {s : SvmState} {m : SolanaM Unit} {off width : UInt64} {P : Unit → SvmState → Prop}
    (h : ExecFramed m s (inSpan (base + off) width) P)
    (hRead : ∀ s', m s = .ok () s' → codec.read s' base = update (codec.read s base)) :
    ExecFramed m s (inSpan (base + off) width)
      (fun u s' => codec.read s' base = update (codec.read s base) ∧ P u s') := by
  obtain ⟨u, s', hok, hmem, hsp, hp⟩ := h
  cases u
  exact ExecFramed.of_eq hok hmem hsp ⟨hRead s' hok, hp⟩

/-! ### Symbolic execution tactics -/

private theorem loadPubkeyAt_eq {base off : UInt64} {s : SvmState} :
    loadPubkeyAt base off s = .ok (readPubkey s (base + off)) s :=
  (loadPubkeyAt_ok_iff base off _ s s).mpr ⟨rfl, rfl⟩

private theorem pubkeyEq_eq {p q : Ptr} {s : SvmState} :
    pubkeyEq p q s = .ok (decide (readPubkey s p = readPubkey s q)) s :=
  (pubkeyEq_ok_iff p q _ s s).mpr ⟨rfl, rfl⟩

open Lean Elab Tactic Meta

/-- Discharge routine execution preconditions, including boolean guard equalities. -/
private def dischargeSideConditions : TacticM Unit := do
  evalTactic (← `(tactic| all_goals try first
    | rfl
    | assumption
    | decide
    | omega
    | (simp only [decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true] <;>
        first | assumption | omega)))

private def asExecOk (target : Expr) : MetaM Expr := do
  if target.isAppOfArity ``ExecOk 4 then return target
  let invalid {γ : Type} : MetaM γ :=
    throwError "svm_step expects ExecOk or an existential success equation with a postcondition"
  unless target.isAppOfArity ``Exists 2 do invalid
  lambdaTelescope target.appArg! fun rs inner => do
    unless rs.size == 1 && inner.isAppOfArity ``Exists 2 do invalid
    lambdaTelescope inner.appArg! fun ss body => do
      unless ss.size == 1 && body.isAppOfArity ``And 2 do invalid
      let some (_, lhs, rhs) := body.getAppArgs[0]!.eq? | invalid
      unless lhs.isApp && rhs.isAppOfArity ``SvmStep.ok 3 do invalid
      unless rhs.getAppArgs[1]! == rs[0]! && rhs.getAppArgs[2]! == ss[0]! do invalid
      let m := lhs.appFn!
      let s := lhs.appArg!
      if #[rs[0]!.fvarId!, ss[0]!.fvarId!].any (fun v => m.containsFVar v || s.containsFVar v) then
        invalid
      let post ← mkLambdaFVars (rs ++ ss) body.appArg!
      mkAppM ``ExecOk #[m, s, post]

/-- Expose syntactic `let` and continuation applications without unfolding a program. -/
private partial def execHead (e : Expr) : Expr :=
  match e.headBeta.consumeMData with
  | .letE _ _ value body _ => execHead (body.instantiate1 value)
  | e =>
    if e.isAppOfArity ``letFun 4 then
      execHead (e.appArg!.beta #[e.getAppArgs[2]!])
    else e

private def executionRule (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const name _ =>
    if name == ``SolanaM.require then some ``require_succeeds
    else if name == ``checkedAdd64 then some ``checkedAdd64_succeeds
    else if name == ``checkedSub64 then some ``checkedSub64_succeeds
    else if name == ``checkedMul64 then some ``checkedMul64_succeeds
    else if name == ``loadPubkeyAt then some ``loadPubkeyAt_eq
    else if name == ``pubkeyEq then some ``pubkeyEq_eq
    else if name == ``storePubkeyAt then some ``storePubkeyAt_eq
    else none
  | _ => none

private def solveExecutionEquation (action : Expr) : TacticM Unit := withMainContext do
  if (← observing? (evalTactic (← `(tactic| assumption)))).isSome then return
  if let some rule := executionRule action then
    evalTactic (← `(tactic| apply $(mkIdent rule):ident))
    dischargeSideConditions
    return
  let head := action.getAppFn
  if #[``Pure.pure, ``SolanaM.pure, ``rawStoreU8, ``rawStoreU16, ``rawStoreU32, ``rawStoreU64,
      ``storeU8, ``storeU16, ``storeU32, ``storeU64].any head.isConstOf then
    evalTactic (← `(tactic| rfl))
    return
  if (← synthInstance? (← mkAppM ``PureOp #[action])).isSome then
    -- Pubkey getters reduce to loadPubkeyAt, whose exact equation uses address associativity.
    if let some unfolded ← unfoldDefinition? action then
      if let some rule := executionRule unfolded then
        if (← observing? (evalTactic (← `(tactic| apply $(mkIdent rule):ident)))).isSome then return
    evalTactic (← `(tactic| rfl))
  else
    throwError "svm_step has no success rule for {action}"

private def step : TacticM Bool := withMainContext do
  let target ← asExecOk (execHead (← getMainTarget))
  let args := target.getAppArgs
  let program := execHead args[1]!
  let isBind := program.isAppOfArity ``Bind.bind 6 || program.isAppOfArity ``SolanaM.bind 4
  let action := if isBind then execHead program.appFn!.appArg! else program
  let head := action.getAppFn
  if head.isConstOf ``ite || head.isConstOf ``dite || head.isConstOf ``cond then
    throwError "svm_step stopped at a branch"
  liftMetaTactic fun goal => do
    let goal ← goal.change (mkAppN target.getAppFn (args.set! 1 program))
    goal.applyConst (if isBind then ``ExecOk.bind_of_eq else ``ExecOk.of_eq) { newGoals := .nonDependentOnly }
  let eqGoal :: next :: rest ← getGoals | throwError "svm_step expected a success equation and a continuation"
  setGoals [eqGoal]
  solveExecutionEquation action
  let side ← getUnsolvedGoals
  -- Keep executing the continuation even when a guard or arithmetic bound needs a proof.
  setGoals (next :: (side ++ rest))
  return isBind

/-- Advance one action on an `ExecOk` or an equivalent existential goal.
An exact success equation in the local context also supplies a step for a custom operation. -/
elab "svm_step" : tactic => discard step

/-- Execute linear actions up to the postcondition, an explicit branch, or an action
without a success rule. Remaining side conditions are kept as goals. -/
elab "svm_exec" : tactic => do
  let mut more := true
  while more && !(← getUnsolvedGoals).isEmpty do
    match ← observing? step with
    | some next => more := next
    | none => break

section SelfTests

namespace SelfTests

svm_struct Record where
  | amount : u64
  | owner : pubkey

private theorem readLoop (p : Ptr) (n : Nat) (s : SvmState) (hRoom : StackRoom s 8) :
    ExecFramed (forRange n (fun _ (_ : UInt64) => Record.get_amount p) (Record.read s p).amount)
      s (fun _ => False) (fun r t => (r = (Record.read s p).amount ∧ t = s) ∧ StackRoom t 8) := by
  apply exec_forRange (I := fun _ r t => r = (Record.read s p).amount ∧ t = s) ⟨rfl, rfl⟩ hRoom
  rintro _ _ _ _ ⟨_, rfl⟩ _
  exact exec_loadU64 p Record.amountOff _

private theorem run (p : Ptr) (s : SvmState) (current delta : UInt64) (n : Nat)
    (hRead : (Record.read s p).amount = current)
    (hAdd : (Record.read s p).amount.toNat + delta.toNat < 2 ^ 64) (hRoom : StackRoom s 8) :
    ∃ r t, (do
      let key ← Record.get_owner p
      let amount ← Record.get_amount p
      SolanaM.require (amount == current) Err.invalidAccountData
      let extra := delta
      let total ← checkedAdd64 amount extra
      storeU64 p Record.amountOff total
      let result ← forRange n (fun _ (_ : UInt64) => Record.get_amount p) total
      pure (key, result)) s = .ok r t ∧
        r.1 = (Record.read s p).owner ∧ r.2 = (Record.read s p).amount + delta ∧
        (Record.read t p).amount = r.2 ∧ t.stackSp = s.stackSp := by
  let addr := p + Record.amountOff
  let total := (Record.read s p).amount + delta
  let written := s.writeU64 addr total
  have hVal : (Record.read written p).amount = total := SvmState.readU64_writeU64_same s addr total
  obtain ⟨_, _, hLoop, _, _, ⟨rfl, rfl⟩, _⟩ := readLoop p n written hRoom
  rw [hVal] at hLoop
  svm_exec
  exact ⟨rfl, rfl, hVal, rfl⟩

private theorem branch (c : Bool) (s : SvmState) (hc : c = true) :
    ExecOk (do
      SolanaM.require c Err.invalidAccountData
      if c then pure (1 : UInt64) else pure 0) s (fun r t => r = 1 ∧ t = s) := by
  svm_exec
  apply ExecOk.ite_true hc
  svm_step
  exact ⟨rfl, rfl⟩

end SelfTests

end SelfTests

end LeanSVM.Verify.ExecAuto

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ExecAuto."

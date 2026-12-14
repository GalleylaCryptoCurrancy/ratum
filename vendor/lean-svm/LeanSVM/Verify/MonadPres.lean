/-
  LeanSVM.Verify.MonadPres
  Contract-agnostic monadic metadata/`cpiHandler` preservation combinators (`SvmCpiPres`,
  `SvmMetaPres`), `UInt64` bounds/offset algebra, and `serializeTxWithCpi` / `getClockSlot`
  slot-reader preservation helpers.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  0 `sorry`, 0 warnings, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat/recDepth bumps.
-/
import LeanSVM.Verify.DoStep
import LeanSVM.Verify.MathSpecs

namespace LeanSVM.Verify

open LeanSVM
open LeanSVM.Verify.DoStep

/-! ### 1. `SvmMetaPres` (`PreservesMeta` Combinator Kit) -/

/-- `SvmMetaPres m` is `PreservesMeta m` (all clock, rent, `callerProgramId`, and `cpiHandler`
    fields preserved on every `.ok` result). -/
abbrev SvmMetaPres {α : Type} (m : SolanaM α) : Prop := PreservesMeta m

namespace SvmMetaPres

theorem cpiHandler {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) {s s' : SvmState} {r : α}
    (h : m s = .ok r s') : s'.cpiHandler = s.cpiHandler := (hp s r s' h).2.2.2.2.2.2.2
theorem callerProgramId {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) {s s' : SvmState} {r : α}
    (h : m s = .ok r s') : s'.callerProgramId = s.callerProgramId := (hp s r s' h).2.2.2.2.2.2.1
theorem slot {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) {s s' : SvmState} {r : α}
    (h : m s = .ok r s') : s'.slot = s.slot := (hp s r s' h).1
theorem of_pm {α : Type} {m : SolanaM α} (hp : PreservesMeta m) : SvmMetaPres m := hp
theorem of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : SvmMetaPres m := MathSpecs.preservesMeta_of_pureM hp
theorem pure {α : Type} (a : α) : SvmMetaPres (Pure.pure a) := of_pureM (PureM.pure a)
theorem solanaPure {α : Type} (a : α) : SvmMetaPres (SolanaM.pure a) := of_pureM (PureM.solanaPure a)
theorem fail {α : Type} (e : UInt64) : SvmMetaPres (SolanaM.fail (α := α) e) := of_pureM (PureM.fail e)
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SvmMetaPres m) (hf : ∀ a, SvmMetaPres (f a)) : SvmMetaPres (m >>= f) := by
  intro s b s' h; rcases (bind_ok_iff ..).mp h with ⟨a, s1, h1, h2⟩
  have m1 := hm s a s1 h1; have m2 := hf a s1 b s' h2
  exact ⟨m2.1.trans m1.1, m2.2.1.trans m1.2.1, m2.2.2.1.trans m1.2.2.1, m2.2.2.2.1.trans m1.2.2.2.1,
    m2.2.2.2.2.1.trans m1.2.2.2.2.1, m2.2.2.2.2.2.1.trans m1.2.2.2.2.2.1,
    m2.2.2.2.2.2.2.1.trans m1.2.2.2.2.2.2.1, m2.2.2.2.2.2.2.2.trans m1.2.2.2.2.2.2.2⟩
theorem seqRight {α β : Type} {m : SolanaM α} {n : SolanaM β}
    (hm : SvmMetaPres m) (hn : SvmMetaPres n) : SvmMetaPres (m >>= fun _ => n) := bind hm (fun _ => hn)
theorem ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : SvmMetaPres a) (hb : SvmMetaPres b) : SvmMetaPres (if p then a else b) := by split <;> assumption
theorem dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬p → SolanaM α}
    (ha : ∀ h, SvmMetaPres (a h)) (hb : ∀ h, SvmMetaPres (b h)) :
    SvmMetaPres (if h : p then a h else b h) := by split; exact ha ‹_›; exact hb ‹_›
theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : SvmMetaPres t) (he : SvmMetaPres e) : SvmMetaPres (if b then t else e) := by cases b <;> assumption
theorem rawLoadU8 (p : Ptr) : SvmMetaPres (LeanSVM.rawLoadU8 p) := of_pureM (PureM.rawLoadU8 p)
theorem rawLoadU16 (p : Ptr) : SvmMetaPres (LeanSVM.rawLoadU16 p) := of_pureM (PureM.rawLoadU16 p)
theorem rawLoadU32 (p : Ptr) : SvmMetaPres (LeanSVM.rawLoadU32 p) := of_pureM (PureM.rawLoadU32 p)
theorem rawLoadU64 (p : Ptr) : SvmMetaPres (LeanSVM.rawLoadU64 p) := of_pureM (PureM.rawLoadU64 p)
theorem loadU8 (p o : UInt64) : SvmMetaPres (LeanSVM.loadU8 p o) := of_pureM (PureM.loadU8 p o)
theorem loadU16 (p o : UInt64) : SvmMetaPres (LeanSVM.loadU16 p o) := of_pureM (PureM.loadU16 p o)
theorem loadU32 (p o : UInt64) : SvmMetaPres (LeanSVM.loadU32 p o) := of_pureM (PureM.loadU32 p o)
theorem loadU64 (p o : UInt64) : SvmMetaPres (LeanSVM.loadU64 p o) := of_pureM (PureM.loadU64 p o)
theorem rawStoreU8 (p : Ptr) (v : UInt8) : SvmMetaPres (LeanSVM.rawStoreU8 p v) :=
  fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem rawStoreU16 (p : Ptr) (v : UInt16) : SvmMetaPres (LeanSVM.rawStoreU16 p v) :=
  fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem rawStoreU32 (p : Ptr) (v : UInt32) : SvmMetaPres (LeanSVM.rawStoreU32 p v) :=
  fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem rawStoreU64 (p : Ptr) (v : UInt64) : SvmMetaPres (LeanSVM.rawStoreU64 p v) :=
  fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem storeU8 (p o : UInt64) (v : UInt8) : SvmMetaPres (LeanSVM.storeU8 p o v) := rawStoreU8 (p + o) v
theorem storeU16 (p o : UInt64) (v : UInt16) : SvmMetaPres (LeanSVM.storeU16 p o v) := rawStoreU16 (p + o) v
theorem storeU32 (p o : UInt64) (v : UInt32) : SvmMetaPres (LeanSVM.storeU32 p o v) := rawStoreU32 (p + o) v
theorem storeU64 (p o v : UInt64) : SvmMetaPres (LeanSVM.storeU64 p o v) := rawStoreU64 (p + o) v
theorem require (c : Bool) (e : UInt64) : SvmMetaPres (SolanaM.require c e) := of_pureM (PureM.require c e)
theorem cadd (a b : UInt64) : SvmMetaPres (checkedAdd64 a b) := of_pureM (PureM.checkedAdd64 a b)
theorem csub (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) :
    SvmMetaPres (checkedSub64 a b err) := of_pureM (PureM.checkedSub64 a b err)
theorem cmul (a b : UInt64) : SvmMetaPres (checkedMul64 a b) := of_pureM (PureM.checkedMul64 a b)
theorem add64 (b o d : UInt64) : SvmMetaPres (addU64At b o d) := MathSpecs.addU64At_preservesMeta b o d
theorem sub64 (b o d : UInt64) (err : UInt64 := Err.arithmeticOverflow) :
    SvmMetaPres (subU64At b o d err) := MathSpecs.subU64At_preservesMeta b o d err
theorem md (a b d : UInt64) : SvmMetaPres (Math.mulDiv64 a b d) := MathSpecs.mulDiv64_preservesMeta a b d
theorem mdc (a b d : UInt64) : SvmMetaPres (Math.mulDiv64Ceil a b d) := MathSpecs.mulDiv64Ceil_preservesMeta a b d
theorem dataLen (a : AccountView) : SvmMetaPres (AccountView.dataLen a) := of_pureM (PureM.dataLen a)
theorem lamports (a : AccountView) : SvmMetaPres (AccountView.lamports a) := of_pureM (PureM.lamports a)
theorem isSigner (a : AccountView) : SvmMetaPres (AccountView.isSigner a) := of_pureM (PureM.isSigner a)
theorem isWritable (a : AccountView) : SvmMetaPres (AccountView.isWritable a) := of_pureM (PureM.isWritable a)
theorem stackAlloc (n : UInt64) : SvmMetaPres (LeanSVM.stackAlloc n) :=
  fun _ _ _ h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem sysGetClock (outPtr : UInt64) : SvmMetaPres (LeanSVM.sysGetClock outPtr) := by
  intro s r s' h; unfold LeanSVM.sysGetClock at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem getClock (outPtr : UInt64) : SvmMetaPres (LeanSVM.getClock outPtr) := sysGetClock outPtr
theorem getClockSlot : SvmMetaPres LeanSVM.getClockSlot :=
  bind (stackAlloc 40) fun _ => bind (getClock _) fun _ => bind (require _ _) fun _ => rawLoadU64 _
abbrev ld8 := loadU8
abbrev ld16 := loadU16
abbrev ld32 := loadU32
abbrev ld64 := loadU64
abbrev st8 := storeU8
abbrev st16 := storeU16
abbrev st32 := storeU32
abbrev st64 := storeU64
abbrev req := require
abbrev ca := cadd
abbrev cs := csub
abbrev dlen := dataLen

end SvmMetaPres

/-! ### 2. `SvmCpiPres` (`cpiHandler` Preservation Combinator Kit) -/

/-- `SvmCpiPres m` asserts that `m` preserves `s.cpiHandler` on every `.ok` result. -/
def SvmCpiPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r s', m s = .ok r s' → s'.cpiHandler = s.cpiHandler

namespace SvmCpiPres

theorem of_pm {α : Type} {m : SolanaM α} (hp : PreservesMeta m) : SvmCpiPres m := fun s r s' h => (hp s r s' h).2.2.2.2.2.2.2
theorem of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : SvmCpiPres m := fun s r s' h => by rw [hp s r s' h]
theorem pure {α : Type} (a : α) : SvmCpiPres (Pure.pure a) := of_pm (SvmMetaPres.pure a)
theorem solanaPure {α : Type} (a : α) : SvmCpiPres (SolanaM.pure a) := of_pm (SvmMetaPres.solanaPure a)
theorem fail {α : Type} (e : UInt64) : SvmCpiPres (SolanaM.fail (α := α) e) := of_pm (SvmMetaPres.fail e)
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SvmCpiPres m) (hf : ∀ a, SvmCpiPres (f a)) : SvmCpiPres (m >>= f) :=
  fun s b s' h => by rcases (bind_ok_iff ..).mp h with ⟨a, _, h1, h2⟩; exact (hf a _ _ _ h2).trans (hm _ _ _ h1)
theorem seqRight {α β : Type} {m : SolanaM α} {n : SolanaM β}
    (hm : SvmCpiPres m) (hn : SvmCpiPres n) : SvmCpiPres (m >>= fun _ => n) := bind hm (fun _ => hn)
theorem ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : SvmCpiPres a) (hb : SvmCpiPres b) : SvmCpiPres (if p then a else b) := by split <;> assumption
theorem dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬p → SolanaM α}
    (ha : ∀ h, SvmCpiPres (a h)) (hb : ∀ h, SvmCpiPres (b h)) :
    SvmCpiPres (if h : p then a h else b h) := by split; exact ha ‹_›; exact hb ‹_›
theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : SvmCpiPres t) (he : SvmCpiPres e) : SvmCpiPres (if b then t else e) := by cases b <;> assumption
theorem rawLoadU8 (p : Ptr) : SvmCpiPres (LeanSVM.rawLoadU8 p) := of_pm (SvmMetaPres.rawLoadU8 p)
theorem rawLoadU16 (p : Ptr) : SvmCpiPres (LeanSVM.rawLoadU16 p) := of_pm (SvmMetaPres.rawLoadU16 p)
theorem rawLoadU32 (p : Ptr) : SvmCpiPres (LeanSVM.rawLoadU32 p) := of_pm (SvmMetaPres.rawLoadU32 p)
theorem rawLoadU64 (p : Ptr) : SvmCpiPres (LeanSVM.rawLoadU64 p) := of_pm (SvmMetaPres.rawLoadU64 p)
theorem loadU8 (p o : UInt64) : SvmCpiPres (LeanSVM.loadU8 p o) := of_pm (SvmMetaPres.loadU8 p o)
theorem loadU16 (p o : UInt64) : SvmCpiPres (LeanSVM.loadU16 p o) := of_pm (SvmMetaPres.loadU16 p o)
theorem loadU32 (p o : UInt64) : SvmCpiPres (LeanSVM.loadU32 p o) := of_pm (SvmMetaPres.loadU32 p o)
theorem loadU64 (p o : UInt64) : SvmCpiPres (LeanSVM.loadU64 p o) := of_pm (SvmMetaPres.loadU64 p o)
theorem rawStoreU8 (p : Ptr) (v : UInt8) : SvmCpiPres (LeanSVM.rawStoreU8 p v) := of_pm (SvmMetaPres.rawStoreU8 p v)
theorem rawStoreU16 (p : Ptr) (v : UInt16) : SvmCpiPres (LeanSVM.rawStoreU16 p v) := of_pm (SvmMetaPres.rawStoreU16 p v)
theorem rawStoreU32 (p : Ptr) (v : UInt32) : SvmCpiPres (LeanSVM.rawStoreU32 p v) := of_pm (SvmMetaPres.rawStoreU32 p v)
theorem rawStoreU64 (p : Ptr) (v : UInt64) : SvmCpiPres (LeanSVM.rawStoreU64 p v) := of_pm (SvmMetaPres.rawStoreU64 p v)
theorem storeU8 (p o : UInt64) (v : UInt8) : SvmCpiPres (LeanSVM.storeU8 p o v) := of_pm (SvmMetaPres.storeU8 p o v)
theorem storeU16 (p o : UInt64) (v : UInt16) : SvmCpiPres (LeanSVM.storeU16 p o v) := of_pm (SvmMetaPres.storeU16 p o v)
theorem storeU32 (p o : UInt64) (v : UInt32) : SvmCpiPres (LeanSVM.storeU32 p o v) := of_pm (SvmMetaPres.storeU32 p o v)
theorem storeU64 (p o v : UInt64) : SvmCpiPres (LeanSVM.storeU64 p o v) := of_pm (SvmMetaPres.storeU64 p o v)
theorem require (c : Bool) (e : UInt64) : SvmCpiPres (SolanaM.require c e) := of_pm (SvmMetaPres.require c e)
theorem cadd (a b : UInt64) : SvmCpiPres (checkedAdd64 a b) := of_pm (SvmMetaPres.cadd a b)
theorem csub (a b : UInt64) (err : UInt64 := Err.arithmeticOverflow) :
    SvmCpiPres (checkedSub64 a b err) := of_pm (SvmMetaPres.csub a b err)
theorem cmul (a b : UInt64) : SvmCpiPres (checkedMul64 a b) := of_pm (SvmMetaPres.cmul a b)
theorem add64 (b o d : UInt64) : SvmCpiPres (addU64At b o d) := of_pm (SvmMetaPres.add64 b o d)
theorem sub64 (b o d : UInt64) (err : UInt64 := Err.arithmeticOverflow) :
    SvmCpiPres (subU64At b o d err) := of_pm (SvmMetaPres.sub64 b o d err)
theorem md (a b d : UInt64) : SvmCpiPres (Math.mulDiv64 a b d) := of_pm (SvmMetaPres.md a b d)
theorem mdc (a b d : UInt64) : SvmCpiPres (Math.mulDiv64Ceil a b d) := of_pm (SvmMetaPres.mdc a b d)
theorem dataLen (a : AccountView) : SvmCpiPres (AccountView.dataLen a) := of_pm (SvmMetaPres.dataLen a)
theorem lamports (a : AccountView) : SvmCpiPres (AccountView.lamports a) := of_pm (SvmMetaPres.lamports a)
theorem isSigner (a : AccountView) : SvmCpiPres (AccountView.isSigner a) := of_pm (SvmMetaPres.isSigner a)
theorem isWritable (a : AccountView) : SvmCpiPres (AccountView.isWritable a) := of_pm (SvmMetaPres.isWritable a)
theorem stackAlloc (n : UInt64) : SvmCpiPres (LeanSVM.stackAlloc n) := of_pm (SvmMetaPres.stackAlloc n)
theorem sysGetClock (outPtr : UInt64) : SvmCpiPres (LeanSVM.sysGetClock outPtr) := of_pm (SvmMetaPres.sysGetClock outPtr)
theorem getClock (outPtr : UInt64) : SvmCpiPres (LeanSVM.getClock outPtr) := of_pm (SvmMetaPres.getClock outPtr)
theorem getClockSlot : SvmCpiPres LeanSVM.getClockSlot := of_pm SvmMetaPres.getClockSlot
abbrev ld8 := loadU8
abbrev ld16 := loadU16
abbrev ld32 := loadU32
abbrev ld64 := loadU64
abbrev st8 := storeU8
abbrev st16 := storeU16
abbrev st32 := storeU32
abbrev st64 := storeU64
abbrev req := require
abbrev ca := cadd
abbrev cs := csub
abbrev dlen := dataLen

end SvmCpiPres

theorem SvmMetaPres.to_cpiPres {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) : SvmCpiPres m :=
  SvmCpiPres.of_pm hp

/-! ### 3. Generic `UInt64` Min/Max/Offset Algebra & Monadic Step Helpers -/

theorem u64_add_lt_of_add_lt (a b c : UInt64)
    (hab : a.toNat + b.toNat < UInt64.size) (hbc : b.toNat < c.toNat)
    (hac : a.toNat + c.toNat < UInt64.size) : (a + b).toNat < (a + c).toNat := by
  have hSz : UInt64.size = 2 ^ 64 := rfl
  rw [u64_add_toNat_noWrap (by rw [← hSz]; exact hab), u64_add_toNat_noWrap (by rw [← hSz]; exact hac)]; omega

theorem u64_aligned_add (a b c : UInt64)
    (hab : a.toNat + b.toNat < UInt64.size) (habc : a.toNat + b.toNat + c.toNat < UInt64.size) :
    ((a + b) + c).toNat = a.toNat + b.toNat + c.toNat := by
  have hSz : UInt64.size = 2 ^ 64 := rfl
  have h1 := u64_add_toNat_noWrap (by rw [← hSz]; exact hab)
  rw [u64_add_toNat_noWrap (by rw [h1, ← hSz]; exact habc), h1]

theorem u64_checked_sub_add (a b c : UInt64) (hba : b.toNat ≤ a.toNat) (hcab : c.toNat ≤ (a - b).toNat) :
    ((a - b) - c).toNat = a.toNat - b.toNat - c.toNat := by
  rw [u64_sub_toNat_noWrap hcab, u64_sub_toNat_noWrap hba]

theorem u64_disj_offsets (base : UInt64) (o1 s1 o2 s2 sz : Nat)
    (hBound : base.toNat + sz < UInt64.size) (h12 : o1 + s1 ≤ o2) (h2sz : o2 + s2 ≤ sz) :
    (base + UInt64.ofNat o1).toNat + s1 ≤ (base + UInt64.ofNat o2).toNat := by
  have hSz : UInt64.size = 2 ^ 64 := rfl
  have hm1 := Nat.mod_le o1 (2 ^ 64); have hm2 := Nat.mod_le o2 (2 ^ 64)
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem u64_max_ge_both (a b : UInt64) :
    let m := if a < b then b else a
    m.toNat = max a.toNat b.toNat ∧ a.toNat ≤ m.toNat ∧ b.toNat ≤ m.toNat := by
  dsimp only; by_cases h : a < b
  · have h' := UInt64.lt_iff_toNat_lt.mp h; simp [h, Nat.max_eq_right (Nat.le_of_lt h'), Nat.le_of_lt h']
  · have h' : b.toNat ≤ a.toNat := Nat.le_of_not_lt fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
    simp [h, Nat.max_eq_left h', h']

theorem u64_min_le_both (a b : UInt64) :
    let m := if a < b then a else b
    m.toNat = min a.toNat b.toNat ∧ m.toNat ≤ a.toNat ∧ m.toNat ≤ b.toNat := by
  dsimp only; by_cases h : a < b
  · have h' := UInt64.lt_iff_toNat_lt.mp h; simp [h, Nat.min_eq_left (Nat.le_of_lt h'), Nat.le_of_lt h']
  · have h' : b.toNat ≤ a.toNat := Nat.le_of_not_lt fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
    simp [h, Nat.min_eq_right h', h']

theorem u64_sub_min (a b : UInt64) :
    let m := if a < b then a else b
    (a - m).toNat = a.toNat - min a.toNat b.toNat ∧ (b - m).toNat = b.toNat - min a.toNat b.toNat := by
  have hm := u64_min_le_both a b
  exact ⟨by rw [u64_sub_toNat_noWrap hm.2.1, hm.1], by rw [u64_sub_toNat_noWrap hm.2.2, hm.1]⟩

theorem ite_sol_cases {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α} {s s' : SvmState} {r : α}
    (h : (if c then a else b) s = .ok r s') : a s = .ok r s' ∨ b s = .ok r s' := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h; exact Or.inl h; exact Or.inr h
theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hj
theorem spansDisjoint_elim {a la b lb x : UInt64}
    (hd : spansDisjoint a la b lb) (ha : inSpan a la x) (hb : inSpan b lb x) : False := by
  unfold spansDisjoint inSpan at *; omega

theorem readU32_eq_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ k : Nat, k < 4 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    s1.readU32 p = s2.readU32 p := by
  have h0 : s1.mem p = s2.mem p := by simpa [u64_add_0] using h 0 (by decide)
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h 1 (by decide)
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := h 2 (by decide)
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := h 3 (by decide)
  unfold SvmState.readU32; rw [h0, h1, h2, h3]

theorem readU64_eq_of_mem_eq {s1 s2 : SvmState} {p : Ptr}
    (h : ∀ k : Nat, k < 8 → s1.mem (p + UInt64.ofNat k) = s2.mem (p + UInt64.ofNat k)) :
    s1.readU64 p = s2.readU64 p := by
  have hLo := readU32_eq_of_mem_eq fun k hk => h k (by omega)
  have hHi := readU32_eq_of_mem_eq (s1 := s1) (s2 := s2) (p := p + 4) fun k hk => by
    have he : p + 4 + UInt64.ofNat k = p + UInt64.ofNat (4 + k) := by
      rw [u64_add_assoc]; congr 1; rcases k with _ | _ | _ | _ | _ <;> first | rfl | omega
    rw [he]; exact h (4 + k) (by omega)
  unfold SvmState.readU64; rw [hLo, hHi]

theorem bind_storeU64_ok {α : Type} {p off v : UInt64} {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (storeU64 p off v >>= f) s = .ok r s') : f () (s.writeU64 (p + off) v) = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw, h⟩; rw [storeU64_ok_iff] at hw; subst s1; exact h
theorem bind_storeU8_ok {α : Type} {p off : UInt64} {v : UInt8} {f : Unit → SolanaM α} {r : α} {s s' : SvmState}
    (h : (storeU8 p off v >>= f) s = .ok r s') : f () (s.writeU8 (p + off) v) = .ok r s' := by
  rw [bind_ok_iff] at h; rcases h with ⟨_, s1, hw, h⟩; rw [storeU8_ok_iff] at hw; subst s1; exact h
theorem bind_rawLoadU8_ok {α : Type} {p : Ptr} {k : UInt8 → SolanaM α} {s s' : SvmState} {r : α}
    (h : (rawLoadU8 p >>= k) s = .ok r s') : k (s.mem p) s = .ok r s' := h

theorem storeU64_step {st st' : SvmState} {p o v : UInt64}
    (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) (h : storeU64 p o v st = .ok () st') :
    st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
    st'.readU64 (p + o) = v ∧
    (∀ x : UInt64, x.toNat < (p + o).toNat ∨ (p + o).toNat + 8 ≤ x.toNat → st'.mem x = st.mem x) := by
  rw [storeU64_ok_iff] at h; subst st'
  exact ⟨rfl, rfl, rfl, SvmState.readU64_writeU64_same _ _ _, fun x hx =>
    mem_writeU64_outside_span _ _ x _ hNW (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩
theorem storeU8_step {st st' : SvmState} {p o : UInt64} {v : UInt8} (h : storeU8 p o v st = .ok () st') :
    st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧ st'.callerProgramId = st.callerProgramId ∧
    st'.mem (p + o) = v ∧ (∀ x : UInt64, x.toNat ≠ (p + o).toNat → st'.mem x = st.mem x) := by
  rw [storeU8_ok_iff] at h; subst st'
  exact ⟨rfl, rfl, rfl, mem_writeU8_same _ _ _, fun x hx =>
    mem_writeU8_ne _ _ x _ (fun hEq => hx (congrArg UInt64.toNat hEq))⟩
theorem storeU64_bind_step {st st' : SvmState} {p o v : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) (h : (storeU64 p o v >>= k) st = .ok r st') :
    ∃ s1, k () s1 = .ok r st' ∧ s1.stackSp = st.stackSp ∧ s1.cpiHandler = st.cpiHandler ∧
      s1.callerProgramId = st.callerProgramId ∧ s1.readU64 (p + o) = v ∧
      (∀ x : UInt64, ¬ inSpanNat (p + o) 8 x → s1.mem x = st.mem x) := by
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hw, hk⟩; have ⟨sp, cp, id, rd, fr⟩ := storeU64_step hNW hw
  exact ⟨s1, hk, sp, cp, id, rd, fun x hx => fr x (by unfold inSpanNat at hx; omega)⟩
theorem storeU8_bind_step {st st' : SvmState} {p o : UInt64} {v : UInt8} {α : Type} {k : Unit → SolanaM α} {r : α}
    (h : (storeU8 p o v >>= k) st = .ok r st') :
    ∃ s1, k () s1 = .ok r st' ∧ s1.stackSp = st.stackSp ∧ s1.cpiHandler = st.cpiHandler ∧
      s1.callerProgramId = st.callerProgramId ∧ s1.mem (p + o) = v ∧
      (∀ x : UInt64, x ≠ p + o → s1.mem x = st.mem x) := by
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hw, hk⟩; have ⟨sp, cp, id, rd, fr⟩ := storeU8_step hw
  exact ⟨s1, hk, sp, cp, id, rd, fun x hx => fr x (fun hEq => hx (UInt64.toNat_inj.mp hEq))⟩

/-! ### 4. `serializeTxWithCpi` Slot Readers & `getClockSlot` Preservation -/

theorem serializeTxWithCpi_readU8 (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c m sg ix id h).readU8 p = (serializeTx c m sg ix id).readU8 p := by simp [SvmState.readU8, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_readU16 (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c m sg ix id h).readU16 p = (serializeTx c m sg ix id).readU16 p := by simp [SvmState.readU16, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_readU32 (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c m sg ix id h).readU32 p = (serializeTx c m sg ix id).readU32 p := by simp [SvmState.readU32, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_readU64 (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (p : Ptr) :
    (serializeTxWithCpi c m sg ix id h).readU64 p = (serializeTx c m sg ix id).readU64 p := by simp [SvmState.readU64, SvmState.readU32, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_readPubkey (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (p : Ptr) :
    readPubkey (serializeTxWithCpi c m sg ix id h) p = readPubkey (serializeTx c m sg ix id) p := by simp [readPubkey, SvmState.readU64, SvmState.readU32, serializeTxWithCpi_mem]
theorem serializeTxWithCpi_accKey (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (a : AccountView) :
    accKey (serializeTxWithCpi c m sg ix id h) a = accKey (serializeTx c m sg ix id) a := serializeTxWithCpi_readPubkey c m sg ix id h (AccountView.keyPtr a)
theorem serializeTxWithCpi_accOwner (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (a : AccountView) :
    accOwner (serializeTxWithCpi c m sg ix id h) a = accOwner (serializeTx c m sg ix id) a := serializeTxWithCpi_readPubkey c m sg ix id h (AccountView.ownerPtr a)
theorem serializeTxWithCpi_accLamports (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (a : AccountView) :
    (serializeTxWithCpi c m sg ix id h).readU64 (a + ABI.accLamportsOffset) = (serializeTx c m sg ix id).readU64 (a + ABI.accLamportsOffset) :=
  serializeTxWithCpi_readU64 c m sg ix id h (a + ABI.accLamportsOffset)
theorem serializeTxWithCpi_accDataLen (c : Chain) (m : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (id : Pubkey) (h : VerifyCpiHandler) (a : AccountView) :
    (serializeTxWithCpi c m sg ix id h).readU64 (a + ABI.accDataLenOffset) = (serializeTx c m sg ix id).readU64 (a + ABI.accDataLenOffset) :=
  serializeTxWithCpi_readU64 c m sg ix id h (a + ABI.accDataLenOffset)

theorem validSlot_nonDup_bounds {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s ACC_MEM_LO specs ixLen) {idx : Nat} (hi : idx < specs.length)
    (hnd : (specs[idx]'hi).isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs idx).toNat ∧
    s.readU64 (accPtr ACC_MEM_LO specs idx + ABI.accDataLenOffset) = (specs[idx]'hi).dataLen ∧
    (accPtr ACC_MEM_LO specs idx).toNat + 88 + (specs[idx]'hi).dataLen.toNat + 10240 < 2 ^ 64 := by
  have hV := hv.slotsValid idx hi; unfold ValidAccSlot at hV; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hV
  have hpk := hv.accPtr_toNat (Nat.le_of_lt hi); have hNoW := hv.noWrap; unfold totalAccsBytes at hNoW
  have hSucc := accOffsetNat_succ hi
  have hMono : accOffsetNat specs (idx + 1) ≤ accOffsetNat specs specs.length :=
    accOffsetNat_mono (Nat.succ_le_of_lt hi) (Nat.le_refl specs.length)
  have hBnd := accStride_bounds (specs[idx]'hi).dataLen hV.2.2.2.2.2.2.2.2
  have hStr : (specs[idx]'hi).stride = ((specs[idx]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  rw [hStr] at hSucc; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  exact ⟨by have := hv.aboveAccLo; omega, hV.2.2.2.2.2.2.2.1, by omega⟩

theorem serializeTxWithCpi_acct_of_owner_dataLen
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId ownerKey : Pubkey} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {exactLen : UInt64} (hLenPos : 0 < exactLen.toNat)
    (hOwn : accOwner (serializeTxWithCpi c metas signers ix progId hCpi)
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = ownerKey)
    (hLen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = exactLen) :
    ∃ a, c.accts (metas[j]'hj).key = some a ∧ a.owner = ownerKey ∧ a.data.size = exactLen.toNat := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hMod : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat =
      (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hB.2.1 (metas[j]'hj) (List.getElem_mem hj)))]
  have hLen' := hLen; rw [serializeTxWithCpi_readU64, hI.2.2.2.2.2.2.1] at hLen'
  have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = exactLen.toNat := by rw [← hMod]; exact congrArg UInt64.toNat hLen'
  cases hSome : c.accts (metas[j]'hj).key with
  | none => exfalso; have : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hSome]; rfl
            omega
  | some a =>
    have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hSome]
    have hOwnEq : a.owner = ownerKey := by
      rw [serializeTxWithCpi_accOwner] at hOwn; unfold accOwner at hOwn; rw [hI.2.2.2.2.1, hOr] at hOwn; exact hOwn
    exact ⟨a, rfl, hOwnEq, by rw [← hOr, hSz]⟩

theorem getClockSlot_min_spec {s sClk : SvmState} {curSlot : UInt64}
    (hSpLo : 41 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : LeanSVM.getClockSlot s = .ok curSlot sClk) :
    curSlot = s.slot ∧ sClk.stackSp = s.stackSp - 40 ∧ sClk.cpiHandler = s.cpiHandler ∧
    sClk.slot = s.slot ∧ ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x := by
  have ⟨hVal, hSlot, hSp, _, hAcc⟩ := do_getSlot_ok (by omega) hSpHi h
  exact ⟨hVal, hSp, SvmCpiPres.getClockSlot s curSlot sClk h, hSlot, hAcc⟩

theorem getClockSlot_full {r : UInt64} {s s' : SvmState}
    (hSp : s.stackSp = STACK_MEM_HI) (h : LeanSVM.getClockSlot s = .ok r s') :
    r = s.slot ∧ s'.stackSp = STACK_MEM_HI - 40 ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.slot = s.slot ∧ ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  have ⟨h1, h2, h3, h4, h5⟩ := getClockSlot_min_spec (by rw [hSp]; decide) (by rw [hSp]; exact Nat.le_refl _) h
  exact ⟨h1, by rw [h2, hSp], h3, h4, h5⟩

end LeanSVM.Verify

/-
  LeanSVM.Verify.TypedStruct
  Zero-Overhead `svm_struct` DSL + Pure-Record Refinement (`LeanSVM.Verify.TypedStruct`):
    1. Declarative `svm_struct <Name> where ...` supporting BOTH sequential auto-layout
       and explicit `@ <off>` field offsets (`u8`/`UInt8`, `u16`/`UInt16`, `u32`/`UInt32`,
       `u64`/`UInt64`, `pubkey`/`Pubkey`), with static `by decide` disjointness check.
    2. Generates pure Lean value record `<Name>`, `<Name>.size`, `<Name>.<f>Off`,
       `<Name>.fieldSpans`, `<Name>.fieldSpans_disjoint`, `<Name>.read`, `<Name>.readBytes`.
    3. Generates zero-overhead `@[inline]` `SolanaM` accessors (`get_<f>`, `set_<f>`,
       `add_<f>`/`sub_<f>` for `UInt64`, `ptr_<f>`/`copy_<f>`/`eq_<f>`/`require_<f>`
       for `Pubkey`) compiling directly to `loadU*`/`storeU*`/`addU64At`/`subU64At`/`pubkeyCopy`.
    4. Auto-generates pure-record refinement theorems (`read_after_set_<f>`, `read_after_add_<f>`,
       `read_after_sub_<f>`, `read_after_copy_<f>`, `get_<f>_ok_iff`, `require_<f>_ok_iff`,
       `read_eq_of_mem_agree`, `read_eq_of_memStackOr`, `read_eq_of_structMemWrites`,
       `readBytes_eq_read_pre`, `readBytes_commitTx`) built on `StructFrame` & `TxUnpack`.
    5. Registers a `SvmPeel.PureOp` instance for every typed getter.
    6. Whole-struct lemmas: `read_congr`, `read_of_memEqOutside`, `read_of_writesWithin`,
       `read_of_disjoint_write`, per-field `set_<f>_read` and `set_<f>_writesWithin_field`, the record
       `zero`, and `zeroWords_read`/`zeroInit` when `size % 8 = 0`. Record equations are closed by
       `svm_struct_congr`, which builds constructor congruence from one proof per field, so each
       per-field theorem has a proof linear in the number of fields.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import Lean
import LeanSVM.Verify.Pure
import LeanSVM.Verify.TxUnpack
import LeanSVM.Verify.TypedArray

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Disjointness Alias & Zero-Overhead Pubkey Load/Store Helpers -/

/-- Decidable pairwise disjointness predicate on a list of `FieldSpan`s. -/
abbrev FieldSpan.DisjointList (fs : List FieldSpan) : Prop :=
  StructLayout.pairwiseDisjoint fs = true

/-- Zero-overhead 4×`loadU64` helper for reading a 32-byte `Pubkey` at `base + off`. -/
@[inline] def loadPubkeyAt (base off : UInt64) : SolanaM Pubkey := do
  let w0 ← loadU64 base off
  let w1 ← loadU64 base (off + 8)
  let w2 ← loadU64 base (off + 16)
  let w3 ← loadU64 base (off + 24)
  return ⟨w0, w1, w2, w3⟩

/-- Zero-overhead 4×`storeU64` helper for writing a 32-byte `Pubkey` at `base + off`. -/
@[inline] def storePubkeyAt (base off : UInt64) (v : Pubkey) : SolanaM Unit := do
  storeU64 base off v.w0; storeU64 base (off + 8) v.w1
  storeU64 base (off + 16) v.w2; storeU64 base (off + 24) v.w3

/-! ### 2. Generic Accessor & Frame Refinement Helpers -/

theorem loadPubkeyAt_ok_iff (base off : UInt64) (v : Pubkey) (s s' : SvmState) :
    loadPubkeyAt base off s = .ok v s' ↔ v = readPubkey s (base + off) ∧ s' = s := by
  unfold loadPubkeyAt readPubkey
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff,
    ← u64_add_assoc base off 8, ← u64_add_assoc base off 16, ← u64_add_assoc base off 24]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, rfl, rfl⟩

theorem storeU8_at_spec {base off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : LeanSVM.storeU8 base off v s = .ok () s') :
    s'.readU8 (base + off) = v ∧ StructMemWrites base [⟨off, 1⟩] s s' :=
  ⟨by rw [(storeU8_ok_iff base off v () s s').mp h, readU8_writeU8_same], StructMemWrites.storeU8 h⟩

theorem storeU16_at_spec {base sz off : UInt64} {v : UInt16} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 2 ≤ sz.toNat)
    (h : LeanSVM.storeU16 base off v s = .ok () s') :
    s'.readU16 (base + off) = v ∧ StructMemWrites base [⟨off, 2⟩] s s' :=
  ⟨by rw [(storeU16_ok_iff base off v () s s').mp h, readU16_writeU16_same],
   StructMemWrites.storeU16 (hv.field_noWrap hFit).2.1 h⟩

theorem storeU32_at_spec {base sz off : UInt64} {v : UInt32} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 4 ≤ sz.toNat)
    (h : LeanSVM.storeU32 base off v s = .ok () s') :
    s'.readU32 (base + off) = v ∧ StructMemWrites base [⟨off, 4⟩] s s' :=
  ⟨by rw [(storeU32_ok_iff base off v () s s').mp h, readU32_writeU32_same],
   StructMemWrites.storeU32 (hv.field_noWrap hFit).2.1 h⟩

theorem storeU64_at_spec {base sz off v : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : LeanSVM.storeU64 base off v s = .ok () s') :
    s'.readU64 (base + off) = v ∧ StructMemWrites base [⟨off, 8⟩] s s' :=
  ⟨by rw [(storeU64_ok_iff base off v () s s').mp h, SvmState.readU64_writeU64_same],
   StructMemWrites.storeU64 (hv.field_noWrap hFit).2.1 h⟩

theorem storePubkeyAt_spec {base sz off : UInt64} {v : Pubkey} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat)
    (h : storePubkeyAt base off v s = .ok () s') :
    readPubkey s' (base + off) = v ∧ StructMemWrites base [⟨off, 32⟩] s s' := by
  unfold storePubkeyAt at h
  simp only [bind_ok_iff, storeU64_ok_iff,
    ← u64_add_assoc base off 8, ← u64_add_assoc base off 16, ← u64_add_assoc base off 24] at h
  rcases h with ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl⟩
  have hNW := (hv.field_noWrap hFit).2.1
  exact ⟨readPubkey_writePubkey_same s (base + off) v hNW, StructMemWrites.writePubkey s base off v hNW⟩

theorem copyPubkeyAt_spec {base sz off src : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat)
    (hDisj : spansDisjoint (base + off) 32 src 32) (hSrcNW : src.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy (base + off) src s = .ok () s') :
    readPubkey s' (base + off) = readPubkey s src ∧ StructMemWrites base [⟨off, 32⟩] s s' := by
  have hNW := (hv.field_noWrap hFit).2.1
  have hs := (pubkeyCopy_ok_iff (base + off) src s s' hDisj hNW hSrcNW).mp h
  exact ⟨by rw [hs, readPubkey_writePubkey_same s (base + off) (readPubkey s src) hNW],
         StructMemWrites.pubkeyCopy hNW h⟩

/-- Overflow-checked in-memory `UInt64` addition at `ptr + off` with configurable error code. -/
@[inline] def addU64AtErr (ptr off delta : UInt64)
    (err : UInt64 := LeanSVM.Err.arithmeticOverflow) : SolanaM UInt64 :=
  if err == LeanSVM.Err.arithmeticOverflow then LeanSVM.addU64At ptr off delta
  else do
    let cur ← LeanSVM.loadU64 ptr off
    let sum := cur + delta
    LeanSVM.SolanaM.require (sum >= cur) err
    LeanSVM.storeU64 ptr off sum
    return sum

theorem addU64AtErr_ok_iff (ptr off delta err r : UInt64) (s s' : SvmState) :
    addU64AtErr ptr off delta err s = .ok r s' ↔
      (s.readU64 (ptr + off)).toNat + delta.toNat < 2 ^ 64 ∧
      r = s.readU64 (ptr + off) + delta ∧
      r.toNat = (s.readU64 (ptr + off)).toNat + delta.toNat ∧
      s' = s.writeU64 (ptr + off) r := by
  unfold addU64AtErr
  by_cases hDef : err == LeanSVM.Err.arithmeticOverflow
  · simp only [hDef, ↓reduceIte]; exact addU64At_ok_iff ptr off delta r s s'
  · simp only [hDef, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, loadU64_ok_iff,
      require_ok_iff, decide_eq_true_eq, u64_add_ge_self_iff, storeU64_ok_iff, pure_ok_iff]
    constructor
    · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hno, rfl⟩, _, _, rfl, rfl, rfl⟩
      exact ⟨hno, rfl, u64_add_toNat_noWrap hno, rfl⟩
    · rintro ⟨hno, rfl, _, rfl⟩
      exact ⟨s.readU64 (ptr + off), s, ⟨rfl, rfl⟩, (), s, ⟨hno, rfl⟩, (),
        s.writeU64 (ptr + off) _, rfl, rfl, rfl⟩

theorem addU64AtErr_spec_struct {base sz off d err r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : addU64AtErr base off d err s = .ok r s') :
    s'.readU64 (base + off) = s.readU64 (base + off) + d ∧
    r = s.readU64 (base + off) + d ∧ r.toNat = (s.readU64 (base + off)).toNat + d.toNat ∧
    (s.readU64 (base + off)).toNat + d.toNat < 2 ^ 64 ∧ StructMemWrites base [⟨off, 8⟩] s s' := by
  rcases (addU64AtErr_ok_iff base off d err r s s').mp h with ⟨hNo, rfl, hNat, hs'⟩
  have hSt : LeanSVM.storeU64 base off (s.readU64 (base + off) + d) s = .ok () s' :=
    (storeU64_ok_iff base off _ () s s').mpr hs'
  exact ⟨by rw [hs', SvmState.readU64_writeU64_same], rfl, hNat, hNo,
         StructMemWrites.storeU64 (hv.field_noWrap hFit).2.1 hSt⟩

theorem storeU8_writesWithin {base sz off : UInt64} {v : UInt8}
    (hv : SpanValid base sz) (hFit : off.toNat + 1 ≤ sz.toNat) :
    WritesWithin (inSpan base sz) (LeanSVM.storeU8 base off v) :=
  WritesWithin.weaken (fun _ hx => hv.inSpan_sub hFit hx) (WritesWithin.storeU8 base off v)

theorem storeU16_writesWithin {base sz off : UInt64} {v : UInt16}
    (hv : SpanValid base sz) (hFit : off.toNat + 2 ≤ sz.toNat) :
    WritesWithin (inSpan base sz) (LeanSVM.storeU16 base off v) :=
  WritesWithin.weaken (fun _ hx => hv.inSpan_sub hFit hx)
    (WritesWithin.storeU16 base off v (hv.field_noWrap hFit).2.1)

theorem storeU32_writesWithin {base sz off : UInt64} {v : UInt32}
    (hv : SpanValid base sz) (hFit : off.toNat + 4 ≤ sz.toNat) :
    WritesWithin (inSpan base sz) (LeanSVM.storeU32 base off v) :=
  WritesWithin.weaken (fun _ hx => hv.inSpan_sub hFit hx)
    (WritesWithin.storeU32 base off v (hv.field_noWrap hFit).2.1)

theorem storeU64_writesWithin {base sz off v : UInt64}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat) :
    WritesWithin (inSpan base sz) (LeanSVM.storeU64 base off v) :=
  WritesWithin.weaken (fun _ hx => hv.inSpan_sub hFit hx)
    (WritesWithin.storeU64 base off v (hv.field_noWrap hFit).2.1)

theorem storePubkeyAt_ok_iff (base off : UInt64) (v : Pubkey) (s s' : SvmState) :
    storePubkeyAt base off v s = .ok () s' ↔ s' = writePubkey s (base + off) v := by
  unfold storePubkeyAt writePubkey
  simp only [bind_ok_iff, storeU64_ok_iff,
    ← u64_add_assoc base off 8, ← u64_add_assoc base off 16, ← u64_add_assoc base off 24]
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, rfl⟩; rfl
  · intro h; subst h; exact ⟨(), _, rfl, (), _, rfl, (), _, rfl, rfl⟩

theorem storeU8_self_ok (base off : UInt64) (v : UInt8) (s : SvmState) :
    LeanSVM.storeU8 base off v s = .ok () (s.writeU8 (base + off) v) := rfl

theorem storeU16_self_ok (base off : UInt64) (v : UInt16) (s : SvmState) :
    LeanSVM.storeU16 base off v s = .ok () (s.writeU16 (base + off) v) := rfl

theorem storeU32_self_ok (base off : UInt64) (v : UInt32) (s : SvmState) :
    LeanSVM.storeU32 base off v s = .ok () (s.writeU32 (base + off) v) := rfl

theorem storeU64_self_ok (base off v : UInt64) (s : SvmState) :
    LeanSVM.storeU64 base off v s = .ok () (s.writeU64 (base + off) v) := rfl

theorem storePubkeyAt_self_ok (base off : UInt64) (v : Pubkey) (s : SvmState) :
    storePubkeyAt base off v s = .ok () (writePubkey s (base + off) v) :=
  (storePubkeyAt_ok_iff base off v s (writePubkey s (base + off) v)).mpr rfl

theorem storePubkeyAt_writesWithin {base sz off : UInt64} {v : Pubkey}
    (hv : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat) :
    WritesWithin (inSpan base sz) (storePubkeyAt base off v) := by
  have hBase := hv.2
  have h8L : (8 : UInt64).toNat = 8 := rfl
  have h16L : (16 : UInt64).toNat = 16 := rfl
  have h24L : (24 : UInt64).toNat = 24 := rfl
  have h0 : off.toNat + 8 ≤ sz.toNat := by omega
  have h8 : (off + 8).toNat + 8 ≤ sz.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h8L]; omega
  have h16 : (off + 16).toNat + 8 ≤ sz.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h16L]; omega
  have h24 : (off + 24).toNat + 8 ≤ sz.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h24L]; omega
  unfold storePubkeyAt
  exact WritesWithin.seqRight (storeU64_writesWithin hv h0)
    (WritesWithin.seqRight (storeU64_writesWithin hv h8)
      (WritesWithin.seqRight (storeU64_writesWithin hv h16) (storeU64_writesWithin hv h24)))

theorem storePubkeyAt_writesWithin_span {base off : UInt64} {v : Pubkey}
    (hNW : (base + off).toNat + 32 ≤ 2 ^ 64) :
    WritesWithin (inSpan (base + off) 32) (storePubkeyAt base off v) := by
  have h8L : (8 : UInt64).toNat = 8 := rfl
  have h16L : (16 : UInt64).toNat = 16 := rfl
  have h24L : (24 : UInt64).toNat = 24 := rfl
  have h32L : (32 : UInt64).toNat = 32 := rfl
  have ha8 : (base + (off + 8)).toNat = (base + off).toNat + 8 := by
    rw [← u64_add_assoc, u64_add_toNat_noWrap (by omega), h8L]
  have ha16 : (base + (off + 16)).toNat = (base + off).toNat + 16 := by
    rw [← u64_add_assoc, u64_add_toNat_noWrap (by omega), h16L]
  have ha24 : (base + (off + 24)).toNat = (base + off).toNat + 24 := by
    rw [← u64_add_assoc, u64_add_toNat_noWrap (by omega), h24L]
  have hw0 : WritesWithin (inSpan (base + off) 32) (LeanSVM.storeU64 base off v.w0) :=
    WritesWithin.weaken (fun _ hx => by unfold inSpan at hx ⊢; omega)
      (WritesWithin.storeU64 base off v.w0 (by omega))
  have hw1 : WritesWithin (inSpan (base + off) 32) (LeanSVM.storeU64 base (off + 8) v.w1) :=
    WritesWithin.weaken (fun _ hx => by unfold inSpan at hx ⊢; rw [ha8] at hx; omega)
      (WritesWithin.storeU64 base (off + 8) v.w1 (by omega))
  have hw2 : WritesWithin (inSpan (base + off) 32) (LeanSVM.storeU64 base (off + 16) v.w2) :=
    WritesWithin.weaken (fun _ hx => by unfold inSpan at hx ⊢; rw [ha16] at hx; omega)
      (WritesWithin.storeU64 base (off + 16) v.w2 (by omega))
  have hw3 : WritesWithin (inSpan (base + off) 32) (LeanSVM.storeU64 base (off + 24) v.w3) :=
    WritesWithin.weaken (fun _ hx => by unfold inSpan at hx ⊢; rw [ha24] at hx; omega)
      (WritesWithin.storeU64 base (off + 24) v.w3 (by omega))
  unfold storePubkeyAt
  exact WritesWithin.seqRight hw0 (WritesWithin.seqRight hw1 (WritesWithin.seqRight hw2 hw3))

theorem storeU8_memStackOr {base off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : LeanSVM.storeU8 base off v s = .ok () s') :
    MemStackOr s s' (inSpan (base + off) 1) :=
  MemStackOr.of_acc_writesWithin (WritesWithin.storeU8 base off v) h

theorem storeU16_memStackOr {base off : UInt64} {v : UInt16} {s s' : SvmState}
    (hNW : (base + off).toNat + 2 ≤ 2 ^ 64)
    (h : LeanSVM.storeU16 base off v s = .ok () s') :
    MemStackOr s s' (inSpan (base + off) 2) :=
  MemStackOr.of_acc_writesWithin (WritesWithin.storeU16 base off v hNW) h

theorem storeU32_memStackOr {base off : UInt64} {v : UInt32} {s s' : SvmState}
    (hNW : (base + off).toNat + 4 ≤ 2 ^ 64)
    (h : LeanSVM.storeU32 base off v s = .ok () s') :
    MemStackOr s s' (inSpan (base + off) 4) :=
  MemStackOr.of_acc_writesWithin (WritesWithin.storeU32 base off v hNW) h

theorem storeU64_memStackOr {base off v : UInt64} {s s' : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (h : LeanSVM.storeU64 base off v s = .ok () s') :
    MemStackOr s s' (inSpan (base + off) 8) :=
  MemStackOr.of_acc_writesWithin (WritesWithin.storeU64 base off v hNW) h

theorem storePubkeyAt_memStackOr {base off : UInt64} {v : Pubkey} {s s' : SvmState}
    (hNW : (base + off).toNat + 32 ≤ 2 ^ 64)
    (h : storePubkeyAt base off v s = .ok () s') :
    MemStackOr s s' (inSpan (base + off) 32) :=
  MemStackOr.of_acc_writesWithin (storePubkeyAt_writesWithin_span hNW) h

theorem storeU8_stackSp {base off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : LeanSVM.storeU8 base off v s = .ok () s') : s'.stackSp = s.stackSp := by
  rw [(storeU8_ok_iff base off v () s s').mp h]; rfl

theorem storeU16_stackSp {base off : UInt64} {v : UInt16} {s s' : SvmState}
    (h : LeanSVM.storeU16 base off v s = .ok () s') : s'.stackSp = s.stackSp := by
  rw [(storeU16_ok_iff base off v () s s').mp h]; rfl

theorem storeU32_stackSp {base off : UInt64} {v : UInt32} {s s' : SvmState}
    (h : LeanSVM.storeU32 base off v s = .ok () s') : s'.stackSp = s.stackSp := by
  rw [(storeU32_ok_iff base off v () s s').mp h]; rfl

theorem storeU64_stackSp {base off v : UInt64} {s s' : SvmState}
    (h : LeanSVM.storeU64 base off v s = .ok () s') : s'.stackSp = s.stackSp := by
  rw [(storeU64_ok_iff base off v () s s').mp h]; rfl

theorem storePubkeyAt_stackSp {base off : UInt64} {v : Pubkey} {s s' : SvmState}
    (h : storePubkeyAt base off v s = .ok () s') : s'.stackSp = s.stackSp := by
  rw [(storePubkeyAt_ok_iff base off v s s').mp h]; rfl

theorem storeU8_preserves_meta {base off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : LeanSVM.storeU8 base off v s = .ok () s') :
    s'.cpiTrace = s.cpiTrace ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  rw [(storeU8_ok_iff base off v () s s').mp h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem storeU16_preserves_meta {base off : UInt64} {v : UInt16} {s s' : SvmState}
    (h : LeanSVM.storeU16 base off v s = .ok () s') :
    s'.cpiTrace = s.cpiTrace ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  rw [(storeU16_ok_iff base off v () s s').mp h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem storeU32_preserves_meta {base off : UInt64} {v : UInt32} {s s' : SvmState}
    (h : LeanSVM.storeU32 base off v s = .ok () s') :
    s'.cpiTrace = s.cpiTrace ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  rw [(storeU32_ok_iff base off v () s s').mp h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem storeU64_preserves_meta {base off v : UInt64} {s s' : SvmState}
    (h : LeanSVM.storeU64 base off v s = .ok () s') :
    s'.cpiTrace = s.cpiTrace ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  rw [(storeU64_ok_iff base off v () s s').mp h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem storePubkeyAt_preserves_meta {base off : UInt64} {v : Pubkey} {s s' : SvmState}
    (h : storePubkeyAt base off v s = .ok () s') :
    s'.cpiTrace = s.cpiTrace ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  rw [(storePubkeyAt_ok_iff base off v s s').mp h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem addU64At_spec_struct {base sz off d r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : addU64At base off d s = .ok r s') :
    s'.readU64 (base + off) = s.readU64 (base + off) + d ∧
    r = s.readU64 (base + off) + d ∧ r.toNat = (s.readU64 (base + off)).toNat + d.toNat ∧
    (s.readU64 (base + off)).toNat + d.toNat < 2 ^ 64 ∧ StructMemWrites base [⟨off, 8⟩] s s' := by
  rcases (addU64At_ok_iff base off d r s s').mp h with ⟨hNo, rfl, hNat, rfl⟩
  exact ⟨SvmState.readU64_writeU64_same s (base + off) _, rfl, hNat, hNo,
         StructMemWrites.addU64At (hv.field_noWrap hFit).2.1 h⟩

theorem subU64At_spec_struct {base sz off d err r : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat)
    (h : subU64At base off d err s = .ok r s') :
    s'.readU64 (base + off) = s.readU64 (base + off) - d ∧
    r = s.readU64 (base + off) - d ∧ r.toNat = (s.readU64 (base + off)).toNat - d.toNat ∧
    d.toNat ≤ (s.readU64 (base + off)).toNat ∧ StructMemWrites base [⟨off, 8⟩] s s' := by
  rcases (subU64At_ok_iff base off d err r s s').mp h with ⟨hLe, rfl, hNat, rfl⟩
  exact ⟨SvmState.readU64_writeU64_same s (base + off) _, rfl, hNat, hLe,
         StructMemWrites.subU64At (hv.field_noWrap hFit).2.1 h⟩

/-! ### 3. Disjoint-Field Read-Over-Write & Readback Helpers -/

private theorem disj_sing {f g : FieldSpan} (hd : f.disjoint g = true) :
    ∀ x ∈ ([g] : List FieldSpan), f.off.toNat + f.size.toNat ≤ x.off.toNat ∨
      x.off.toNat + x.size.toNat ≤ f.off.toNat :=
  StructMemWrites.forall_disj_of_disjointList (by simp [FieldSpan.disjointList, hd])

private theorem fit_sing {wOff wSz sz : UInt64} (hFit : wOff.toNat + wSz.toNat ≤ sz.toNat) :
    ∀ g ∈ ([⟨wOff, wSz⟩] : List FieldSpan), g.off.toNat + g.size.toNat ≤ sz.toNat :=
  fun _ hg => by cases hg; exact hFit; contradiction

theorem readU8_after_write {base sz off wOff wSz : UInt64} {s1 s2 : SvmState}
    (hW : StructMemWrites base [⟨wOff, wSz⟩] s1 s2) (hv : SpanValid base sz)
    (hR : off.toNat + 1 ≤ sz.toNat) (hFW : wOff.toNat + wSz.toNat ≤ sz.toNat)
    (hd : FieldSpan.disjoint ⟨off, 1⟩ ⟨wOff, wSz⟩ = true) :
    s2.readU8 (base + off) = s1.readU8 (base + off) :=
  StructMemWrites.readU8_of_disj hW hv hR (fit_sing hFW) (disj_sing hd)

theorem readU16_after_write {base sz off wOff wSz : UInt64} {s1 s2 : SvmState}
    (hW : StructMemWrites base [⟨wOff, wSz⟩] s1 s2) (hv : SpanValid base sz)
    (hR : off.toNat + 2 ≤ sz.toNat) (hFW : wOff.toNat + wSz.toNat ≤ sz.toNat)
    (hd : FieldSpan.disjoint ⟨off, 2⟩ ⟨wOff, wSz⟩ = true) :
    s2.readU16 (base + off) = s1.readU16 (base + off) :=
  StructMemWrites.readU16_of_disj hW hv hR (fit_sing hFW) (disj_sing hd)

theorem readU32_after_write {base sz off wOff wSz : UInt64} {s1 s2 : SvmState}
    (hW : StructMemWrites base [⟨wOff, wSz⟩] s1 s2) (hv : SpanValid base sz)
    (hR : off.toNat + 4 ≤ sz.toNat) (hFW : wOff.toNat + wSz.toNat ≤ sz.toNat)
    (hd : FieldSpan.disjoint ⟨off, 4⟩ ⟨wOff, wSz⟩ = true) :
    s2.readU32 (base + off) = s1.readU32 (base + off) :=
  StructMemWrites.readU32_of_disj hW hv hR (fit_sing hFW) (disj_sing hd)

theorem readU64_after_write {base sz off wOff wSz : UInt64} {s1 s2 : SvmState}
    (hW : StructMemWrites base [⟨wOff, wSz⟩] s1 s2) (hv : SpanValid base sz)
    (hR : off.toNat + 8 ≤ sz.toNat) (hFW : wOff.toNat + wSz.toNat ≤ sz.toNat)
    (hd : FieldSpan.disjoint ⟨off, 8⟩ ⟨wOff, wSz⟩ = true) :
    s2.readU64 (base + off) = s1.readU64 (base + off) :=
  StructMemWrites.readU64_of_disj hW hv hR (fit_sing hFW) (disj_sing hd)

theorem readPubkey_after_write {base sz off wOff wSz : UInt64} {s1 s2 : SvmState}
    (hW : StructMemWrites base [⟨wOff, wSz⟩] s1 s2) (hv : SpanValid base sz)
    (hR : off.toNat + 32 ≤ sz.toNat) (hFW : wOff.toNat + wSz.toNat ≤ sz.toNat)
    (hd : FieldSpan.disjoint ⟨off, 32⟩ ⟨wOff, wSz⟩ = true) :
    readPubkey s2 (base + off) = readPubkey s1 (base + off) :=
  StructMemWrites.readPubkey_of_disj hW hv hR (fit_sing hFW) (disj_sing hd)

theorem readU8_eq_of_accUnch {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz) (hFit : off.toNat + 1 ≤ sz.toNat) :
    s2.readU8 (base + off) = s1.readU8 (base + off) := (h.readU8 hv hFit).symm
theorem readU16_eq_of_accUnch {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz) (hFit : off.toNat + 2 ≤ sz.toNat) :
    s2.readU16 (base + off) = s1.readU16 (base + off) := (h.readU16 hv hFit).symm
theorem readU32_eq_of_accUnch {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz) (hFit : off.toNat + 4 ≤ sz.toNat) :
    s2.readU32 (base + off) = s1.readU32 (base + off) := (h.readU32 hv hFit).symm
theorem readU64_eq_of_accUnch {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat) :
    s2.readU64 (base + off) = s1.readU64 (base + off) := (h.readU64 hv hFit).symm
theorem readPubkey_eq_of_accUnch {s1 s2 : SvmState} {base sz off : UInt64}
    (h : AccMemUnchanged s1 s2 base sz) (hv : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat) :
    readPubkey s2 (base + off) = readPubkey s1 (base + off) := (h.readPubkey hv hFit).symm

theorem accUnch_of_structWrites_disj {base sz otherBase otherSz : Ptr}
    {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hv : SpanValid base sz) (hvO : SpanValid otherBase otherSz)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ otherSz.toNat)
    (hDisj : spansDisjoint base sz otherBase otherSz) (hW : StructMemWrites otherBase allowed s1 s2) :
    AccMemUnchanged s1 s2 base sz :=
  hW.accMemUnchanged hv fun _ hx ⟨g, hg, hxg⟩ =>
    not_inSpan_of_spansDisjoint hDisj (hvO.inSpan_sub (hFit g hg) hxg) hx

theorem rb_u8_eq {ba : ByteArray} {s : SvmState} {p off : UInt64}
    (h : ∀ k, k < ba.size → byteArrayRead ba k = s.mem (p + UInt64.ofNat k))
    (hFit : off.toNat + 1 ≤ ba.size) : byteArrayRead ba off.toNat = s.readU8 (p + off) := by
  rw [h off.toNat (by omega), UInt64.ofNat_toNat]; rfl
theorem rb_u16_eq {ba : ByteArray} {s : SvmState} {p off : UInt64}
    (h : ∀ k, k + 2 ≤ ba.size → byteArrayReadU16 ba k = s.readU16 (p + UInt64.ofNat k))
    (hFit : off.toNat + 2 ≤ ba.size) : byteArrayReadU16 ba off.toNat = s.readU16 (p + off) := by
  rw [h off.toNat hFit, UInt64.ofNat_toNat]
theorem rb_u32_eq {ba : ByteArray} {s : SvmState} {p off : UInt64}
    (h : ∀ k, k + 4 ≤ ba.size → byteArrayReadU32 ba k = s.readU32 (p + UInt64.ofNat k))
    (hFit : off.toNat + 4 ≤ ba.size) : byteArrayReadU32 ba off.toNat = s.readU32 (p + off) := by
  rw [h off.toNat hFit, UInt64.ofNat_toNat]
theorem rb_u64_eq {ba : ByteArray} {s : SvmState} {p off : UInt64}
    (h : ∀ k, k + 8 ≤ ba.size → byteArrayReadU64 ba k = s.readU64 (p + UInt64.ofNat k))
    (hFit : off.toNat + 8 ≤ ba.size) : byteArrayReadU64 ba off.toNat = s.readU64 (p + off) := by
  rw [h off.toNat hFit, UInt64.ofNat_toNat]
theorem rb_pubkey_eq {ba : ByteArray} {s : SvmState} {p off : UInt64}
    (h : ∀ k, k + 32 ≤ ba.size → byteArrayReadPubkey ba k = readPubkey s (p + UInt64.ofNat k))
    (hFit : off.toNat + 32 ≤ ba.size) : byteArrayReadPubkey ba off.toNat = readPubkey s (p + off) := by
  rw [h off.toNat hFit, UInt64.ofNat_toNat]

theorem pre_u8_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {i : Fin k} (hnd : b.nonDup i = true)
    {off : UInt64} (hFit : off.toNat + 1 ≤ (b.acct i).data.size) :
    byteArrayRead (b.acct i).data off.toNat = b.sPre.readU8 (b.dataPtr i.val + off) := by
  have hS := serializeTx_slot_readU8 c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen)
    (b.hNonDup i hnd) off.toNat hFit
  rw [UInt64.ofNat_toNat] at hS; exact hS.symm
theorem pre_u16_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {i : Fin k} (hnd : b.nonDup i = true)
    {off : UInt64} (hFit : off.toNat + 2 ≤ (b.acct i).data.size) :
    byteArrayReadU16 (b.acct i).data off.toNat = b.sPre.readU16 (b.dataPtr i.val + off) := by
  have hS := serializeTx_slot_readU16 c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen)
    (b.hNonDup i hnd) off.toNat hFit
  rw [UInt64.ofNat_toNat] at hS; exact hS.symm
theorem pre_u32_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {i : Fin k} (hnd : b.nonDup i = true)
    {off : UInt64} (hFit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 (b.acct i).data off.toNat = b.sPre.readU32 (b.dataPtr i.val + off) := by
  have hS := serializeTx_slot_readU32 c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen)
    (b.hNonDup i hnd) off.toNat hFit
  rw [UInt64.ofNat_toNat] at hS; exact hS.symm
theorem pre_u64_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {i : Fin k} (hnd : b.nonDup i = true)
    {off : UInt64} (hFit : off.toNat + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 (b.acct i).data off.toNat = b.sPre.readU64 (b.dataPtr i.val + off) := by
  have hS := serializeTx_slot_readU64 c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen)
    (b.hNonDup i hnd) off.toNat hFit
  rw [UInt64.ofNat_toNat] at hS; exact hS.symm
theorem pre_pubkey_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {i : Fin k} (hnd : b.nonDup i = true)
    {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey (b.acct i).data off.toNat = readPubkey b.sPre (b.dataPtr i.val + off) := by
  have hS := serializeTx_slot_readPubkey c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen)
    (b.hNonDup i hnd) off.toNat hFit
  rw [UInt64.ofNat_toNat] at hS; exact hS.symm

/-! ### 3b. Field Footprints, Zero-Init Readback & Constructor Congruence

Generic lemmas for the whole-struct theorems that `svm_struct` generates. -/

theorem storeU8_writesWithin_field {base sz off : UInt64} {v : UInt8}
    (_hv : SpanValid base sz) (_hFit : off.toNat + 1 ≤ sz.toNat) :
    WritesWithin (inSpan (base + off) 1) (LeanSVM.storeU8 base off v) :=
  WritesWithin.storeU8 base off v

theorem storeU16_writesWithin_field {base sz off : UInt64} {v : UInt16}
    (hv : SpanValid base sz) (hFit : off.toNat + 2 ≤ sz.toNat) :
    WritesWithin (inSpan (base + off) 2) (LeanSVM.storeU16 base off v) :=
  WritesWithin.storeU16 base off v (hv.field_noWrap hFit).2.1

theorem storeU32_writesWithin_field {base sz off : UInt64} {v : UInt32}
    (hv : SpanValid base sz) (hFit : off.toNat + 4 ≤ sz.toNat) :
    WritesWithin (inSpan (base + off) 4) (LeanSVM.storeU32 base off v) :=
  WritesWithin.storeU32 base off v (hv.field_noWrap hFit).2.1

theorem storeU64_writesWithin_field {base sz off v : UInt64}
    (hv : SpanValid base sz) (hFit : off.toNat + 8 ≤ sz.toNat) :
    WritesWithin (inSpan (base + off) 8) (LeanSVM.storeU64 base off v) :=
  WritesWithin.storeU64 base off v (hv.field_noWrap hFit).2.1

theorem storePubkeyAt_writesWithin_field {base sz off : UInt64} {v : Pubkey}
    (hv : SpanValid base sz) (hFit : off.toNat + 32 ≤ sz.toNat) :
    WritesWithin (inSpan (base + off) 32) (storePubkeyAt base off v) :=
  storePubkeyAt_writesWithin_span (hv.field_noWrap hFit).2.1

theorem empty_readU16 (a : UInt64) : SvmState.empty.readU16 a = 0 := by
  change (0 : UInt8).toUInt16 ||| (0 : UInt8).toUInt16 <<< 8 = 0; decide

theorem empty_readU32 (a : UInt64) : SvmState.empty.readU32 a = 0 := by
  change (0 : UInt8).toUInt32 ||| (0 : UInt8).toUInt32 <<< 8 ||| (0 : UInt8).toUInt32 <<< 16 |||
    (0 : UInt8).toUInt32 <<< 24 = 0
  decide

theorem empty_readU64 (a : UInt64) : SvmState.empty.readU64 a = 0 := by
  unfold SvmState.readU64; rw [empty_readU32, empty_readU32]; decide

theorem empty_readPubkey (a : UInt64) : readPubkey SvmState.empty a = Pubkey.zero := by
  unfold readPubkey; rw [empty_readU64, empty_readU64, empty_readU64, empty_readU64]; rfl

theorem readU8_zero_of_span {s : SvmState} {base sz off : UInt64} (hv : SpanValid base sz)
    (hFit : off.toNat + 1 ≤ sz.toNat) (hz : ∀ x, inSpan base sz x → s.mem x = 0) :
    s.readU8 (base + off) = 0 :=
  AccMemUnchanged.readU8 (s2 := SvmState.empty) hz hv hFit

theorem readU16_zero_of_span {s : SvmState} {base sz off : UInt64} (hv : SpanValid base sz)
    (hFit : off.toNat + 2 ≤ sz.toNat) (hz : ∀ x, inSpan base sz x → s.mem x = 0) :
    s.readU16 (base + off) = 0 :=
  (AccMemUnchanged.readU16 (s2 := SvmState.empty) hz hv hFit).trans (empty_readU16 _)

theorem readU32_zero_of_span {s : SvmState} {base sz off : UInt64} (hv : SpanValid base sz)
    (hFit : off.toNat + 4 ≤ sz.toNat) (hz : ∀ x, inSpan base sz x → s.mem x = 0) :
    s.readU32 (base + off) = 0 :=
  (AccMemUnchanged.readU32 (s2 := SvmState.empty) hz hv hFit).trans (empty_readU32 _)

theorem readU64_zero_of_span {s : SvmState} {base sz off : UInt64} (hv : SpanValid base sz)
    (hFit : off.toNat + 8 ≤ sz.toNat) (hz : ∀ x, inSpan base sz x → s.mem x = 0) :
    s.readU64 (base + off) = 0 :=
  (AccMemUnchanged.readU64 (s2 := SvmState.empty) hz hv hFit).trans (empty_readU64 _)

theorem readPubkey_zero_of_span {s : SvmState} {base sz off : UInt64} (hv : SpanValid base sz)
    (hFit : off.toNat + 32 ≤ sz.toNat) (hz : ∀ x, inSpan base sz x → s.mem x = 0) :
    readPubkey s (base + off) = Pubkey.zero :=
  (AccMemUnchanged.readPubkey (s2 := SvmState.empty) hz hv hFit).trans (empty_readPubkey _)

/-- `zeroWords base 0 (sz >>> 3)` clears exactly `[base, base + sz)` when `8 ∣ sz`. -/
theorem zeroWords_span {base sz : UInt64} {s s' : SvmState} (hv : SpanValid base sz)
    (hMod : (sz >>> 3).toNat * 8 = sz.toNat) (h : CPI.zeroWords base 0 (sz >>> 3) s = .ok () s') :
    (∀ x, inSpan base sz x → s'.mem x = 0) ∧ memEqOutside s'.mem s.mem (inSpan base sz) ∧
      s'.stackSp = s.stackSp := by
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hv2 := hv.2
  obtain ⟨hSp, hZero, hOut⟩ := CPI.zeroWords_exact base 0 (sz >>> 3) s s' (by omega) h
  refine ⟨fun x hx => ?_, fun x hx => hOut x ?_, hSp⟩
  · unfold inSpan at hx
    exact hZero x (by omega) (by omega)
  · unfold inSpan at hx
    omega

section CtorCongr
open Lean Meta Elab Tactic

/-- `e` as a constructor application, after head reduction and at most one unfolding. -/
private def ctorView? (e : Expr) : MetaM (Option Expr) := do
  let isCtor (e : Expr) : MetaM Bool := do
    let some c := e.getAppFn.constName? | return false
    return (← getEnv).find? c matches some (.ctorInfo _)
  let e ← whnfCore e
  if ← isCtor e then return some e
  let some e ← unfoldDefinition? e | return none
  let e ← whnfCore e
  return if ← isCtor e then some e else none

/-- Replace projections of records by the matching constructor argument, unfolding each record once. -/
private def projectFields (e : Expr) : MetaM Expr := do
  let cache ← IO.mkRef ({} : Std.HashMap Expr (Option Expr))
  let view (x : Expr) : MetaM (Option Expr) := do
    if let some v := (← cache.get)[x]? then return v
    let v ← ctorView? x
    cache.modify (·.insert x v)
    return v
  let field (x : Expr) (i : Nat) : MetaM (Option Expr) := do
    let some c ← view x | return none
    let some (.ctorInfo ci) := (← getEnv).find? (c.getAppFn.constName?.getD .anonymous) | return none
    return c.getAppArgs[ci.numParams + i]?
  Meta.transform e (post := fun e => do
    if let .proj n i x := e then
      unless isClass (← getEnv) n do
        if let some v ← field x i then return .done v
    if let some fn := e.getAppFn.constName? then
      if let some info ← getProjectionFnInfo? fn then
        if !info.fromClass && e.getAppNumArgs == info.numParams + 1 then
          if let some v ← field e.appArg! info.i then return .done v
    return .continue)

/-- Per-reader field lemmas: a write elsewhere in the struct, an unchanged span, a zeroed span. -/
private def fieldLemmas : List (Name × List Name) :=
  [(``SvmState.readU8, [``readU8_after_write, ``readU8_eq_of_accUnch, ``readU8_zero_of_span]),
   (``SvmState.readU16, [``readU16_after_write, ``readU16_eq_of_accUnch, ``readU16_zero_of_span]),
   (``SvmState.readU32, [``readU32_after_write, ``readU32_eq_of_accUnch, ``readU32_zero_of_span]),
   (``SvmState.readU64, [``readU64_after_write, ``readU64_eq_of_accUnch, ``readU64_zero_of_span]),
   (``readPubkey, [``readPubkey_after_write, ``readPubkey_eq_of_accUnch, ``readPubkey_zero_of_span])]

/-- Close `target` with `lemma`. Explicit premises come from `hyps`; closed ones are proved by
    `decide` and checked by the kernel. -/
private def applyFieldLemma (lemma : Name) (target : Expr) (hyps : Array Expr) :
    MetaM (Option Expr) := do
  let c ← mkConstWithFreshMVarLevels lemma
  let (args, bis, concl) ← forallMetaTelescope (← inferType c)
  unless ← withReducible (isDefEq concl target) do return none
  for i in [:args.size] do
    let m := args[i]!.mvarId!
    if bis[i]! != .default || (← m.isAssigned) then continue
    let ty ← instantiateMVars (← m.getType)
    let h ← hyps.findM? fun h => do withReducible (isDefEq (← inferType h) ty)
    if let some h := h then m.assign h; continue
    if ty.hasFVar || ty.hasMVar then return none
    -- a closed layout fact: evaluate `decide` in the kernel, which is fast on literals
    let dec ← mkDecide ty
    unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} dec (mkConst ``Bool.true)) do
      return none
    m.assign (← mkDecideProof ty)
  let pf ← instantiateMVars (mkAppN c args)
  return if pf.hasMVar then none else some pf

/-- A proof of the field equation `a = b`, from `hyps` and the per-reader field lemmas. -/
private def fieldProof (a b : Expr) (hyps : Array Expr) : MetaM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  let target ← mkEq a b
  for h in hyps do
    if ← withReducible (isDefEq (← inferType h) target) then return some h
  let some (_, lemmas) := fieldLemmas.find? fun (r, _) => a.isAppOfArity r 2 | return none
  for lemma in lemmas do
    if let some pf ← applyFieldLemma lemma target hyps then return some pf
  return none

/-- Close `A = B`, where both sides are (or unfold once to) the same structure constructor.
    * `svm_struct_congr [h₀, h₁, …]` takes one proof per field (`rfl` for equal fields).
    * `svm_struct_congr using [h, …]` proves each field from the listed hypotheses, a store
      elsewhere in the struct (`StructMemWrites`), an unchanged span (`AccMemUnchanged`) or a
      zeroed span. Layout side conditions are closed by `decide`. -/
syntax (name := svmStructCongr) "svm_struct_congr " "[" term,* "]" : tactic

@[inherit_doc svmStructCongr]
syntax (name := svmStructCongrUsing) "svm_struct_congr " "using " "[" term,* "]" : tactic

/-- Build `C a₀ … aₙ = C b₀ … bₙ` for the goal from one proof per field. -/
private def ctorCongr (arity? : Option Nat) (field : Nat → Expr → Expr → TacticM Expr) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let goal ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := goal.consumeMData.eq? | throwError "svm_struct_congr: expected an equation"
  let some l ← ctorView? lhs | throwError "svm_struct_congr: no constructor on the left"
  let some r ← ctorView? rhs | throwError "svm_struct_congr: no constructor on the right"
  let l ← projectFields l
  let r ← projectFields r
  let some (.ctorInfo ci) := (← getEnv).find? (l.getAppFn.constName?.getD .anonymous)
    | throwError "svm_struct_congr: expected a constructor"
  unless r.getAppFn == l.getAppFn && l.getAppNumArgs == ci.numParams + ci.numFields &&
      r.getAppNumArgs == l.getAppNumArgs do
    throwError "svm_struct_congr: the two sides use different constructors"
  if let some n := arity? then
    unless n == ci.numFields do
      throwError "svm_struct_congr: the structure has {ci.numFields} fields but {n} proofs were given"
  let as := l.getAppArgs
  let bs := r.getAppArgs
  let mut pf ← mkEqRefl (mkAppN l.getAppFn (as.extract 0 ci.numParams))
  for i in [:ci.numFields] do
    pf ← mkCongr pf (← field i as[ci.numParams + i]! bs[ci.numParams + i]!)
  g.assign (← mkExpectedTypeHint pf goal)
  replaceMainGoal []

@[tactic svmStructCongr] def evalSvmStructCongr : Tactic := fun stx => do
  let ts := stx[2].getSepArgs
  ctorCongr ts.size fun i a b => do elabTermEnsuringType ts[i]! (← mkEq a b)

@[tactic svmStructCongrUsing] def evalSvmStructCongrUsing : Tactic := fun stx => do
  let hyps ← withMainContext do stx[3].getSepArgs.mapM fun t => elabTerm t none
  ctorCongr none fun i a b => do
    let some pf ← fieldProof a b hyps
      | throwError "svm_struct_congr: cannot prove field {i}{indentExpr (← mkEq a b)}"
    return pf

end CtorCongr

/-! ### 4. `svm_struct` Syntax & Kernel-Pure Elaborator -/

syntax svmFieldDecl := optional("|") ident ":" ident ("@" num)?
syntax (name := svmStructCmd) (docComment)? "svm_struct " ident " where " (colGt svmFieldDecl)+ : command

section Meta
open Lean Elab Command

private inductive SvmFieldKind where | u8 | u16 | u32 | u64 | pubkey deriving DecidableEq, Inhabited
private structure FieldOps where
  width : Nat
  ty : Term
  read : Term
  readB : Term
  get : Term
  set : Term
  getOk : Term
  setSpec : Term
  writesW : Term
  rb : Term
  pre : Term
  setOkSelf : Term
  memStackOr : Term
  stackSp : Term
  presMeta : Term
  fieldWW : Term
private def mkOps (w : Nat) (ty r rb g s go ss ww rbT pr so mo sp pm fw : Name) : FieldOps :=
  ⟨w, mkIdent ty, mkIdent r, mkIdent rb, mkIdent g, mkIdent s, mkIdent go, mkIdent ss,
   mkIdent ww, mkIdent rbT, mkIdent pr, mkIdent so, mkIdent mo, mkIdent sp, mkIdent pm, mkIdent fw⟩
private def SvmFieldKind.ops : SvmFieldKind → FieldOps
  | .u8 => mkOps 1 ``UInt8 ``LeanSVM.SvmState.readU8 ``LeanSVM.Verify.byteArrayRead
    ``LeanSVM.loadU8 ``LeanSVM.storeU8 ``LeanSVM.Verify.loadU8_ok_iff
    ``LeanSVM.Verify.storeU8_at_spec ``LeanSVM.Verify.storeU8_writesWithin
    ``LeanSVM.Verify.rb_u8_eq ``LeanSVM.Verify.pre_u8_eq
    ``LeanSVM.Verify.storeU8_self_ok ``LeanSVM.Verify.storeU8_memStackOr
    ``LeanSVM.Verify.storeU8_stackSp ``LeanSVM.Verify.storeU8_preserves_meta
    ``LeanSVM.Verify.storeU8_writesWithin_field
  | .u16 => mkOps 2 ``UInt16 ``LeanSVM.SvmState.readU16 ``LeanSVM.Verify.byteArrayReadU16
    ``LeanSVM.loadU16 ``LeanSVM.storeU16 ``LeanSVM.Verify.loadU16_ok_iff
    ``LeanSVM.Verify.storeU16_at_spec ``LeanSVM.Verify.storeU16_writesWithin
    ``LeanSVM.Verify.rb_u16_eq ``LeanSVM.Verify.pre_u16_eq
    ``LeanSVM.Verify.storeU16_self_ok ``LeanSVM.Verify.storeU16_memStackOr
    ``LeanSVM.Verify.storeU16_stackSp ``LeanSVM.Verify.storeU16_preserves_meta
    ``LeanSVM.Verify.storeU16_writesWithin_field
  | .u32 => mkOps 4 ``UInt32 ``LeanSVM.SvmState.readU32 ``LeanSVM.Verify.byteArrayReadU32
    ``LeanSVM.loadU32 ``LeanSVM.storeU32 ``LeanSVM.Verify.loadU32_ok_iff
    ``LeanSVM.Verify.storeU32_at_spec ``LeanSVM.Verify.storeU32_writesWithin
    ``LeanSVM.Verify.rb_u32_eq ``LeanSVM.Verify.pre_u32_eq
    ``LeanSVM.Verify.storeU32_self_ok ``LeanSVM.Verify.storeU32_memStackOr
    ``LeanSVM.Verify.storeU32_stackSp ``LeanSVM.Verify.storeU32_preserves_meta
    ``LeanSVM.Verify.storeU32_writesWithin_field
  | .u64 => mkOps 8 ``UInt64 ``LeanSVM.SvmState.readU64 ``LeanSVM.Verify.byteArrayReadU64
    ``LeanSVM.loadU64 ``LeanSVM.storeU64 ``LeanSVM.Verify.loadU64_ok_iff
    ``LeanSVM.Verify.storeU64_at_spec ``LeanSVM.Verify.storeU64_writesWithin
    ``LeanSVM.Verify.rb_u64_eq ``LeanSVM.Verify.pre_u64_eq
    ``LeanSVM.Verify.storeU64_self_ok ``LeanSVM.Verify.storeU64_memStackOr
    ``LeanSVM.Verify.storeU64_stackSp ``LeanSVM.Verify.storeU64_preserves_meta
    ``LeanSVM.Verify.storeU64_writesWithin_field
  | .pubkey => mkOps 32 ``LeanSVM.Verify.Pubkey ``LeanSVM.Verify.readPubkey
    ``LeanSVM.Verify.byteArrayReadPubkey ``LeanSVM.Verify.loadPubkeyAt ``LeanSVM.Verify.storePubkeyAt
    ``LeanSVM.Verify.loadPubkeyAt_ok_iff ``LeanSVM.Verify.storePubkeyAt_spec
    ``LeanSVM.Verify.storePubkeyAt_writesWithin
    ``LeanSVM.Verify.rb_pubkey_eq ``LeanSVM.Verify.pre_pubkey_eq
    ``LeanSVM.Verify.storePubkeyAt_self_ok ``LeanSVM.Verify.storePubkeyAt_memStackOr
    ``LeanSVM.Verify.storePubkeyAt_stackSp ``LeanSVM.Verify.storePubkeyAt_preserves_meta
    ``LeanSVM.Verify.storePubkeyAt_writesWithin_field

private structure ParsedSvmField where
  name : Name
  stxId : Ident
  kind : SvmFieldKind
  off : Nat
  deriving Inhabited
private def mkP (s : String) : Ident := mkIdent (Name.mkSimple s)
private def mkF (pfx : String) (f : Name) (sfx : String := "") : Ident :=
  mkP (pfx ++ f.toString ++ sfx)
private def parseFieldKind (stx : Syntax) : CommandElabM SvmFieldKind :=
  match stx.getId.toString with
  | "u8" | "UInt8" => pure .u8 | "u16" | "UInt16" => pure .u16
  | "u32" | "UInt32" => pure .u32 | "u64" | "UInt64" => pure .u64
  | "pubkey" | "Pubkey" => pure .pubkey
  | s => throwErrorAt stx s!"unknown svm_struct field type `{s}`"

@[command_elab svmStructCmd] def elabSvmStruct : CommandElab := fun stx => do
  let structId : Ident := ⟨stx[2]⟩
  let mut fields : List ParsedSvmField := []
  let mut cursor : Nat := 0; let mut maxEnd : Nat := 0
  for d in stx[4].getArgs do
    let fid : Ident := ⟨d[1]⟩; let kind ← parseFieldKind d[3]; let w := kind.ops.width
    let off ← if d[4].isNone then pure cursor else pure d[4][1].toNat
    cursor := off + w; maxEnd := max maxEnd (off + w)
    fields := fields ++ [{ name := fid.getId, stxId := fid, kind, off }]
  let structFields ← fields.toArray.mapM fun f =>
    `(Lean.Parser.Command.structSimpleBinder| $(f.stxId):ident : $(f.kind.ops.ty))
  elabCommand (← `(command| structure $structId where $[$structFields]* deriving DecidableEq, Repr, Inhabited))
  elabCommand (← `(command| namespace $structId))
  let szId := mkP "size"; let fsId := mkP "fieldSpans"; let fsDisjId := mkP "fieldSpans_disjoint"
  let readId := mkP "read"; let rbId := mkP "readBytes"; let agreeId := mkP "read_eq_of_mem_agree"
  let hvId := mkP "hv"; let hWId := mkP "hW"; let hEqId := mkP "hEq"; let hAgreeId := mkP "hAgree"
  let baseId := mkP "base"; let ptrId := mkP "ptr"; let vId := mkP "v"
  let sId := mkP "s"; let sPostId := mkP "s'"; let s1Id := mkP "s1"; let s2Id := mkP "s2"
  let bId := mkP "b"; let hndId := mkP "hnd"; let hNWId := mkP "hNW"; let hOkId := mkP "h"
  let szLit : Term := Syntax.mkNumLit (toString maxEnd)
  elabCommand (← `(command| abbrev $szId : UInt64 := $szLit))
  for f in fields do
    let offLit : Term := Syntax.mkNumLit (toString f.off)
    elabCommand (← `(command| abbrev $(mkF "" f.name "Off") : UInt64 := $offLit))
  let spanTerms ← fields.toArray.mapM fun f => do
    let wLit : Term := Syntax.mkNumLit (toString f.kind.ops.width)
    `(⟨$(mkF "" f.name "Off"), $wLit⟩)
  elabCommand (← `(command| def $fsId : List LeanSVM.Verify.FieldSpan := [$[$spanTerms],*]))
  elabCommand (← `(command| theorem $fsDisjId : LeanSVM.Verify.FieldSpan.DisjointList $fsId := by decide))
  elabCommand (← `(command| theorem $(mkP "fieldSpans_fit") : ∀ g ∈ $fsId, g.off.toNat + g.size.toNat ≤ ($szId).toNat := by decide))
  let readArgs ← fields.toArray.mapM fun f => `($(f.kind.ops.read) $sId ($baseId + $(mkF "" f.name "Off")))
  elabCommand (← `(command| def $readId ($sId : LeanSVM.SvmState) ($baseId : LeanSVM.Ptr) : $structId := ⟨$[$readArgs],*⟩))
  let rbArgs ← fields.toArray.mapM fun f => `($(f.kind.ops.readB) $(mkP "ba") ($(mkF "" f.name "Off")).toNat)
  elabCommand (← `(command| def $rbId ($(mkP "ba") : ByteArray) : $structId := ⟨$[$rbArgs],*⟩))
  for f in fields do
    let ops := f.kind.ops; let fOffId := mkF "" f.name "Off"
    let getId := mkF "get_" f.name; let setId := mkF "set_" f.name
    let getOkId := mkF "get_" f.name "_ok_iff"
    let ty := ops.ty; let wLit : Term := Syntax.mkNumLit (toString ops.width)
    elabCommand (← `(command| @[inline] def $getId (base : LeanSVM.Ptr) : LeanSVM.SolanaM $ty := $ops.get base $fOffId))
    elabCommand (← `(command| @[inline] def $setId (base : LeanSVM.Ptr) (v : $ty) : LeanSVM.SolanaM Unit := $ops.set base $fOffId v))
    elabCommand (← `(command| theorem $getOkId
        (base : LeanSVM.Ptr) (v : $ty) (s s' : LeanSVM.SvmState) :
        $getId base s = .ok v s' ↔ v = ($readId s base).$(f.stxId) ∧ s' = s := $ops.getOk base $fOffId v s s'))
    elabCommand (← `(command| instance (base : LeanSVM.Ptr) : LeanSVM.Verify.SvmPeel.PureOp ($getId base) :=
      ⟨fun s v s' h => (($getOkId base v s s').mp h).2⟩))
    let setStmt ← if f.kind == .u8 then `(tactic| have ⟨$hEqId, $hWId⟩ := $ops.setSpec h)
      else `(tactic| have ⟨$hEqId, $hWId⟩ := $ops.setSpec $hvId (by decide) h)
    elabCommand (← `(command| theorem $(mkF "read_after_set_" f.name)
        (base : LeanSVM.Ptr) (v : $ty) (s s' : LeanSVM.SvmState)
        ($hvId : LeanSVM.Verify.SpanValid base $szId) (h : $setId base v s = .ok () s') :
        $readId s' base = { $readId s base with $(f.stxId):ident := v } ∧
        LeanSVM.Verify.StructMemWrites base [⟨$fOffId, $wLit⟩] s s' := by
      $setStmt:tactic; refine ⟨?_, $hWId⟩; svm_struct_congr using [$hEqId, $hWId, $hvId]))
    elabCommand (← `(command| theorem $(mkF "set_" f.name "_read")
        ($ptrId : LeanSVM.Ptr) ($vId : $ty) {$sId $sPostId : LeanSVM.SvmState}
        ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId) ($hOkId : $setId $ptrId $vId $sId = .ok () $sPostId) :
        $readId $sPostId $ptrId = { $readId $sId $ptrId with $(f.stxId):ident := $vId } :=
      ($(mkF "read_after_set_" f.name) $ptrId $vId $sId $sPostId $hvId $hOkId).1))
    elabCommand (← `(command| theorem $(mkF "set_" f.name "_writesWithin_field")
        ($ptrId : LeanSVM.Ptr) ($vId : $ty) ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId) :
        LeanSVM.Verify.WritesWithin (LeanSVM.Verify.inSpan ($ptrId + $fOffId) $wLit)
          ($setId $ptrId $vId) :=
      $ops.fieldWW $hvId (by decide)))
    elabCommand (← `(command| theorem $(mkF "set_" f.name "_writesWithin")
        (base : LeanSVM.Ptr) (v : $ty) ($hvId : LeanSVM.Verify.SpanValid base $szId) :
        LeanSVM.Verify.WritesWithin (LeanSVM.Verify.inSpan base $szId) ($setId base v) :=
      $ops.writesW $hvId (by decide)))
    if f.kind == .u8 then
      elabCommand (← `(command| theorem $(mkF "set_" f.name "_memStackOr")
          ($ptrId : LeanSVM.Ptr) ($vId : $ty) ($sId $sPostId : LeanSVM.SvmState)
          ($hOkId : $setId $ptrId $vId $sId = .ok () $sPostId) :
          LeanSVM.Verify.MemStackOr $sId $sPostId (LeanSVM.Verify.inSpan ($ptrId + $fOffId) $wLit) :=
        $ops.memStackOr $hOkId))
    else
      elabCommand (← `(command| theorem $(mkF "set_" f.name "_memStackOr")
          ($ptrId : LeanSVM.Ptr) ($vId : $ty) ($sId $sPostId : LeanSVM.SvmState)
          ($hNWId : ($ptrId + $fOffId).toNat + $wLit ≤ 2 ^ 64)
          ($hOkId : $setId $ptrId $vId $sId = .ok () $sPostId) :
          LeanSVM.Verify.MemStackOr $sId $sPostId (LeanSVM.Verify.inSpan ($ptrId + $fOffId) $wLit) :=
        $ops.memStackOr $hNWId $hOkId))
    elabCommand (← `(command| theorem $(mkF "set_" f.name "_memStackOr_struct")
        ($ptrId : LeanSVM.Ptr) ($vId : $ty) ($sId $sPostId : LeanSVM.SvmState)
        ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId)
        ($hOkId : $setId $ptrId $vId $sId = .ok () $sPostId) :
        LeanSVM.Verify.MemStackOr $sId $sPostId (LeanSVM.Verify.inSpan $ptrId $szId) :=
      LeanSVM.Verify.MemStackOr.of_acc_writesWithin
        ($(mkF "set_" f.name "_writesWithin") $ptrId $vId $hvId) $hOkId))
    elabCommand (← `(command| theorem $(mkF "set_" f.name "_stackSp")
        ($ptrId : LeanSVM.Ptr) ($vId : $ty) ($sId $sPostId : LeanSVM.SvmState)
        ($hOkId : $setId $ptrId $vId $sId = .ok () $sPostId) : ($sPostId).stackSp = ($sId).stackSp :=
      $ops.stackSp $hOkId))
    elabCommand (← `(command| theorem $(mkF "set_" f.name "_preserves_meta")
        ($ptrId : LeanSVM.Ptr) ($vId : $ty) ($sId $sPostId : LeanSVM.SvmState)
        ($hOkId : $setId $ptrId $vId $sId = .ok () $sPostId) :
        ($sPostId).cpiTrace = ($sId).cpiTrace ∧ ($sPostId).cpiHandler = ($sId).cpiHandler ∧
        ($sPostId).callerProgramId = ($sId).callerProgramId ∧ ($sPostId).slot = ($sId).slot :=
      $ops.presMeta $hOkId))
    elabCommand (← `(command| theorem $(mkF "set_" f.name "_succeeds")
        ($ptrId : LeanSVM.Ptr) ($vId : $ty) ($sId : LeanSVM.SvmState)
        ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId) :
        ∃ $sPostId:ident, $setId $ptrId $vId $sId = .ok () $sPostId ∧
          $readId $sPostId $ptrId = { $readId $sId $ptrId with $(f.stxId):ident := $vId } ∧
          LeanSVM.Verify.MemStackOr $sId $sPostId (LeanSVM.Verify.inSpan $ptrId $szId) ∧
          ($sPostId).stackSp = ($sId).stackSp :=
      let hOk : $setId $ptrId $vId $sId = .ok () _ := $ops.setOkSelf $ptrId $fOffId $vId $sId
      ⟨_, hOk, ($(mkF "read_after_set_" f.name) $ptrId $vId $sId _ $hvId hOk).1,
        $(mkF "set_" f.name "_memStackOr_struct") $ptrId $vId $sId _ $hvId hOk,
        $(mkF "set_" f.name "_stackSp") $ptrId $vId $sId _ hOk⟩))
    if f.kind == .u64 then
      let addId := mkF "add_" f.name; let subId := mkF "sub_" f.name
      elabCommand (← `(command| @[inline] def $addId (base d : UInt64) (err : UInt64 := LeanSVM.Err.arithmeticOverflow) :
        LeanSVM.SolanaM UInt64 := LeanSVM.Verify.addU64AtErr base $fOffId d err))
      elabCommand (← `(command| @[inline] def $subId (base d : UInt64) (err : UInt64 := LeanSVM.Err.arithmeticOverflow) :
        LeanSVM.SolanaM UInt64 := LeanSVM.subU64At base $fOffId d err))
      elabCommand (← `(command| theorem $(mkF "read_after_add_" f.name)
          (base d r : UInt64) (s s' : LeanSVM.SvmState)
          ($hvId : LeanSVM.Verify.SpanValid base $szId) {err : UInt64} (h : $addId base d err s = .ok r s') :
          let st := $readId s base
          $readId s' base = { st with $(f.stxId):ident := st.$(f.stxId) + d } ∧
          r = st.$(f.stxId) + d ∧ r.toNat = st.$(f.stxId).toNat + d.toNat ∧
          st.$(f.stxId).toNat + d.toNat < 2 ^ 64 ∧ LeanSVM.Verify.StructMemWrites base [⟨$fOffId, 8⟩] s s' := by
        have ⟨$hEqId, hR, hNat, hNo, $hWId⟩ := LeanSVM.Verify.addU64AtErr_spec_struct $hvId (by decide) h
        refine ⟨?_, hR, hNat, hNo, $hWId⟩; svm_struct_congr using [$hEqId, $hWId, $hvId]))
      elabCommand (← `(command| theorem $(mkF "read_after_sub_" f.name)
          (base d err r : UInt64) (s s' : LeanSVM.SvmState)
          ($hvId : LeanSVM.Verify.SpanValid base $szId) (h : $subId base d err s = .ok r s') :
          let st := $readId s base
          $readId s' base = { st with $(f.stxId):ident := st.$(f.stxId) - d } ∧
          r = st.$(f.stxId) - d ∧ r.toNat = st.$(f.stxId).toNat - d.toNat ∧
          d.toNat ≤ st.$(f.stxId).toNat ∧ LeanSVM.Verify.StructMemWrites base [⟨$fOffId, 8⟩] s s' := by
        have ⟨$hEqId, hR, hNat, hLe, $hWId⟩ := LeanSVM.Verify.subU64At_spec_struct $hvId (by decide) h
        refine ⟨?_, hR, hNat, hLe, $hWId⟩; svm_struct_congr using [$hEqId, $hWId, $hvId]))
    if f.kind == .pubkey then
      let copyId := mkF "copy_" f.name; let reqId := mkF "require_" f.name; let reqNeId := mkF "require_ne_" f.name
      elabCommand (← `(command| @[inline] def $(mkF "ptr_" f.name) (base : LeanSVM.Ptr) : LeanSVM.Ptr := base + $fOffId))
      elabCommand (← `(command| @[inline] def $copyId (base src : LeanSVM.Ptr) : LeanSVM.SolanaM Unit := LeanSVM.pubkeyCopy (base + $fOffId) src))
      elabCommand (← `(command| @[inline] def $(mkF "eq_" f.name) (base other : LeanSVM.Ptr) : LeanSVM.SolanaM Bool := LeanSVM.pubkeyEq (base + $fOffId) other))
      elabCommand (← `(command| @[inline] def $reqId (base other : LeanSVM.Ptr) (err : UInt64 := LeanSVM.Err.illegalOwner) : LeanSVM.SolanaM Unit := LeanSVM.requireKeyEq (base + $fOffId) other err))
      elabCommand (← `(command| @[inline] def $reqNeId (base other : LeanSVM.Ptr) (err : UInt64 := LeanSVM.Err.invalidAccountData) : LeanSVM.SolanaM Unit := LeanSVM.requireKeyNe (base + $fOffId) other err))
      elabCommand (← `(command| theorem $(mkF "read_after_copy_" f.name)
          (base src : LeanSVM.Ptr) (s s' : LeanSVM.SvmState) ($hvId : LeanSVM.Verify.SpanValid base $szId)
          (hDisj : LeanSVM.Verify.spansDisjoint (base + $fOffId) 32 src 32)
          (hSrcNW : src.toNat + 32 ≤ 2 ^ 64) (h : $copyId base src s = .ok () s') :
          $readId s' base = { $readId s base with $(f.stxId):ident := LeanSVM.Verify.readPubkey s src } ∧
          LeanSVM.Verify.StructMemWrites base [⟨$fOffId, 32⟩] s s' := by
        have ⟨$hEqId, $hWId⟩ := LeanSVM.Verify.copyPubkeyAt_spec $hvId (by decide) hDisj hSrcNW h
        refine ⟨?_, $hWId⟩; svm_struct_congr using [$hEqId, $hWId, $hvId]))
      elabCommand (← `(command| theorem $(mkF "require_" f.name "_ok_iff")
          (base other err : LeanSVM.Ptr) (s s' : LeanSVM.SvmState) :
          $reqId base other err s = .ok () s' ↔ ($readId s base).$(f.stxId) = LeanSVM.Verify.readPubkey s other ∧ s' = s :=
        LeanSVM.Verify.requireKeyEq_ok_iff (base + $fOffId) other err s s'))
      elabCommand (← `(command| theorem $(mkF "require_ne_" f.name "_ok_iff")
          (base other : LeanSVM.Ptr) (err : UInt64) (s s' : LeanSVM.SvmState) :
          $reqNeId base other err s = .ok () s' ↔ ($readId s base).$(f.stxId) ≠ LeanSVM.Verify.readPubkey s other ∧ s' = s :=
        LeanSVM.Verify.requireKeyNe_ok_iff (base + $fOffId) other err s s'))
  elabCommand (← `(command| theorem $agreeId {$s1Id $s2Id : LeanSVM.SvmState} {base : LeanSVM.Ptr}
      ($hvId : LeanSVM.Verify.SpanValid base $szId) ($hAgreeId : LeanSVM.Verify.AccMemUnchanged $s1Id $s2Id base $szId) :
      $readId $s2Id base = $readId $s1Id base := by svm_struct_congr using [$hAgreeId, $hvId]))
  elabCommand (← `(command| theorem $(mkP "read_congr") {$sId $sPostId : LeanSVM.SvmState} {$ptrId : LeanSVM.Ptr}
      ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId)
      ($hOkId : ∀ a, LeanSVM.Verify.inSpan $ptrId $szId a → ($sPostId).mem a = ($sId).mem a) :
      $readId $sPostId $ptrId = $readId $sId $ptrId :=
    $agreeId $hvId fun a ha => ($hOkId a ha).symm))
  elabCommand (← `(command| theorem $(mkP "read_of_memEqOutside") {$sId $sPostId : LeanSVM.SvmState}
      {$ptrId : LeanSVM.Ptr} {R : LeanSVM.Ptr → Prop} ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId)
      ($hOkId : LeanSVM.Verify.memEqOutside ($sPostId).mem ($sId).mem R)
      (hR : ∀ x, LeanSVM.Verify.inSpan $ptrId $szId x → ¬ R x) :
      $readId $sPostId $ptrId = $readId $sId $ptrId :=
    $(mkP "read_congr") $hvId fun a ha => $hOkId a (hR a ha)))
  elabCommand (← `(command| theorem $(mkP "read_of_writesWithin") {α : Type} {op : LeanSVM.SolanaM α}
      {R : LeanSVM.Ptr → Prop} {r : α} {$sId $sPostId : LeanSVM.SvmState} {$ptrId : LeanSVM.Ptr}
      ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId) (hw : LeanSVM.Verify.WritesWithin R op)
      (hrun : op $sId = .ok r $sPostId) (hR : ∀ x, LeanSVM.Verify.inSpan $ptrId $szId x → ¬ R x) :
      $readId $sPostId $ptrId = $readId $sId $ptrId :=
    $(mkP "read_of_memEqOutside") $hvId (hw $sId r $sPostId hrun) hR))
  elabCommand (← `(command| theorem $(mkP "read_of_disjoint_write") {α : Type} {op : LeanSVM.SolanaM α}
      {q w : LeanSVM.Ptr} {r : α} {$sId $sPostId : LeanSVM.SvmState} {$ptrId : LeanSVM.Ptr}
      ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId)
      (hw : LeanSVM.Verify.WritesWithin (LeanSVM.Verify.inSpan q w) op)
      (hd : LeanSVM.Verify.spansDisjoint q w $ptrId $szId) (hrun : op $sId = .ok r $sPostId) :
      $readId $sPostId $ptrId = $readId $sId $ptrId :=
    $(mkP "read_of_writesWithin") $hvId hw hrun fun _ hx => LeanSVM.Verify.not_inSpan_of_spansDisjoint hd hx))
  unless fields.any (·.name == `zero) do
    let zeroVals ← fields.toArray.mapM fun f =>
      if f.kind == .pubkey then `(LeanSVM.Verify.Pubkey.zero) else `((0 : $(f.kind.ops.ty)))
    let zeroId := mkP "zero"
    elabCommand (← `(command| def $zeroId : $structId := ⟨$[$zeroVals],*⟩))
    if maxEnd % 8 == 0 && 0 < maxEnd then
      let hzId := mkP "hz"
      elabCommand (← `(command| theorem $(mkP "zeroWords_read") ($ptrId : LeanSVM.Ptr)
          {$sId $sPostId : LeanSVM.SvmState} ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId)
          ($hOkId : LeanSVM.CPI.zeroWords $ptrId 0 ($szId >>> 3) $sId = .ok () $sPostId) :
          $readId $sPostId $ptrId = $zeroId := by
        have $hzId := (LeanSVM.Verify.zeroWords_span $hvId (by decide) $hOkId).1
        svm_struct_congr using [$hvId, $hzId]))
      elabCommand (← `(command| theorem $(mkP "zeroInit") ($ptrId : LeanSVM.Ptr)
          {$sId $sPostId : LeanSVM.SvmState} ($hvId : LeanSVM.Verify.SpanValid $ptrId $szId)
          ($hOkId : LeanSVM.CPI.zeroWords $ptrId 0 ($szId >>> 3) $sId = .ok () $sPostId) :
          $readId $sPostId $ptrId = $zeroId ∧
            LeanSVM.Verify.memEqOutside ($sPostId).mem ($sId).mem (LeanSVM.Verify.inSpan $ptrId $szId) ∧
            ($sPostId).stackSp = ($sId).stackSp :=
        have $hzId := LeanSVM.Verify.zeroWords_span $hvId (by decide) $hOkId
        ⟨$(mkP "zeroWords_read") $ptrId $hvId $hOkId, $hzId.2.1, $hzId.2.2⟩))
  elabCommand (← `(command| theorem $(mkP "read_eq_of_memStackOr") {s1 s2 : LeanSVM.SvmState} {base : LeanSVM.Ptr}
      (hv : LeanSVM.Verify.SpanValid base $szId) {W : LeanSVM.Ptr → Prop}
      (hMem : LeanSVM.Verify.MemStackOr s1 s2 W) (hDisj : ∀ x, LeanSVM.Verify.inSpan base $szId x → ¬ W x) :
      $readId s2 base = $readId s1 base := $agreeId hv (hMem.accMemUnchanged hv hDisj)))
  elabCommand (← `(command| theorem $(mkP "read_eq_of_structMemWrites") {s1 s2 : LeanSVM.SvmState}
      {base otherBase otherSz : LeanSVM.Ptr} {allowed : List LeanSVM.Verify.FieldSpan}
      (hv : LeanSVM.Verify.SpanValid base $szId) (hvO : LeanSVM.Verify.SpanValid otherBase otherSz)
      (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ otherSz.toNat)
      (hDisj : LeanSVM.Verify.spansDisjoint base $szId otherBase otherSz)
      (hW : LeanSVM.Verify.StructMemWrites otherBase allowed s1 s2) : $readId s2 base = $readId s1 base :=
    $agreeId hv (LeanSVM.Verify.accUnch_of_structWrites_disj hv hvO hFit hDisj hW)))
  let hSzId := mkP "hSz"
  let preRws ← fields.toArray.mapM fun f => do
    let wLit : Term := Syntax.mkNumLit (toString f.kind.ops.width)
    `(Lean.Parser.Tactic.rwRule| $(f.kind.ops.pre) $bId $hndId (off := $(mkF "" f.name "Off"))
      (Nat.le_trans (by decide : ($(mkF "" f.name "Off")).toNat + $wLit ≤ ($szId).toNat) $hSzId))
  elabCommand (← `(command| theorem $(mkP "readBytes_eq_read_pre")
      {c : LeanSVM.Verify.Chain} {metas : List LeanSVM.Verify.TxAccMeta}
      {signers : List LeanSVM.Verify.Pubkey} {ix : ByteArray} {progId : LeanSVM.Verify.Pubkey}
      {k : Nat} ($bId : LeanSVM.Verify.TxSlotBundle c metas signers ix progId k)
      {i : Fin k} ($hndId : ($bId).nonDup i = true) ($hSzId : ($szId).toNat ≤ (($bId).acct i).data.size) :
      $rbId (($bId).acct i).data = $readId ($bId).sPre (($bId).dataPtr i.val) := by unfold $rbId $readId; rw [$[$preRws],*]))
  let rbRws ← fields.toArray.mapM fun f => do
    let wLit : Term := Syntax.mkNumLit (toString f.kind.ops.width)
    `(Lean.Parser.Tactic.rwRule| $(f.kind.ops.rb) (off := $(mkF "" f.name "Off")) (by assumption)
      (Nat.le_trans (by decide : ($(mkF "" f.name "Off")).toNat + $wLit ≤ ($szId).toNat) $hSzId))
  elabCommand (← `(command| theorem $(mkP "readBytes_commitTx")
      {c : LeanSVM.Verify.Chain} {metas : List LeanSVM.Verify.TxAccMeta}
      {signers : List LeanSVM.Verify.Pubkey} {ix : ByteArray} {progId : LeanSVM.Verify.Pubkey}
      {k : Nat} (b : LeanSVM.Verify.TxSlotBundle c metas signers ix progId k)
      {s0 sPost : LeanSVM.SvmState} (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
      (hFrame : LeanSVM.Verify.MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
      {i : Fin k} (hnd : b.nonDup i = true) {oldAcct : LeanSVM.Verify.ChainAcct}
      (hOld : c.accts (b.key i) = some oldAcct) ($hSzId : ($szId).toNat ≤ oldAcct.data.size)
      (hWrt : LeanSVM.Verify.metaIsWritable metas (b.key i) = true) :
      ∃ a', (LeanSVM.Verify.commitTx c metas signers sPost).accts (b.key i) = some a' ∧
        a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
        $rbId a'.data = $readId sPost (b.dataPtr i.val) := by
    obtain ⟨a', hC, hO, hS, hE, hB8, hB16, hB32, hB64, hBPk⟩ :=
      b.commitTx_dirty_readback_of_dataWrites hs0 hFrame hnd hOld hWrt
    rw [← hS] at hB8 hB16 hB32 hB64 hBPk $hSzId
    refine ⟨a', hC, hO, hS, hE, ?_⟩; unfold $rbId $readId; rw [$[$rbRws],*]))
  let vId := mkP "v"; let writeId := mkP "write"
  let setStmts ← fields.toArray.mapM fun f =>
    `(Lean.Parser.Term.doSeqItem| ($(mkF "set_" f.name) $baseId ($vId).$(f.stxId)))
  elabCommand (← `(command| @[inline] def $writeId ($baseId : LeanSVM.Ptr) ($vId : $structId) : LeanSVM.SolanaM Unit := do $[$setStmts]*))
  let wwList ← fields.toArray.mapM fun f =>
    `($(mkF "set_" f.name "_writesWithin") $baseId ($vId).$(f.stxId) $hvId)
  let wwExpr ← if wwList.size == 1 then pure wwList[0]!
    else
      let mut acc := wwList.back!
      for idx in [1 : wwList.size] do
        acc ← `(LeanSVM.Verify.WritesWithin.seqRight $(wwList[wwList.size - 1 - idx]!) $acc)
      pure acc
  elabCommand (← `(command| theorem $(mkP "write_writesWithin")
      ($baseId : LeanSVM.Ptr) ($vId : $structId) ($hvId : LeanSVM.Verify.SpanValid $baseId $szId) :
      LeanSVM.Verify.WritesWithin (LeanSVM.Verify.inSpan $baseId $szId) ($writeId $baseId $vId) := by
    unfold $writeId; exact $wwExpr))
  let nF := fields.length; let hWrId := mkP "h"; let sPostId := mkP "s'"
  let mut wrTacs : Array (TSyntax `tactic) := #[← `(tactic| unfold $writeId at $hWrId:ident)]
  for idx in [0 : nF - 1] do
    let sNxt := mkP s!"sw_{idx + 1}"; let hStep := mkP s!"hwStep_{idx}"
    wrTacs := wrTacs.push (← `(tactic| rcases (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $hWrId with ⟨_, $sNxt:ident, $hStep:ident, $hWrId:ident⟩))
  let mut hwTerms : Array Term := #[]
  let mut hrRules : Array (TSyntax `Lean.Parser.Tactic.rwRule) := #[]
  for idx in [0 : nF] do
    let f := fields[idx]!
    let sPre := if idx == 0 then sId else mkP s!"sw_{idx}"
    let sPost := if idx == nF - 1 then sPostId else mkP s!"sw_{idx + 1}"
    let hIn := if idx == nF - 1 then hWrId else mkP s!"hwStep_{idx}"
    let hrId := mkP s!"hr_{idx}"; let hwId := mkP s!"hw_{idx}"
    wrTacs := wrTacs.push (← `(tactic| have ⟨$hrId:ident, $hwId:ident⟩ := $(mkF "read_after_set_" f.name) $baseId ($vId).$(f.stxId) $sPre $sPost $hvId $hIn))
    hwTerms := hwTerms.push hwId
    hrRules := hrRules.push (← `(Lean.Parser.Tactic.rwRule| $hrId:ident))
  let mut hwUnion := hwTerms[0]!
  for idx in [1 : hwTerms.size] do
    hwUnion ← `(LeanSVM.Verify.StructMemWrites.union $hwUnion $(hwTerms[idx]!))
  let hrRulesRev := hrRules.reverse
  wrTacs := wrTacs ++ #[
    ← `(tactic| refine ⟨?_, LeanSVM.Verify.StructMemWrites.weaken (a2 := $fsId) (by decide) $hwUnion⟩),
    ← `(tactic| rw [$[$hrRulesRev],*])]
  elabCommand (← `(command| theorem $(mkP "read_after_write")
      ($baseId : LeanSVM.Ptr) ($vId : $structId) ($sId $sPostId : LeanSVM.SvmState)
      ($hvId : LeanSVM.Verify.SpanValid $baseId $szId) ($hWrId : $writeId $baseId $vId $sId = .ok () $sPostId) :
      $readId $sPostId $baseId = $vId ∧ LeanSVM.Verify.StructMemWrites $baseId $fsId $sId $sPostId := by $[$wrTacs]*))
  elabCommand (← `(command| def $(mkP "toTypedArraySlot") : LeanSVM.Verify.TypedArraySlot $structId where
      stride := $szId
      decode := $readId
      write := $writeId
      decodeLocal := fun hv hEq => $agreeId hv (fun _ hx => (hEq _ hx).symm)
      writeFrame := fun hv => $(mkP "write_writesWithin") _ _ hv
      writeRead := fun hv h => ($(mkP "read_after_write") _ _ _ _ hv h).1))
  elabCommand (← `(command| end $structId))

end Meta
end LeanSVM.Verify

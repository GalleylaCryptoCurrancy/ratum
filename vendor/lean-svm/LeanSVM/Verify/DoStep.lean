/-
  LeanSVM.Verify.DoStep
  Reusable `SolanaM` verification combinator library providing zero-boilerplate:
    1. Monad-peeling combinators (`do_bind_ok_iff`, `do_pure_ok_iff`, `do_fail_ne_ok`,
       `do_require_ok_iff`, `do_require_bind_ok`, `do_ite_ok_iff`, `do_cond_ok_iff`,
       `do_when_ok_iff`, `do_unless_ok_iff`, `do_readU8/16/32/64_ok`, `do_writeU8/16/32/64_ok`,
       `do_rawReadU*/rawWriteU*_ok`, `do_readDataU*/writeDataU*_ok`,
       `do_getClockSlot_ok`, `do_getSlot_ok`).
    2. Checked in-memory arithmetic & field helpers (`memAddU64_ok`, `memSubU64_ok`,
       `memAddU64_writesWithin`, `memSubU64_writesWithin`,
       `memLoadAddStoreU64_ok`, `memLoadSubStoreU64_ok`).
    3. `inSpan` / `inSpanNat` disjointness, containment, frame chaining, and
       `memEqOutside` readback preservation combinators (`inSpan_disjoint_left/right`,
       `inSpan_sub_of_le`, `readU8/16/32/64/Pubkey_eq_of_mem_eq_outside`,
       `writesWithin_mono`, `writesWithin_compose_union`, `memEqOutside_trans_union`).
    4. Account-slot & `commitTx` field preservation / readback helpers bridging
       `memEqOutside sPost.mem (serializeTx ...).mem W` directly to `commitTx c metas signers sPost`
       (`commitTx_none_implies_dataLen_zero_of_header_preserved`,
       `commitTx_owner/lamports/dataLen/readU8/readU32/readU64/readPubkey_eq_of_mem_eq_outside`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat/recDepth bumps.
-/
import LeanSVM.Verify.CommitLift

namespace LeanSVM.Verify.DoStep

open LeanSVM LeanSVM.Verify

/-! ### 1. Monad-Peeling Combinators (`SolanaM`) -/

/-- Peel a monadic bind `m >>= f` succeeding with `.ok b s'`. -/
theorem do_bind_ok_iff {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (b : β) (s s' : SvmState) :
    (m >>= f) s = .ok b s' ↔ ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' :=
  bind_ok_iff m f b s s'

/-- Peel a bind whose prefix `m` is `PureM`, eliminating the intermediate state variable. -/
theorem do_bind_pure_ok_iff {α β : Type} {m : SolanaM α} (hm : PureM m)
    (f : α → SolanaM β) (b : β) (s s' : SvmState) :
    (m >>= f) s = .ok b s' ↔ ∃ a, m s = .ok a s ∧ f a s = .ok b s' := by
  rw [bind_ok_iff]
  exact ⟨fun ⟨a, s1, h1, h2⟩ => by have hs1 := hm s a s1 h1; subst hs1; exact ⟨a, h1, h2⟩,
         fun ⟨a, h1, h2⟩ => ⟨a, s, h1, h2⟩⟩

theorem do_seqRight_ok_iff {α β : Type} (m : SolanaM α) (n : SolanaM β) (b : β) (s s' : SvmState) :
    (m >>= fun _ => n) s = .ok b s' ↔ ∃ a s1, m s = .ok a s1 ∧ n s1 = .ok b s' :=
  bind_ok_iff m (fun _ => n) b s s'

theorem do_pure_ok_iff {α : Type} (a b : α) (s s' : SvmState) :
    (Pure.pure a : SolanaM α) s = .ok b s' ↔ b = a ∧ s' = s :=
  pure_ok_iff a b s s'

theorem do_solanaPure_ok_iff {α : Type} (a b : α) (s s' : SvmState) :
    SolanaM.pure a s = .ok b s' ↔ b = a ∧ s' = s :=
  pure_ok_iff a b s s'

theorem do_fail_ne_ok {α : Type} (code : UInt64) (a : α) (s s' : SvmState) :
    (SolanaM.fail code : SolanaM α) s ≠ .ok a s' :=
  fun h => (fail_ok_iff code a s s').mp h

theorem do_fail_ok_iff {α : Type} (code : UInt64) (a : α) (s s' : SvmState) :
    (SolanaM.fail code : SolanaM α) s = .ok a s' ↔ False :=
  fail_ok_iff code a s s'

theorem do_require_ok_iff (cond : Bool) (code : UInt64) (u : Unit) (s s' : SvmState) :
    SolanaM.require cond code s = .ok u s' ↔ cond = true ∧ s' = s :=
  require_ok_iff cond code u s s'

theorem do_require_ok {cond : Bool} {code : UInt64} {u : Unit} {s s' : SvmState}
    (h : SolanaM.require cond code s = .ok u s') : cond = true ∧ s' = s :=
  (require_ok_iff cond code u s s').mp h

/-- One-step peel of `SolanaM.require cond code >>= f` (eliminates intermediate `Unit` and state). -/
theorem do_require_bind_ok {β : Type} (cond : Bool) (code : UInt64) (f : Unit → SolanaM β)
    (b : β) (s s' : SvmState) :
    (SolanaM.require cond code >>= f) s = .ok b s' ↔ cond = true ∧ f () s = .ok b s' := by
  rw [bind_ok_iff]
  exact ⟨fun ⟨u, s1, hr, hf⟩ => by
      rcases (require_ok_iff cond code u s s1).mp hr with ⟨hc, rfl⟩; cases u; exact ⟨hc, hf⟩,
    fun ⟨hc, hf⟩ => ⟨(), s, (require_ok_iff cond code () s s).mpr ⟨hc, rfl⟩, hf⟩⟩

theorem do_ite_ok_iff {α : Type} (c : Prop) [Decidable c] (t e : SolanaM α)
    (a : α) (s s' : SvmState) :
    (if c then t else e) s = .ok a s' ↔ (c ∧ t s = .ok a s') ∨ (¬ c ∧ e s = .ok a s') := by
  by_cases hc : c <;> simp [hc]

theorem do_cond_ok_iff {α : Type} (b : Bool) (t e : SolanaM α) (a : α) (s s' : SvmState) :
    (if b then t else e) s = .ok a s' ↔ (b = true ∧ t s = .ok a s') ∨ (b = false ∧ e s = .ok a s') := by
  cases b <;> simp

/-- Peel a `do`-block one-armed `if c then m` (`if c then m else pure ()`). -/
theorem do_when_ok_iff (c : Prop) [Decidable c] (m : SolanaM Unit) (u : Unit) (s s' : SvmState) :
    (if c then m else pure ()) s = .ok u s' ↔ (c ∧ m s = .ok u s') ∨ (¬ c ∧ s' = s) := by
  cases u; by_cases hc : c <;> simp [hc, pure_ok_iff]

/-- Peel a `do`-block `unless c do m` (`if c then pure () else m`). -/
theorem do_unless_ok_iff (c : Prop) [Decidable c] (m : SolanaM Unit) (u : Unit) (s s' : SvmState) :
    (if c then pure () else m) s = .ok u s' ↔ (c ∧ s' = s) ∨ (¬ c ∧ m s = .ok u s') := by
  cases u; by_cases hc : c <;> simp [hc, pure_ok_iff]

/-! #### Memory Load / Store & Clock Slot Peeling -/

theorem do_readU8_ok {ptr off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : loadU8 ptr off s = .ok v s') : v = s.readU8 (ptr + off) ∧ s' = s := (loadU8_ok_iff ..).mp h
theorem do_readU16_ok {ptr off : UInt64} {v : UInt16} {s s' : SvmState}
    (h : loadU16 ptr off s = .ok v s') : v = s.readU16 (ptr + off) ∧ s' = s := (loadU16_ok_iff ..).mp h
theorem do_readU32_ok {ptr off : UInt64} {v : UInt32} {s s' : SvmState}
    (h : loadU32 ptr off s = .ok v s') : v = s.readU32 (ptr + off) ∧ s' = s := (loadU32_ok_iff ..).mp h
theorem do_readU64_ok {ptr off : UInt64} {v : UInt64} {s s' : SvmState}
    (h : loadU64 ptr off s = .ok v s') : v = s.readU64 (ptr + off) ∧ s' = s := (loadU64_ok_iff ..).mp h

theorem do_loadU8_ok {ptr off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : loadU8 ptr off s = .ok v s') : v = s.readU8 (ptr + off) ∧ s' = s := (loadU8_ok_iff ..).mp h
theorem do_loadU16_ok {ptr off : UInt64} {v : UInt16} {s s' : SvmState}
    (h : loadU16 ptr off s = .ok v s') : v = s.readU16 (ptr + off) ∧ s' = s := (loadU16_ok_iff ..).mp h
theorem do_loadU32_ok {ptr off : UInt64} {v : UInt32} {s s' : SvmState}
    (h : loadU32 ptr off s = .ok v s') : v = s.readU32 (ptr + off) ∧ s' = s := (loadU32_ok_iff ..).mp h
theorem do_loadU64_ok {ptr off : UInt64} {v : UInt64} {s s' : SvmState}
    (h : loadU64 ptr off s = .ok v s') : v = s.readU64 (ptr + off) ∧ s' = s := (loadU64_ok_iff ..).mp h

theorem do_rawReadU8_ok {ptr : Ptr} {v : UInt8} {s s' : SvmState}
    (h : rawLoadU8 ptr s = .ok v s') : v = s.readU8 ptr ∧ s' = s := (rawLoadU8_ok_iff ..).mp h
theorem do_rawReadU32_ok {ptr : Ptr} {v : UInt32} {s s' : SvmState}
    (h : rawLoadU32 ptr s = .ok v s') : v = s.readU32 ptr ∧ s' = s := (rawLoadU32_ok_iff ..).mp h
theorem do_rawReadU64_ok {ptr : Ptr} {v : UInt64} {s s' : SvmState}
    (h : rawLoadU64 ptr s = .ok v s') : v = s.readU64 ptr ∧ s' = s := (rawLoadU64_ok_iff ..).mp h

theorem do_readDataU8_ok {acc : AccountView} {off : UInt64} {v : UInt8} {s s' : SvmState}
    (h : AccountView.readDataU8 acc off s = .ok v s') :
    v = s.readU8 (acc + (ABI.accDataOffset + off)) ∧ s' = s := (rawLoadU8_ok_iff ..).mp h
theorem do_readDataU32_ok {acc : AccountView} {off : UInt64} {v : UInt32} {s s' : SvmState}
    (h : AccountView.readDataU32 acc off s = .ok v s') :
    v = s.readU32 (acc + (ABI.accDataOffset + off)) ∧ s' = s := (rawLoadU32_ok_iff ..).mp h
theorem do_readDataU64_ok {acc : AccountView} {off : UInt64} {v : UInt64} {s s' : SvmState}
    (h : AccountView.readDataU64 acc off s = .ok v s') :
    v = s.readU64 (acc + (ABI.accDataOffset + off)) ∧ s' = s := (rawLoadU64_ok_iff ..).mp h

theorem do_rawWriteU8_ok {ptr : Ptr} {v : UInt8} {u : Unit} {s s' : SvmState}
    (h : rawStoreU8 ptr v s = .ok u s') :
    s' = s.writeU8 ptr v ∧ s'.readU8 ptr = v ∧ memEqOutside s'.mem s.mem (inSpan ptr 1) := by
  have hs' := (rawStoreU8_ok_iff ..).mp h; subst hs'
  exact ⟨rfl, readU8_writeU8_same s ptr v, fun x hx => mem_writeU8_outside s ptr x v hx⟩

theorem do_rawWriteU16_ok {ptr : Ptr} {v : UInt16} {u : Unit} {s s' : SvmState}
    (hNW : ptr.toNat + 2 ≤ 2 ^ 64) (h : rawStoreU16 ptr v s = .ok u s') :
    s' = s.writeU16 ptr v ∧ s'.readU16 ptr = v ∧ memEqOutside s'.mem s.mem (inSpan ptr 2) := by
  have hs' := (rawStoreU16_ok_iff ..).mp h; subst hs'
  exact ⟨rfl, readU16_writeU16_same s ptr v, fun x hx => mem_writeU16_outside s ptr x v hNW hx⟩

theorem do_rawWriteU32_ok {ptr : Ptr} {v : UInt32} {u : Unit} {s s' : SvmState}
    (hNW : ptr.toNat + 4 ≤ 2 ^ 64) (h : rawStoreU32 ptr v s = .ok u s') :
    s' = s.writeU32 ptr v ∧ s'.readU32 ptr = v ∧ memEqOutside s'.mem s.mem (inSpan ptr 4) := by
  have hs' := (rawStoreU32_ok_iff ..).mp h; subst hs'
  exact ⟨rfl, readU32_writeU32_same s ptr v, fun x hx => mem_writeU32_outside s ptr x v hNW hx⟩

theorem do_rawWriteU64_ok {ptr v : UInt64} {u : Unit} {s s' : SvmState}
    (hNW : ptr.toNat + 8 ≤ 2 ^ 64) (h : rawStoreU64 ptr v s = .ok u s') :
    s' = s.writeU64 ptr v ∧ s'.readU64 ptr = v ∧ memEqOutside s'.mem s.mem (inSpan ptr 8) := by
  have hs' := (rawStoreU64_ok_iff ..).mp h; subst hs'
  exact ⟨rfl, SvmState.readU64_writeU64_same s ptr v, fun x hx => mem_writeU64_outside_span s ptr x v hNW hx⟩

theorem do_writeU8_ok {ptr off : UInt64} {v : UInt8} {u : Unit} {s s' : SvmState}
    (h : storeU8 ptr off v s = .ok u s') :
    s' = s.writeU8 (ptr + off) v ∧ s'.readU8 (ptr + off) = v ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 1) := do_rawWriteU8_ok h

theorem do_writeU16_ok {ptr off : UInt64} {v : UInt16} {u : Unit} {s s' : SvmState}
    (hNW : (ptr + off).toNat + 2 ≤ 2 ^ 64) (h : storeU16 ptr off v s = .ok u s') :
    s' = s.writeU16 (ptr + off) v ∧ s'.readU16 (ptr + off) = v ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 2) := do_rawWriteU16_ok hNW h

theorem do_writeU32_ok {ptr off : UInt64} {v : UInt32} {u : Unit} {s s' : SvmState}
    (hNW : (ptr + off).toNat + 4 ≤ 2 ^ 64) (h : storeU32 ptr off v s = .ok u s') :
    s' = s.writeU32 (ptr + off) v ∧ s'.readU32 (ptr + off) = v ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 4) := do_rawWriteU32_ok hNW h

theorem do_writeU64_ok {ptr off v : UInt64} {u : Unit} {s s' : SvmState}
    (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64) (h : storeU64 ptr off v s = .ok u s') :
    s' = s.writeU64 (ptr + off) v ∧ s'.readU64 (ptr + off) = v ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 8) := do_rawWriteU64_ok hNW h

theorem do_storeU8_ok {ptr off : UInt64} {v : UInt8} {u : Unit} {s s' : SvmState}
    (h : storeU8 ptr off v s = .ok u s') :
    s' = s.writeU8 (ptr + off) v ∧ s'.readU8 (ptr + off) = v ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 1) := do_writeU8_ok h

theorem do_storeU16_ok {ptr off : UInt64} {v : UInt16} {u : Unit} {s s' : SvmState}
    (hNW : (ptr + off).toNat + 2 ≤ 2 ^ 64) (h : storeU16 ptr off v s = .ok u s') :
    s' = s.writeU16 (ptr + off) v ∧ s'.readU16 (ptr + off) = v ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 2) := do_writeU16_ok hNW h

theorem do_storeU32_ok {ptr off : UInt64} {v : UInt32} {u : Unit} {s s' : SvmState}
    (hNW : (ptr + off).toNat + 4 ≤ 2 ^ 64) (h : storeU32 ptr off v s = .ok u s') :
    s' = s.writeU32 (ptr + off) v ∧ s'.readU32 (ptr + off) = v ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 4) := do_writeU32_ok hNW h

theorem do_storeU64_ok {ptr off v : UInt64} {u : Unit} {s s' : SvmState}
    (hNW : (ptr + off).toNat + 8 ≤ 2 ^ 64) (h : storeU64 ptr off v s = .ok u s') :
    s' = s.writeU64 (ptr + off) v ∧ s'.readU64 (ptr + off) = v ∧
    memEqOutside s'.mem s.mem (inSpan (ptr + off) 8) := do_writeU64_ok hNW h

theorem do_pubkeyEq_ok {p1 p2 : Ptr} {b : Bool} {s s' : SvmState}
    (h : pubkeyEq p1 p2 s = .ok b s') :
    b = decide (readPubkey s p1 = readPubkey s p2) ∧ s' = s :=
  (pubkeyEq_ok_iff p1 p2 b s s').mp h

theorem do_checkedAdd64_ok {a b r : UInt64} {s s' : SvmState}
    (h : checkedAdd64 a b s = .ok r s') :
    a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat ∧ s' = s :=
  (checkedAdd64_ok_iff a b r s s').mp h

theorem do_checkedSub64_ok {a b err r : UInt64} {s s' : SvmState}
    (h : checkedSub64 a b err s = .ok r s') :
    b.toNat ≤ a.toNat ∧ r = a - b ∧ r.toNat = a.toNat - b.toNat ∧ s' = s :=
  (checkedSub64_ok_iff a b err r s s').mp h

theorem do_checkedMul64_ok {a b r : UInt64} {s s' : SvmState}
    (h : checkedMul64 a b s = .ok r s') :
    a.toNat * b.toNat < 2 ^ 64 ∧ r = a * b ∧ r.toNat = a.toNat * b.toNat ∧ s' = s :=
  (checkedMul64_ok_iff a b r s s').mp h

theorem do_requireSigner_ok {acc : AccountView} {err : UInt64} {s s' : SvmState}
    (h : requireSigner acc err s = .ok () s') :
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ s' = s :=
  (requireSigner_ok_iff acc err s s').mp h

theorem do_requireWritable_ok {acc : AccountView} {err : UInt64} {s s' : SvmState}
    (h : requireWritable acc err s = .ok () s') :
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s' = s :=
  (requireWritable_ok_iff acc err s s').mp h

theorem do_requireNonDup_ok {acc : AccountView} {err : UInt64} {s s' : SvmState}
    (h : requireNonDup acc err s = .ok () s') :
    s.mem acc = ABI.nonDupMarker ∧ s' = s :=
  (requireNonDup_ok_iff acc err s s').mp h

theorem do_requireKeyEq_ok {p1 p2 : Ptr} {err : UInt64} {s s' : SvmState}
    (h : requireKeyEq p1 p2 err s = .ok () s') :
    readPubkey s p1 = readPubkey s p2 ∧ s' = s :=
  (requireKeyEq_ok_iff p1 p2 err s s').mp h

theorem do_requireKeyNe_ok {p1 p2 : Ptr} {err : UInt64} {s s' : SvmState}
    (h : requireKeyNe p1 p2 err s = .ok () s') :
    readPubkey s p1 ≠ readPubkey s p2 ∧ s' = s :=
  (requireKeyNe_ok_iff p1 p2 err s s').mp h

theorem do_writeDataU8_ok {acc : AccountView} {off : UInt64} {v : UInt8} {u : Unit} {s s' : SvmState}
    (h : AccountView.writeDataU8 acc off v s = .ok u s') :
    s' = s.writeU8 (acc + (ABI.accDataOffset + off)) v ∧
    s'.readU8 (acc + (ABI.accDataOffset + off)) = v ∧
    memEqOutside s'.mem s.mem (inSpan (acc + (ABI.accDataOffset + off)) 1) := do_rawWriteU8_ok h

theorem do_writeDataU32_ok {acc : AccountView} {off : UInt64} {v : UInt32} {u : Unit} {s s' : SvmState}
    (hNW : (acc + (ABI.accDataOffset + off)).toNat + 4 ≤ 2 ^ 64)
    (h : AccountView.writeDataU32 acc off v s = .ok u s') :
    s' = s.writeU32 (acc + (ABI.accDataOffset + off)) v ∧
    s'.readU32 (acc + (ABI.accDataOffset + off)) = v ∧
    memEqOutside s'.mem s.mem (inSpan (acc + (ABI.accDataOffset + off)) 4) := do_rawWriteU32_ok hNW h

theorem do_writeDataU64_ok {acc : AccountView} {off v : UInt64} {u : Unit} {s s' : SvmState}
    (hNW : (acc + (ABI.accDataOffset + off)).toNat + 8 ≤ 2 ^ 64)
    (h : AccountView.writeDataU64 acc off v s = .ok u s') :
    s' = s.writeU64 (acc + (ABI.accDataOffset + off)) v ∧
    s'.readU64 (acc + (ABI.accDataOffset + off)) = v ∧
    memEqOutside s'.mem s.mem (inSpan (acc + (ABI.accDataOffset + off)) 8) := do_rawWriteU64_ok hNW h

theorem do_setReturnData_ok {bytesPtr len : UInt64} {u : Unit} {s s' : SvmState}
    (h : setReturnData bytesPtr len s = .ok u s') :
    len ≤ MAX_RETURN_DATA ∧ (len = 0 ∨ bytesPtr ≠ 0) ∧
    s' = { s with
      returnData := s.readBytes bytesPtr len.toNat,
      returnDataProgramId := s.callerProgramId } :=
  (setReturnData_ok_iff bytesPtr len u s s').mp h

theorem do_getReturnData_ok {dataOutPtr len programIdOutPtr rc : UInt64} {s s' : SvmState}
    (h : getReturnData dataOutPtr len programIdOutPtr s = .ok rc s') :
    let retLen := s.returnData.length
    let copyLen := min len.toNat retLen
    rc = UInt64.ofNat retLen ∧
    ((copyLen = 0 ∧ s' = s) ∨
     (0 < copyLen ∧ dataOutPtr ≠ 0 ∧ programIdOutPtr ≠ 0 ∧
      (dataOutPtr.toNat + copyLen ≤ programIdOutPtr.toNat ∨
       programIdOutPtr.toNat + 32 ≤ dataOutPtr.toNat) ∧
      s' = (s.writeBytes dataOutPtr (s.returnData.take copyLen)).writeBytes
             programIdOutPtr (pad32 s.returnDataProgramId))) :=
  (getReturnData_ok_iff dataOutPtr len programIdOutPtr rc s s').mp h

theorem do_sysInvokeSignedC_returnData_ok
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState}
    (hPol : CpiReturnDataFromCallee s.cpiReturnDataHandler)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 s') :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated
    s'.returnData = [] ∨
      (s'.returnDataProgramId = pubkeyToBytes (readPubkey s inv.progKeyPtr) ∧
       pad32 s'.returnDataProgramId = pubkeyToBytes (readPubkey s inv.progKeyPtr)) := by
  rcases sysInvokeSignedC_returnData_from_callee ixPtr infosPtr infosLen seedsPtr seedsLen s s' hPol h with
    hEmpty | hPid
  · exact Or.inl hEmpty
  · right
    have hBytes : s'.returnDataProgramId =
        pubkeyToBytes (readPubkey s
          (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
            s.callerProgramId s.txDataAllocated).progKeyPtr) := by
      simpa [memReadBytes_32_eq_pubkeyToBytes] using hPid
    exact ⟨hBytes, by rw [hBytes]; exact pad32_eq_self rfl⟩

/-- Peel `getClockSlot` with exact slot value, preserved `s'.slot = s.slot`, stack pointer
    update, and exact 40-byte stack scratch frame `memEqOutside s'.mem s.mem (inSpan (s.stackSp - 40) 40)`. -/
theorem do_getClockSlot_ok {slotOut : UInt64} {s s' : SvmState}
    (hSp : 40 ≤ s.stackSp.toNat) (hSpNe : s.stackSp - 40 ≠ 0)
    (h : getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧ s'.slot = s.slot ∧ s'.stackSp = s.stackSp - 40 ∧
    memEqOutside s'.mem s.mem (inSpan (s.stackSp - 40) 40) := by
  have ⟨hSlot, hSp', hFrame⟩ := getClockSlot_ok_spec slotOut s s' hSp hSpNe h
  have hSlotPres : s'.slot = s.slot := by
    unfold getClockSlot at h
    simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff] at h
    rcases h with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨_, rfl⟩, _, rfl⟩
    have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
    rw [hAlign] at hbuf; subst hbuf
    unfold getClock sysGetClock at hclk
    have hne : (s.stackSp - 40 == 0) = false := beq_false_of_ne hSpNe
    rw [hne] at hclk; simp only [Bool.false_eq_true, ↓reduceIte] at hclk
    split at hclk
    · cases hclk
    · cases hclk; rfl
  exact ⟨hSlot, hSlotPres, hSp', hFrame⟩

/-- High-level `getClockSlot` peel under standard sBPF stack bounds (`40 < stackSp ≤ STACK_MEM_HI`):
    proves `slotOut = s.slot`, stack-confined write footprint `[0, STACK_MEM_HI)`, and verbatim
    preservation of all account memory (`x ≥ ACC_MEM_LO`). -/
theorem do_getSlot_ok {slotOut : UInt64} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : getClockSlot s = .ok slotOut s') :
    slotOut = s.slot ∧ s'.slot = s.slot ∧ s'.stackSp = s.stackSp - 40 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubNat : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by rw [h40]; omega), h40]
  have hSpNe : s.stackSp - 40 ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat h0; rw [hSubNat] at this; change s.stackSp.toNat - 40 = 0 at this; omega
  have ⟨hSlot, hSlotPres, hSp', hFrame⟩ := do_getClockSlot_ok (by omega) hSpNe h
  have hStackOut : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := fun x hx =>
    hFrame x (fun hin => by unfold inSpan at hin; rw [hSubNat, h40] at hin; omega)
  have hAccPres : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := fun x hx =>
    hStackOut x (by
      have hHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
      have hLo : ACC_MEM_LO.toNat = 0x400000000 := by decide
      omega)
  exact ⟨hSlot, hSlotPres, hSp', hStackOut, hAccPres⟩

/-! ### 2. Checked In-Memory Arithmetic & Field Update Helpers -/

/-- Full checked in-memory addition spec for `addU64At base off delta`:
    overflow guard, exact post-value (`UInt64` & `Nat`), exact post-state,
    readback at `base + off`, and preservation outside `[base + off, base + off + 8)`. -/
theorem memAddU64_ok {base off delta r : UInt64} {s s' : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64) (h : addU64At base off delta s = .ok r s') :
    (s.readU64 (base + off)).toNat + delta.toNat < 2 ^ 64 ∧
    r = s.readU64 (base + off) + delta ∧
    r.toNat = (s.readU64 (base + off)).toNat + delta.toNat ∧
    s' = s.writeU64 (base + off) r ∧
    s'.readU64 (base + off) = r ∧
    memEqOutside s'.mem s.mem (inSpan (base + off) 8) := by
  rcases (addU64At_ok_iff base off delta r s s').mp h with ⟨hNoOv, hr, hrNat, hs'⟩
  exact ⟨hNoOv, hr, hrNat, hs', by rw [hs', SvmState.readU64_writeU64_same],
    by rw [hs']; exact fun x hx => mem_writeU64_outside_span s (base + off) x r hNW hx⟩

/-- Full checked in-memory subtraction spec for `subU64At base off delta err`:
    underflow guard, exact post-value (`UInt64` & `Nat`), exact post-state,
    readback at `base + off`, and preservation outside `[base + off, base + off + 8)`. -/
theorem memSubU64_ok {base off delta err r : UInt64} {s s' : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64) (h : subU64At base off delta err s = .ok r s') :
    delta.toNat ≤ (s.readU64 (base + off)).toNat ∧
    r = s.readU64 (base + off) - delta ∧
    r.toNat = (s.readU64 (base + off)).toNat - delta.toNat ∧
    s' = s.writeU64 (base + off) r ∧
    s'.readU64 (base + off) = r ∧
    memEqOutside s'.mem s.mem (inSpan (base + off) 8) := by
  rcases (subU64At_ok_iff base off delta err r s s').mp h with ⟨hGe, hr, hrNat, hs'⟩
  exact ⟨hGe, hr, hrNat, hs', by rw [hs', SvmState.readU64_writeU64_same],
    by rw [hs']; exact fun x hx => mem_writeU64_outside_span s (base + off) x r hNW hx⟩

theorem memAddU64_writesWithin (base off delta : UInt64) (hNW : (base + off).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (base + off) 8) (addU64At base off delta) :=
  WritesWithin.addU64At base off delta hNW

theorem memSubU64_writesWithin (base off delta err : UInt64) (hNW : (base + off).toNat + 8 ≤ 2 ^ 64) :
    WritesWithin (inSpan (base + off) 8) (subU64At base off delta err) :=
  WritesWithin.subU64At base off delta err hNW

/-- Generic inline `loadU64 → checkedAdd64 → storeU64` helper (for handlers not calling `addU64At`). -/
theorem memLoadAddStoreU64_ok {base off delta : UInt64} {u : Unit} {s s' : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (h : (do let cur ← loadU64 base off; let nxt ← checkedAdd64 cur delta; storeU64 base off nxt) s = .ok u s') :
    (s.readU64 (base + off)).toNat + delta.toNat < 2 ^ 64 ∧
    s' = s.writeU64 (base + off) (s.readU64 (base + off) + delta) ∧
    s'.readU64 (base + off) = s.readU64 (base + off) + delta ∧
    (s'.readU64 (base + off)).toNat = (s.readU64 (base + off)).toNat + delta.toNat ∧
    memEqOutside s'.mem s.mem (inSpan (base + off) 8) := by
  rcases (bind_ok_iff ..).mp h with ⟨cur, s1, h1, h2⟩
  rcases (loadU64_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp h2 with ⟨nxt, s2, h3, h4⟩
  rcases (checkedAdd64_ok_iff ..).mp h3 with ⟨hNoOv, rfl, hNat, rfl⟩
  have hs' := (storeU64_ok_iff ..).mp h4
  exact ⟨hNoOv, hs', by rw [hs', SvmState.readU64_writeU64_same],
    by rw [hs', SvmState.readU64_writeU64_same]; exact hNat,
    by rw [hs']; exact fun x hx => mem_writeU64_outside_span _ (base + off) x _ hNW hx⟩

/-- Generic inline `loadU64 → checkedSub64 → storeU64` helper (for handlers not calling `subU64At`). -/
theorem memLoadSubStoreU64_ok {base off delta err : UInt64} {u : Unit} {s s' : SvmState}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (h : (do let cur ← loadU64 base off; let nxt ← checkedSub64 cur delta err; storeU64 base off nxt) s = .ok u s') :
    delta.toNat ≤ (s.readU64 (base + off)).toNat ∧
    s' = s.writeU64 (base + off) (s.readU64 (base + off) - delta) ∧
    s'.readU64 (base + off) = s.readU64 (base + off) - delta ∧
    (s'.readU64 (base + off)).toNat = (s.readU64 (base + off)).toNat - delta.toNat ∧
    memEqOutside s'.mem s.mem (inSpan (base + off) 8) := by
  rcases (bind_ok_iff ..).mp h with ⟨cur, s1, h1, h2⟩
  rcases (loadU64_ok_iff ..).mp h1 with ⟨rfl, rfl⟩
  rcases (bind_ok_iff ..).mp h2 with ⟨nxt, s2, h3, h4⟩
  rcases (checkedSub64_ok_iff ..).mp h3 with ⟨hGe, rfl, hNat, rfl⟩
  have hs' := (storeU64_ok_iff ..).mp h4
  exact ⟨hGe, hs', by rw [hs', SvmState.readU64_writeU64_same],
    by rw [hs', SvmState.readU64_writeU64_same]; exact hNat,
    by rw [hs']; exact fun x hx => mem_writeU64_outside_span _ (base + off) x _ hNW hx⟩

/-! ### 3. `inSpan` / `inSpanNat` Disjointness, Frame Chaining, & Readback Preservation -/

theorem inSpan_iff_inSpanNat (base len x : UInt64) : inSpan base len x ↔ inSpanNat base len.toNat x := Iff.rfl

theorem inSpan_disjoint_left {p1 w1 p2 w2 x : UInt64}
    (h : p1.toNat + w1.toNat ≤ p2.toNat) (hx : inSpan p2 w2 x) : ¬ inSpan p1 w1 x := by
  intro hx1; unfold inSpan at hx hx1; omega

theorem inSpan_disjoint_right {p1 w1 p2 w2 x : UInt64}
    (h : p2.toNat + w2.toNat ≤ p1.toNat) (hx : inSpan p2 w2 x) : ¬ inSpan p1 w1 x := by
  intro hx1; unfold inSpan at hx hx1; omega

theorem inSpanNat_disjoint_left {p1 p2 x : UInt64} {w1 w2 : Nat}
    (h : p1.toNat + w1 ≤ p2.toNat) (hx : inSpanNat p2 w2 x) : ¬ inSpanNat p1 w1 x := by
  intro hx1; unfold inSpanNat at hx hx1; omega

theorem inSpanNat_disjoint_right {p1 p2 x : UInt64} {w1 w2 : Nat}
    (h : p2.toNat + w2 ≤ p1.toNat) (hx : inSpanNat p2 w2 x) : ¬ inSpanNat p1 w1 x := by
  intro hx1; unfold inSpanNat at hx hx1; omega

theorem inSpan_sub_of_le {base1 w1 base2 w2 x : UInt64}
    (hLo : base1.toNat ≤ base2.toNat) (hHi : base2.toNat + w2.toNat ≤ base1.toNat + w1.toNat)
    (hx : inSpan base2 w2 x) : inSpan base1 w1 x := inSpan_mono hLo hHi hx

theorem inSpanNat_sub_of_le {base1 base2 x : UInt64} {w1 w2 : Nat}
    (hLo : base1.toNat ≤ base2.toNat) (hHi : base2.toNat + w2 ≤ base1.toNat + w1)
    (hx : inSpanNat base2 w2 x) : inSpanNat base1 w1 x := by unfold inSpanNat at hx ⊢; omega

theorem inSpan_offset_sub_nat {base off w x : UInt64} {totalLen : Nat}
    (hNW : base.toNat + off.toNat < 2 ^ 64) (hSub : off.toNat + w.toNat ≤ totalLen)
    (hx : inSpan (base + off) w x) : inSpanNat base totalLen x := by
  unfold inSpan at hx; unfold inSpanNat; rw [u64_add_toNat_noWrap hNW] at hx; omega

theorem readU8_eq_of_mem_eq_outside {s1 s2 : SvmState} {W : UInt64 → Prop} {p : UInt64}
    (hOut : memEqOutside s2.mem s1.mem W) (hDisj : ¬ W p) : s2.readU8 p = s1.readU8 p := hOut p hDisj

theorem readU16_eq_of_mem_eq_outside {s1 s2 : SvmState} {W : UInt64 → Prop} {p : UInt64}
    (hNW : p.toNat + 2 ≤ 2 ^ 64) (hOut : memEqOutside s2.mem s1.mem W)
    (hDisj : ∀ x, inSpan p 2 x → ¬ W x) : s2.readU16 p = s1.readU16 p :=
  readU16_eq_of_memEqRange hNW (memEqRange_of_memEqOutside hOut hDisj)

theorem readU32_eq_of_mem_eq_outside {s1 s2 : SvmState} {W : UInt64 → Prop} {p : UInt64}
    (hNW : p.toNat + 4 ≤ 2 ^ 64) (hOut : memEqOutside s2.mem s1.mem W)
    (hDisj : ∀ x, inSpan p 4 x → ¬ W x) : s2.readU32 p = s1.readU32 p :=
  readU32_eq_of_memEqRange hNW (memEqRange_of_memEqOutside hOut hDisj)

theorem readU64_eq_of_mem_eq_outside {s1 s2 : SvmState} {W : UInt64 → Prop} {p : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : memEqOutside s2.mem s1.mem W)
    (hDisj : ∀ x, inSpan p 8 x → ¬ W x) : s2.readU64 p = s1.readU64 p :=
  readU64_eq_of_memEqRange hNW (memEqRange_of_memEqOutside hOut hDisj)

theorem readPubkey_eq_of_mem_eq_outside {s1 s2 : SvmState} {W : UInt64 → Prop} {p : UInt64}
    (hNW : p.toNat + 32 ≤ 2 ^ 64) (hOut : memEqOutside s2.mem s1.mem W)
    (hDisj : ∀ x, inSpan p 32 x → ¬ W x) : readPubkey s2 p = readPubkey s1 p :=
  readPubkey_eq_of_memEqRange hNW (memEqRange_of_memEqOutside hOut hDisj)

theorem writesWithin_mono {α : Type} {W1 W2 : UInt64 → Prop} {m : SolanaM α}
    (hSub : ∀ x, W1 x → W2 x) (hw : WritesWithin W1 m) : WritesWithin W2 m :=
  WritesWithin.weaken hSub hw

theorem writesWithin_compose_union {α β : Type} {W1 W2 : UInt64 → Prop}
    {m : SolanaM α} {f : α → SolanaM β}
    (hm : WritesWithin W1 m) (hf : ∀ a, WritesWithin W2 (f a)) :
    WritesWithin (fun x => W1 x ∨ W2 x) (m >>= f) :=
  WritesWithin.bind_union hm hf

/-- Transitive frame chaining across two steps with write sets `W1`, `W2`. -/
theorem memEqOutside_trans_union {m1 m2 m3 : UInt64 → UInt8} {W1 W2 : UInt64 → Prop}
    (h12 : memEqOutside m2 m1 W1) (h23 : memEqOutside m3 m2 W2) :
    memEqOutside m3 m1 (fun x => W1 x ∨ W2 x) :=
  fun x hx => (h23 x (fun h2 => hx (Or.inr h2))).trans (h12 x (fun h1 => hx (Or.inl h1)))

theorem memEqOutside_of_eq {m1 m2 : UInt64 → UInt8} {W : UInt64 → Prop} (h : m2 = m1) :
    memEqOutside m2 m1 W := by subst h; exact memEqOutside_refl m2 W

theorem memEqOutside_union_left {m1 m2 : UInt64 → UInt8} {W1 W2 : UInt64 → Prop}
    (h : memEqOutside m2 m1 W1) : memEqOutside m2 m1 (fun x => W1 x ∨ W2 x) :=
  memEqOutside_weaken h (fun _ hx => Or.inl hx)

theorem memEqOutside_union_right {m1 m2 : UInt64 → UInt8} {W1 W2 : UInt64 → Prop}
    (h : memEqOutside m2 m1 W2) : memEqOutside m2 m1 (fun x => W1 x ∨ W2 x) :=
  memEqOutside_weaken h (fun _ hx => Or.inr hx)

/-! ### 4. Account-Slot & `commitTx` Readback Helpers -/

section CommitTxReadback

variable (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
  (sPost : SvmState)

/-- Any existing account `c.accts k = some a` remains `some _` after `commitTx`. -/
theorem commitTx_some_of_some {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨_, _, _, _, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt; exact ⟨_, hCommit⟩
  · exact ⟨a, by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld]⟩

private theorem commitTx_writable_slot_geom {k : Pubkey} {a a' : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a') (hWrt : metaIsWritable metas k = true) :
    ∃ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k ∧
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false ∧
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      a' = readChainAcctFromSlot sPost k p a.executable ∧
      p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
      c.acctOrEmpty k = a := by
  obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
  have hOr : c.acctOrEmpty k = a := by unfold Chain.acctOrEmpty; rw [hOld]
  rw [hOr] at hCommit; rw [hCommit] at hPost; cases hPost
  have hI := serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hnd
  exact ⟨j, hj, hkj, hnd, rfl, by rw [← hOr, ← hkj]; exact hI.2.1, hOr⟩

/-- **Uninitialized Account Zero-Length Lemma (`commitTx_none_implies_dataLen_zero_of_header_preserved`)**:
    If `c.accts k = none` and `[p + ABI.accDataLenOffset, +8)` is preserved at any non-duplicate
    slot matching `k`, then ANY account `a2` committed at `k` has `a2.data.size = 0`. -/
theorem commitTx_none_implies_dataLen_zero_of_header_preserved {k : Pubkey} {a2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hNone : c.accts k = none)
    (hPost : (commitTx c metas signers sPost).accts k = some a2)
    (hLenPres : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    a2.data.size = 0 := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
    rw [hCommit] at hPost; cases hPost
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr0 : (c.acctOrEmpty k).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hNone]; rfl
    have hPHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 0 +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr0, ← hkj]; exact hI.2.1
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
        (serializeTx c metas signers ix progId).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by rw [hP80]; omega) (hLenPres j hj hkj hnd)
    have hPre := hI.2.2.2.2.2.2.1; rw [hkj, hOr0] at hPre
    rw [readChainAcctFromSlot_size, hLenEq, hPre]; rfl
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hNone] at hPost; cases hPost

/-- `memEqOutside` corollary of `commitTx_none_implies_dataLen_zero_of_header_preserved`. -/
theorem commitTx_none_implies_dataLen_zero_of_mem_eq_outside (W : UInt64 → Prop) {k : Pubkey} {a2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hNone : c.accts k = none)
    (hPost : (commitTx c metas signers sPost).accts k = some a2)
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x) :
    a2.data.size = 0 :=
  commitTx_none_implies_dataLen_zero_of_header_preserved c metas signers ix progId sPost hB hNone hPost
    (fun j hj hkj hnd x hx => hOut x (hDisj j hj hkj hnd x hx))

/-- Direct `memEqOutside` → `commitTx` `owner` preservation. -/
theorem commitTx_owner_eq_of_mem_eq_outside (W : UInt64 → Prop) {k : Pubkey} {a a' : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 32 x → ¬ W x) :
    a'.owner = a.owner := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, rfl, hPHi, hOr⟩ := commitTx_writable_slot_geom c metas signers ix sPost hB hOld hPost hWrt
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOwNat := ownerPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    rw [readChainAcctFromSlot_owner,
        readPubkey_eq_of_mem_eq_outside (by rw [hOwNat]; omega) hOut (hDisj j hj hkj hnd),
        hI.2.2.2.2.1, hkj, hOr]
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld] at hPost; cases hPost; rfl

/-- Direct `memEqOutside` → `commitTx` `lamports` preservation. -/
theorem commitTx_lamports_eq_of_mem_eq_outside (W : UInt64 → Prop) {k : Pubkey} {a a' : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x → ¬ W x) :
    a'.lamports = a.lamports := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, rfl, hPHi, hOr⟩ := commitTx_writable_slot_geom c metas signers ix sPost hB hOld hPost hWrt
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hP72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    rw [readChainAcctFromSlot_lamports,
        readU64_eq_of_mem_eq_outside (by rw [hP72]; omega) hOut (hDisj j hj hkj hnd),
        hI.2.2.2.2.2.1, hkj, hOr]
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld] at hPost; cases hPost; rfl

/-- Direct `memEqOutside` → `commitTx` `data.size` preservation. -/
theorem commitTx_dataLen_eq_of_mem_eq_outside (W : UInt64 → Prop) {k : Pubkey} {a a' : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x) :
    a'.data.size = a.data.size := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, rfl, hPHi, hOr⟩ := commitTx_writable_slot_geom c metas signers ix sPost hB hOld hPost hWrt
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    have hSizeLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj); rw [hkj, hOr] at hSizeLt
    rw [readChainAcctFromSlot_size,
        readU64_eq_of_mem_eq_outside (by rw [hP80]; omega) hOut (hDisj j hj hkj hnd),
        hI.2.2.2.2.2.2.1, hkj, hOr, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld] at hPost; cases hPost; rfl

private theorem commitTx_writable_data_bounds (W : UInt64 → Prop) {k : Pubkey} {a a' : ChainAcct}
    (off width : Nat) (hfit : off + width ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a') (hWrt : metaIsWritable metas k = true)
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x) :
    ∃ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k ∧
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false ∧
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      a' = readChainAcctFromSlot sPost k p a.executable ∧
      (sPost.readU64 (p + ABI.accDataLenOffset)).toNat = a.data.size ∧
      (AccountView.dataPtr p).toNat + a.data.size < 2 ^ 64 ∧
      (AccountView.dataPtr p + UInt64.ofNat off).toNat + width ≤ 2 ^ 64 ∧
      c.acctOrEmpty k = a := by
  have hSz := commitTx_dataLen_eq_of_mem_eq_outside c metas signers ix progId sPost W hB hOld hPost hOut hLenDisj
  obtain ⟨j, hj, hkj, hnd, rfl, hPHi, hOr⟩ := commitTx_writable_slot_geom c metas signers ix sPost hB hOld hPost hWrt
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have hLen : (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset)).toNat = a.data.size := by
    simpa [readChainAcctFromSlot_size] using hSz
  have hOffNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [hPD]; omega), hPD]
  exact ⟨j, hj, hkj, hnd, rfl, hLen, by rw [hPD]; omega, by rw [hOffNW]; omega, hOr⟩

/-- Direct `memEqOutside` → `commitTx` `UInt8` data field preservation at offset `off`. -/
theorem commitTx_readU8_eq_of_mem_eq_outside (W : UInt64 → Prop) {k : Pubkey} {a a' : ChainAcct}
    (off : Nat) (hfit : off < a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ¬ W (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off)) :
    byteArrayRead a'.data off = byteArrayRead a.data off := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, rfl, hLen, _, _, hOr⟩ :=
      commitTx_writable_data_bounds c metas signers ix progId sPost W off 1 (by omega) hB hOld hPost hWrt hOut hLenDisj
    rw [readChainAcctFromSlot_byte sPost k _ _ off (by omega), hOut _ (hFieldDisj j hj hkj hnd)]
    have hPre := serializeTx_slot_readU8 c metas signers ix progId hB hj hnd off (by rw [hkj, hOr]; exact hfit)
    rw [hkj, hOr] at hPre; exact hPre
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld] at hPost; cases hPost; rfl

/-- Direct `memEqOutside` → `commitTx` `UInt32` data field preservation at offset `off`. -/
theorem commitTx_readU32_eq_of_mem_eq_outside (W : UInt64 → Prop) {k : Pubkey} {a a' : ChainAcct}
    (off : Nat) (hfit : off + 4 ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) 4 x → ¬ W x) :
    byteArrayReadU32 a'.data off = byteArrayReadU32 a.data off := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, rfl, hLen, hDNW, hOffNW, hOr⟩ :=
      commitTx_writable_data_bounds c metas signers ix progId sPost W off 4 hfit hB hOld hPost hWrt hOut hLenDisj
    rw [readChainAcctFromSlot_readU32 sPost k _ _ off (by omega) (by rw [hLen]; exact hDNW),
        readU32_eq_of_mem_eq_outside hOffNW hOut (hFieldDisj j hj hkj hnd)]
    have hPre := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd off (by rw [hkj, hOr]; exact hfit)
    rw [hkj, hOr] at hPre; exact hPre
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld] at hPost; cases hPost; rfl

/-- Direct `memEqOutside` → `commitTx` `UInt64` data field preservation at offset `off`. -/
theorem commitTx_readU64_eq_of_mem_eq_outside (W : UInt64 → Prop) {k : Pubkey} {a a' : ChainAcct}
    (off : Nat) (hfit : off + 8 ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) 8 x → ¬ W x) :
    byteArrayReadU64 a'.data off = byteArrayReadU64 a.data off := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, rfl, hLen, hDNW, hOffNW, hOr⟩ :=
      commitTx_writable_data_bounds c metas signers ix progId sPost W off 8 hfit hB hOld hPost hWrt hOut hLenDisj
    rw [readChainAcctFromSlot_readU64 sPost k _ _ off (by omega) (by omega),
        readU64_eq_of_mem_eq_outside hOffNW hOut (hFieldDisj j hj hkj hnd)]
    have hPre := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off (by rw [hkj, hOr]; exact hfit)
    rw [hkj, hOr] at hPre; exact hPre
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld] at hPost; cases hPost; rfl

/-- Direct `memEqOutside` → `commitTx` 32-byte `Pubkey` data field preservation at offset `off`. -/
theorem commitTx_readPubkey_eq_of_mem_eq_outside (W : UInt64 → Prop) {k : Pubkey} {a a' : ChainAcct}
    (off : Nat) (hfit : off + 32 ≤ a.data.size)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some a)
    (hPost : (commitTx c metas signers sPost).accts k = some a')
    (hOut : memEqOutside sPost.mem (serializeTx c metas signers ix progId).mem W)
    (hLenDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) 8 x → ¬ W x)
    (hFieldDisj : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ x : UInt64, inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat off) 32 x → ¬ W x) :
    byteArrayReadPubkey a'.data off = byteArrayReadPubkey a.data off := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, rfl, hLen, hDNW, hOffNW, hOr⟩ :=
      commitTx_writable_data_bounds c metas signers ix progId sPost W off 32 hfit hB hOld hPost hWrt hOut hLenDisj
    rw [readChainAcctFromSlot_readPubkey sPost k _ _ off (by omega) (by rw [hLen]; exact hDNW),
        readPubkey_eq_of_mem_eq_outside hOffNW hOut (hFieldDisj j hj hkj hnd)]
    have hPre := serializeTx_slot_readPubkey c metas signers ix progId hB hj hnd off (by rw [hkj, hOr]; exact hfit)
    rw [hkj, hOr] at hPre; exact hPre
  · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt), hOld] at hPost; cases hPost; rfl

end CommitTxReadback

end LeanSVM.Verify.DoStep

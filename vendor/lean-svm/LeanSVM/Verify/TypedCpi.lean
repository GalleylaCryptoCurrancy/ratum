/-
  LeanSVM.Verify.TypedCpi
  Typed SPL Token & System Program CPI Framing Combinators:
    1. `TxSlotBundle` generic CPI isolation (`cpi_preserves_other_slots`,
       `TxSlotBundle.hdr_unchanged_of_inDirtyDataSlots`,
       `TxSlotBundle.slot_unchanged_of_memStackOr`, `TxSlotBundle.arraySnapshot_of_unchanged`).
    2. Typed SPL Token `TransferChecked` & `TransferCheckedSigned` framing combinators
       (`splTransferCheckedSigned_preserves_struct`, `splTransferCheckedSigned_preserves_array`,
       `splTransferCheckedSigned_bundle_frame`, `splTransferCheckedSigned_bundle_preserves_struct`,
       `splTransfer_preserves_struct`, `splTransfer_preserves_array`, `splTransfer_bundle_preserves_struct`)
       lifting `tokenTransferCheckedSigned_general_frame` and `tokenTransferChecked_ok`
       across disjoint `StructMemWrites`, `ArraySlotFrame`, and `TxSlotBundle` accounts.
    3. `CPI.systemTransfer` state-level spec & framing combinators (`systemTransfer_ok`,
       `systemTransfer_preserves_struct`, `systemTransfer_preserves_array`,
       `systemTransfer_bundle_preserves_struct`).
    4. Self-contained smoke test (`smoke_typed_cpi_preserves_struct`) demonstrating
       zero-boilerplate state-struct update + PDA-signed SPL transfer preservation.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.StructFrame
import LeanSVM.Verify.TxUnpack
import LeanSVM.Verify.MonadPres
import LeanSVM.Verify.TypedArray

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. `TxSlotBundle` Account-Level CPI Framing (`cpi_preserves_other_slots`) -/

namespace TxSlotBundle

section Helpers

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

/-- Any `MemStackOr b.sPre s (b.inDirtyDataSlots dirty)` preserves the 88-byte header
    of EVERY non-duplicate slot `i : Fin k` (even when `i.val ∈ dirty`). -/
theorem hdr_unchanged_of_inDirtyDataSlots {s : SvmState} {dirty : List Nat}
    (hMem : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    {i : Fin k} (hnd : b.nonDup i = true) :
    AccMemUnchanged b.sPre s (b.slotPtr i.val) 88 := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSv : SpanValid (b.slotPtr i.val) 88 := ⟨by omega, by omega⟩
  apply hMem.accMemUnchanged hSv
  rintro x hx ⟨j, _, hjNd, hjIn⟩
  have hJ := b.slot_info hjNd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  unfold inSpan at hx; unfold dataPtr inSpanNat at hjIn; rw [hPD] at hjIn
  by_cases hEq : j = i
  · subst hEq; omega
  · have hd := (b.disj_hdr (fun h => hEq h.symm) hnd hjNd).2
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold spansDisjoint dataPtr at hd; rw [hPD] at hd
    have hNoWJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
        (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
      have hSz := b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
      have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    rw [hNoWJ] at hd
    rcases hd with h1 | h2 <;> omega

/-- Any `MemStackOr s1 s2 (b.inDirtySlots dirty)` leaves every slot `i ∉ dirty` byte-for-byte
    identical across both its 88-byte header and its data buffer. -/
theorem slot_unchanged_of_memStackOr {s1 s2 : SvmState} {dirty : List Nat}
    (hMem : MemStackOr s1 s2 (b.inDirtySlots dirty))
    {i : Fin k} (hnd : b.nonDup i = true) (hClean : i.val ∉ dirty) :
    AccMemUnchanged s1 s2 (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) ∧
    AccMemUnchanged s1 s2 (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) := by
  have hI := b.slot_info hnd
  have hSv := b.slot_spanValid hnd
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hS88 : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSData : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hDisj : ∀ x, inSpan (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) x →
      ¬ b.inDirtySlots dirty x := by
    rintro x hx ⟨j, hjMem, hjNd, hjIn⟩
    have hne : i ≠ j := fun h => hClean (h ▸ hjMem)
    have hd := serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
      (fun h => hne (Fin.ext h)) (b.hNonDup i hnd) (b.hNonDup j hjNd)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    unfold TxSlotBundle.slotPtr TxSlotBundle.specs at hx hjIn
    unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta at hx hS88 hjIn
    unfold inSpan at hx; unfold inSlotFull inSpanNat at hjIn; rw [hS88] at hx
    rcases hd with h1 | h2 <;> omega
  have hSlotUnch := hMem.accMemUnchanged hSv.2 hDisj
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hDataUnch : AccMemUnchanged s1 s2 (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) := by
    change AccMemUnchanged s1 s2 (b.slotPtr i.val + 88) (UInt64.ofNat (b.acct i).data.size)
    exact hSlotUnch.subspan hSv.2 (by rw [h88, hSData, hS88]; omega)
  exact ⟨hSlotUnch, hDataUnch⟩

theorem slot_hdr_info_of_unchanged {s : SvmState} {i : Fin k} (hnd : b.nonDup i = true)
    (hHdr : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88) :
    accKey s (b.slotPtr i.val) = b.key i ∧
    accOwner s (b.slotPtr i.val) = (b.acct i).owner ∧
    s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size ∧
    ACC_MEM_LO.toNat ≤ (b.slotPtr i.val).toNat ∧
    (b.slotPtr i.val).toNat + 88 + (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSv : SpanValid (b.slotPtr i.val) 88 := ⟨by omega, by omega⟩
  have hKey : accKey s (b.slotPtr i.val) = b.key i := by
    unfold accKey
    rw [show AccountView.keyPtr (b.slotPtr i.val) = b.slotPtr i.val + ABI.accKeyOffset from rfl]
    rw [← hHdr.readPubkey hSv (by decide)]
    exact hI.2.2.2.1
  have hOwn : accOwner s (b.slotPtr i.val) = (b.acct i).owner := by
    unfold accOwner
    rw [show AccountView.ownerPtr (b.slotPtr i.val) = b.slotPtr i.val + ABI.accOwnerOffset from rfl]
    rw [← hHdr.readPubkey hSv (by decide)]
    exact hI.2.2.2.2.1
  have hLen : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := by
    rw [← hHdr.readU64 hSv (by decide)]
    exact hI.2.2.2.2.2.2.1
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hLenN : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
    rw [hLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨hKey, hOwn, hLen, hI.1, by rw [hLenN]; omega⟩

/-- Preserve a typed `arraySnapshot` stored inside a clean `TxSlotBundle` account. -/
theorem arraySnapshot_of_unchanged {α : Type} {s1 s2 : SvmState} {i : Fin k}
    (hnd : b.nonDup i = true)
    (hUnch : AccMemUnchanged s1 s2 (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size))
    {hdrSz stride count : UInt64} (hf : ArraySlotFrame (b.dataPtr i.val) hdrSz stride count)
    (hFit : hdrSz.toNat + count.toNat * stride.toNat ≤ (b.acct i).data.size)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p) :
    arraySnapshot s1 (b.dataPtr i.val + hdrSz) count.toNat stride decodeElem =
      arraySnapshot s2 (b.dataPtr i.val + hdrSz) count.toNat stride decodeElem := by
  have hfTail := hf.tailFrame
  have hSv := (b.slot_spanValid hnd).1
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSData : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hTot : (count * stride).toNat = count.toNat * stride.toNat := hfTail.totalBytes_toNat
  have hSub := hUnch.subspan hSv (off := hdrSz) (subSz := count * stride) (by rw [hTot, hSData]; exact hFit)
  exact arraySnapshot_eq_of_memEqRange hfTail hLocal hSub

end Helpers

end TxSlotBundle

/-- **Generic `TxSlotBundle` CPI Isolation (`cpi_preserves_other_slots`)**:
    Given ANY `sysInvokeSignedC` transition (over ANY `s.cpiHandler`, including untrusted callees!)
    whose callee-writable accounts are confined to indices `dirty : List Nat` in `TxSlotBundle b`,
    every non-duplicate slot `i ∉ dirty` is automatically preserved byte-for-byte (both header and data),
    along with caller metadata and `MemStackOr s s' (b.inDirtySlots dirty)`. -/
theorem cpi_preserves_other_slots
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState} {rc : UInt64}
    (dirty : List Nat)
    (hSys : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hWrtConfined :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated
      ∀ info ∈ inv.infos, cpiMetaAllowsWrite s.mem inv info = true →
        ∃ j : Fin k, j.val ∈ dirty ∧ b.nonDup j = true ∧
          (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat ∧
          info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) ∧
          info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset ∧
          info.dataPtr = b.dataPtr j.val ∧
          info.dataLen = UInt64.ofNat (b.acct j).data.size) :
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    MemStackOr s s' (b.inDirtySlots dirty) ∧
    (∀ i : Fin k, b.nonDup i = true → i.val ∉ dirty →
      AccMemUnchanged s s' (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) ∧
      AccMemUnchanged s s' (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) := by
  have hMeta := sysInvokeSignedC_preserves_caller_meta ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hSys
  have hMem : MemStackOr s s' (b.inDirtySlots dirty) := by
    intro x hx
    apply sysInvokeSignedC_preserves_foreign_account_data ixPtr infosPtr infosLen seedsPtr seedsLen s s' rc hSys x
    dsimp only; intro info hInInv hWrt
    rcases hWrtConfined info hInInv hWrt with ⟨j, hjMem, hjNd, hInfo16, hOwn, hLam, hData, hDlen⟩
    have hJ := b.slot_info hjNd
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hNotSlot : ¬ inSlotFull (b.slotPtr j.val) (b.acct j).data.size x :=
      fun h => hx (Or.inr ⟨j, hjMem, hjNd, h⟩)
    have hSzJ : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hDlenN : info.dataLen.toNat = (b.acct j).data.size := by
      rw [hDlen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hMaxEq : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hDlenNoW : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
      rw [hDlenN, hMaxEq]; omega
    have hSubOut : ∀ p w : UInt64,
        (x.toNat < STACK_MEM_HI.toNat → False) →
        (p.toNat + w.toNat ≤ 2 ^ 64) →
        (inSpanNat p w.toNat x → False) → ¬ (x - p < w) := by
      intro p w hpSt hNW hpOut hlt
      have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      by_cases hle : p.toNat ≤ x.toNat
      · rw [u64_sub_toNat_noWrap hle] at hltN; exact hpOut ⟨hle, by omega⟩
      · have hxlt := x.toNat_lt; have hplt := p.toNat_lt
        have hsub : (x - p).toNat = 2 ^ 64 + x.toNat - p.toNat := by
          rw [UInt64.toNat_sub]
          have : (2 ^ 64 - p.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - p.toNat + x.toNat :=
            Nat.mod_eq_of_lt (by omega)
          rw [this]; omega
        omega
    have hDP : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have hSubOutData : ¬ (x - info.dataPtr < info.dataLen + MAX_PERMITTED_DATA_INCREASE) := by
      apply hSubOut info.dataPtr (info.dataLen + MAX_PERMITTED_DATA_INCREASE) hNotSt
      · rw [hData, hDP, u64_add_toNat_noWrap hDlenNoW, hDlenN, hMaxEq]; omega
      · intro hin; apply hNotSlot
        unfold inSpanNat at hin; rw [hData, hDP, u64_add_toNat_noWrap hDlenNoW, hDlenN, hMaxEq] at hin
        unfold inSlotFull inSpanNat; omega
    refine ⟨?_, Or.inr ⟨?_, ?_, ?_, ?_, hSubOutData⟩⟩
    · apply hSubOut info.lamportsPtr 8 hNotSt
      · have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [hLam, u64_add_toNat_noWrap (by omega)]; omega
      · intro hin; apply hNotSlot
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        unfold inSpanNat at hin; rw [hLam, u64_add_toNat_noWrap (by omega)] at hin
        unfold inSlotFull inSpanNat; omega
    · exact UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hDlenNoW]; omega)
    · apply hSubOut info.ownerPtr 32 hNotSt
      · have h32 : (32 : UInt64).toNat = 32 := rfl
        rw [hOwn, ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)]; omega
      · intro hin; apply hNotSlot
        have h32 : (32 : UInt64).toNat = 32 := rfl
        unfold inSpanNat at hin; rw [hOwn, ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)] at hin
        unfold inSlotFull inSpanNat; omega
    · apply hSubOut (info.infoPtr + 16) 8 hNotSt
      · have : (8 : UInt64).toNat = 8 := rfl; omega
      · intro hin; apply hNotSt; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega
    · apply hSubOut (info.lamportsPtr + 8) 8 hNotSt
      · rw [hLam, u64_add_assoc]; have h80 : (ABI.accLamportsOffset + 8).toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega
      · intro hin; apply hNotSlot
        unfold inSpanNat at hin; rw [hLam, u64_add_assoc] at hin; have h80 : (ABI.accLamportsOffset + 8).toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl
        unfold inSlotFull inSpanNat; omega
  exact ⟨hMeta.1, hMeta.2.1, hMeta.2.2.2.2.2.2.2.2, hMeta.2.2.2.2.2.2.2.1, hMem,
    fun i hnd hClean => b.slot_unchanged_of_memStackOr hMem hnd hClean⟩

/-- Field & `arraySnapshot` preservation corollary of `cpi_preserves_other_slots` for any clean
    slot `i ∉ dirty` in `TxSlotBundle`. -/
theorem cpi_preserves_other_slot_fields
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s s' : SvmState} {rc : UInt64}
    (dirty : List Nat)
    (hSys : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc s')
    (hWrtConfined :
      let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
        s.callerProgramId s.txDataAllocated
      ∀ info ∈ inv.infos, cpiMetaAllowsWrite s.mem inv info = true →
        ∃ j : Fin k, j.val ∈ dirty ∧ b.nonDup j = true ∧
          (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat ∧
          info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) ∧
          info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset ∧
          info.dataPtr = b.dataPtr j.val ∧
          info.dataLen = UInt64.ofNat (b.acct j).data.size)
    {i : Fin k} (hnd : b.nonDup i = true) (hClean : i.val ∉ dirty) :
    (∀ off : UInt64, off.toNat + 8 ≤ (b.acct i).data.size →
      s'.readU64 (b.dataPtr i.val + off) = s.readU64 (b.dataPtr i.val + off)) ∧
    (∀ off : UInt64, off.toNat + 32 ≤ (b.acct i).data.size →
      readPubkey s' (b.dataPtr i.val + off) = readPubkey s (b.dataPtr i.val + off)) ∧
    (∀ {α : Type} {hdrSz stride count : UInt64},
      ArraySlotFrame (b.dataPtr i.val) hdrSz stride count →
      hdrSz.toNat + count.toNat * stride.toNat ≤ (b.acct i).data.size →
      ∀ (decodeElem : SvmState → Ptr → α),
      (∀ {st1 st2 : SvmState} {p : Ptr},
        SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p) →
      arraySnapshot s' (b.dataPtr i.val + hdrSz) count.toNat stride decodeElem =
        arraySnapshot s (b.dataPtr i.val + hdrSz) count.toNat stride decodeElem) := by
  have hUnch := ((cpi_preserves_other_slots b dirty hSys hWrtConfined).2.2.2.2.2 i hnd hClean).2
  have hSv := (b.slot_spanValid hnd).1
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSData : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun off hfit => (hUnch.readU64 hSv (by rw [hSData]; exact hfit)).symm,
    fun off hfit => (hUnch.readPubkey hSv (by rw [hSData]; exact hfit)).symm,
    fun hf hFit decodeElem hLocal =>
      (b.arraySnapshot_of_unchanged hnd hUnch hf hFit decodeElem hLocal).symm⟩

/-! ### 2. Typed SPL Token Transfer Framing (`splTransfer*`) -/

/-- Exact 4-span account-memory footprint of `tokenTransferCheckedSigned_general_frame`. -/
def SplTransferSignedFootprint (src dst : AccountView) (x : UInt64) : Prop :=
  inSpan (AccountView.dataPtr src + 64) 65 x ∨ inSpan (AccountView.dataPtr dst + 64) 8 x ∨
  inSpan (src + ABI.accLamportsOffset) 8 x ∨ inSpan (dst + ABI.accLamportsOffset) 8 x

private theorem splTransferSignedFootprint_sub_slots {src dst : AccountView}
    {s : SvmState} (hSrcLen : s.readU64 (src + ABI.accDataLenOffset) = 165)
    (hDstLen : s.readU64 (dst + ABI.accDataLenOffset) = 165)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    {x : UInt64} (hx : SplTransferSignedFootprint src dst x) :
    inSpan src 253 x ∨ inSpan dst 253 x := by
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hS := hSrcOk.2; rw [hSrcLen, h165] at hS
  have hD := hDstOk.2; rw [hDstLen, h165] at hD
  have hSD : (AccountView.dataPtr src).toNat = src.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hDD : (AccountView.dataPtr dst).toNat = dst.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hSD, h64]
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hDD, h64]
  have hSL : (src + ABI.accLamportsOffset).toNat = src.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  have hDL : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72]
  unfold SplTransferSignedFootprint inSpan at *
  rcases hx with h | h | h | h
  · left; rw [hS64] at h; have : (65 : UInt64).toNat = 65 := rfl; have : (253 : UInt64).toNat = 253 := rfl; omega
  · right; rw [hD64] at h; have : (8 : UInt64).toNat = 8 := rfl; have : (253 : UInt64).toNat = 253 := rfl; omega
  · left; rw [hSL] at h; have : (8 : UInt64).toNat = 8 := rfl; have : (253 : UInt64).toNat = 253 := rfl; omega
  · right; rw [hDL] at h; have : (8 : UInt64).toNat = 8 := rfl; have : (253 : UInt64).toNat = 253 := rfl; omega

/-- Lift `tokenTransferCheckedSigned_general_frame` directly into `MemStackOr`. -/
theorem tokenTransferCheckedSigned_memStackOr
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    MemStackOr s s' (fun x => inSpan src 253 x ∨ inSpan dst 253 x) := by
  rcases SplTokenSpecs.tokenTransferCheckedSigned_general_frame hPol hHand hSpLo hSpHi
      hTokLo hTokNW hTokId hSrcOk hDstOk hOk with
    ⟨hSp, hH, hC, hSl, hSO, hDO, hSL, hDL, hFr⟩
  refine ⟨hSp, hH, hC, hSl, hSO, hDO, hSL, hDL, fun x hx => ?_⟩
  have hNotSt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hlt => hx (Or.inl hlt)
  apply hFr x hNotSt
  · intro h; exact hx (Or.inr (splTransferSignedFootprint_sub_slots hSL hDL hSrcOk hDstOk (Or.inl h)))
  · intro h; exact hx (Or.inr (splTransferSignedFootprint_sub_slots hSL hDL hSrcOk hDstOk (Or.inr (Or.inl h))))
  · intro h; exact hx (Or.inr (splTransferSignedFootprint_sub_slots hSL hDL hSrcOk hDstOk (Or.inr (Or.inr (Or.inl h)))))
  · intro h; exact hx (Or.inr (splTransferSignedFootprint_sub_slots hSL hDL hSrcOk hDstOk (Or.inr (Or.inr (Or.inr h)))))

/-- **Pointer-Disjoint `CPI.tokenTransferCheckedSigned` Struct Preservation (`splTransferCheckedSigned_preserves_struct`)**:
    Preserves any `SpanValid base sz` struct disjoint from `src` and `dst` across PDA-signed SPL transfer. -/
theorem splTransferCheckedSigned_preserves_struct
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    {base sz : UInt64} (hv : SpanValid base sz)
    (hDisjSrc : spansDisjoint base sz src 253) (hDisjDst : spansDisjoint base sz dst 253)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    AccMemUnchanged s s' base sz ∧
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  rcases tokenTransferCheckedSigned_memStackOr hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcOk hDstOk hOk with
    ⟨hSp, hH, hC, hSl, _, _, _, _, hMem⟩
  refine ⟨hMem.accMemUnchanged hv ?_, hSp, hH, hC, hSl⟩
  rintro x hx (hs | hd)
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjSrc) hx hs
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDst) hx hd

/-- **Pointer-Disjoint `CPI.tokenTransferCheckedSigned` Array Preservation (`splTransferCheckedSigned_preserves_array`)**:
    Preserves a typed array (`ArraySlotFrame base 0 stride count`, `arrayView`, `arraySnapshot`) across PDA-signed SPL transfer. -/
theorem splTransferCheckedSigned_preserves_array
    {α : Type} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    (hDisjSrc : spansDisjoint base (count * stride) src 253)
    (hDisjDst : spansDisjoint base (count * stride) dst 253)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    AccMemUnchanged s s' base (count * stride) ∧
    arrayView s' base count.toNat stride decodeElem = arrayView s base count.toNat stride decodeElem ∧
    arraySnapshot s' base count.toNat stride decodeElem = arraySnapshot s base count.toNat stride decodeElem := by
  have ⟨hUnch, _⟩ := splTransferCheckedSigned_preserves_struct hPol hf.array_spanValid hDisjSrc hDisjDst
    hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcOk hDstOk hOk
  exact ⟨hUnch,
    (arrayView_eq_of_memEqRange hf hLocal hUnch).symm,
    (arraySnapshot_eq_of_memEqRange hf hLocal hUnch).symm⟩

/-- **`TxSlotBundle` Zero-Boilerplate `CPI.tokenTransferCheckedSigned` Frame (`splTransferCheckedSigned_bundle_frame`)**:
    Automatically discharges all `tokenTransferCheckedSigned_general_frame` pointer/bounds/id
    hypotheses from `TxSlotBundle` + `MemStackOr b.sPre s (b.inDirtyDataSlots dirty)` and lifts
    the write footprint directly into `b.inDirtySlots [iSrc.val, iDst.val]`. -/
theorem splTransferCheckedSigned_bundle_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true) (hNdDst : b.nonDup iDst = true)
    (hTokId : b.key iTok = splTokenProgId)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hOk : CPI.tokenTransferCheckedSigned (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val)
      amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp - 448 ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    accOwner s (b.slotPtr iSrc.val) = splTokenProgId ∧ accOwner s (b.slotPtr iDst.val) = splTokenProgId ∧
    (b.acct iSrc).data.size = 165 ∧ (b.acct iDst).data.size = 165 ∧
    MemStackOr s s' (b.inDirtySlots [iSrc.val, iDst.val]) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iSrc.val :: iDst.val :: dirty)) := by
  have hTok := b.slot_hdr_info_of_unchanged hNdTok (b.hdr_unchanged_of_inDirtyDataSlots hPre hNdTok)
  have hSrc := b.slot_hdr_info_of_unchanged hNdSrc (b.hdr_unchanged_of_inDirtyDataSlots hPre hNdSrc)
  have hDst := b.slot_hdr_info_of_unchanged hNdDst (b.hdr_unchanged_of_inDirtyDataSlots hPre hNdDst)
  rcases tokenTransferCheckedSigned_memStackOr hPol hHand hSpLo hSpHi
      hTok.2.2.2.1 (by have := hTok.2.2.2.2; omega) (hTok.1.trans hTokId)
      ⟨hSrc.2.2.2.1, hSrc.2.2.2.2⟩ ⟨hDst.2.2.2.1, hDst.2.2.2.2⟩ hOk with
    ⟨hSp, hH, hC, hSl, hSO, hDO, hSL, hDL, hMem⟩
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSrcI := b.slot_info hNdSrc
  have hDstI := b.slot_info hNdDst
  have hSrcSz : (b.acct iSrc).data.size = 165 := by
    have hSzI := b.hB.2.1 (b.accMeta iSrc) (List.getElem_mem (Nat.lt_of_lt_of_le iSrc.isLt b.hLen))
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hE := hSrc.2.2.1.symm.trans hSL
    have := congrArg UInt64.toNat hE
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h165] at this
  have hDstSz : (b.acct iDst).data.size = 165 := by
    have hSzI := b.hB.2.1 (b.accMeta iDst) (List.getElem_mem (Nat.lt_of_lt_of_le iDst.isLt b.hLen))
    have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have hE := hDst.2.2.1.symm.trans hDL
    have := congrArg UInt64.toNat hE
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), h165] at this
  have hCpiSlots : MemStackOr s s' (b.inDirtySlots [iSrc.val, iDst.val]) := by
    refine hMem.weaken ?_
    rintro x (hxS | hxD)
    · refine ⟨iSrc, by simp, hNdSrc, ?_⟩
      unfold inSpan at hxS; unfold inSlotFull inSpanNat
      have : (253 : UInt64).toNat = 253 := rfl
      rw [hSrcSz]; omega
    · refine ⟨iDst, by simp, hNdDst, ?_⟩
      unfold inSpan at hxD; unfold inSlotFull inSpanNat
      have : (253 : UInt64).toNat = 253 := rfl
      rw [hDstSz]; omega
  have hPreSlots : MemStackOr b.sPre s (b.inDirtySlots (iSrc.val :: iDst.val :: dirty)) :=
    (hPre.weaken (fun x hx => b.inDirtyDataSlots_sub_inDirtySlots hx)).weaken
      (fun _ ⟨j, hjM, hjNd, hjIn⟩ => ⟨j, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hjM), hjNd, hjIn⟩)
  have hCpiSlotsAll : MemStackOr s s' (b.inDirtySlots (iSrc.val :: iDst.val :: dirty)) :=
    hCpiSlots.weaken fun _ ⟨j, hjM, hjNd, hjIn⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjM
      exact ⟨j, by rcases hjM with h | h <;> simp [h], hjNd, hjIn⟩
  exact ⟨hSp, hH, hC, hSl, hSO, hDO, hSrcSz, hDstSz, hCpiSlots, hPreSlots.trans_same hCpiSlotsAll⟩

/-- **Zero-Boilerplate `CPI.tokenTransferCheckedSigned` Struct/Slot Preservation (`splTransferCheckedSigned_bundle_preserves_struct`)**:
    Preserves every field and byte of any `iTarget ∉ {iSrc, iDst}` in `TxSlotBundle` automatically. -/
theorem splTransferCheckedSigned_bundle_preserves_struct
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdDst : b.nonDup iDst = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTS : iTarget ≠ iSrc) (hNeTD : iTarget ≠ iDst)
    (hTokId : b.key iTok = splTokenProgId)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hOk : CPI.tokenTransferCheckedSigned (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val)
      amt dec tagU32 keySeedPtr bump s = .ok () s') :
    AccMemUnchanged s s' (b.dataPtr iTarget.val) (UInt64.ofNat (b.acct iTarget).data.size) ∧
    AccMemUnchanged s s' (b.slotPtr iTarget.val) (UInt64.ofNat (88 + (b.acct iTarget).data.size)) ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iSrc.val :: iDst.val :: dirty)) := by
  have ⟨_, _, _, _, _, _, _, _, hCpiSlots, hAll⟩ :=
    splTransferCheckedSigned_bundle_frame b hPol hNdTok hNdSrc hNdDst hTokId hPre hHand hSpLo hSpHi hOk
  have hNotIn : iTarget.val ∉ [iSrc.val, iDst.val] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hNeTS (Fin.ext h), fun h => hNeTD (Fin.ext h)⟩
  have ⟨hSlotU, hDataU⟩ := b.slot_unchanged_of_memStackOr hCpiSlots hNdTgt hNotIn
  exact ⟨hDataU, hSlotU, hAll⟩

/-- **Zero-Boilerplate `CPI.tokenTransferCheckedSigned` Array Preservation in `TxSlotBundle`**:
    Preserves any typed `arraySnapshot` stored in `iTarget ∉ {iSrc, iDst}` automatically. -/
theorem splTransferCheckedSigned_bundle_preserves_array
    {α : Type} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {iTok iSrc iMint iDst iAuth iTarget : Fin k}
    (hNdTok : b.nonDup iTok = true) (hNdSrc : b.nonDup iSrc = true)
    (hNdDst : b.nonDup iDst = true) (hNdTgt : b.nonDup iTarget = true)
    (hNeTS : iTarget ≠ iSrc) (hNeTD : iTarget ≠ iDst)
    (hTokId : b.key iTok = splTokenProgId)
    {hdrSz stride count : UInt64} (hf : ArraySlotFrame (b.dataPtr iTarget.val) hdrSz stride count)
    (hFit : hdrSz.toNat + count.toNat * stride.toNat ≤ (b.acct iTarget).data.size)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    {dirty : List Nat} {s s' : SvmState}
    (hPre : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hOk : CPI.tokenTransferCheckedSigned (b.slotPtr iTok.val) (b.slotPtr iSrc.val)
      (b.slotPtr iMint.val) (b.slotPtr iDst.val) (b.slotPtr iAuth.val)
      amt dec tagU32 keySeedPtr bump s = .ok () s') :
    arraySnapshot s' (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem =
      arraySnapshot s (b.dataPtr iTarget.val + hdrSz) count.toNat stride decodeElem ∧
    MemStackOr b.sPre s' (b.inDirtySlots (iSrc.val :: iDst.val :: dirty)) := by
  have ⟨hDataU, _, hAll⟩ := splTransferCheckedSigned_bundle_preserves_struct b hPol
    hNdTok hNdSrc hNdDst hNdTgt hNeTS hNeTD hTokId hPre hHand hSpLo hSpHi hOk
  exact ⟨(b.arraySnapshot_of_unchanged hNdTgt hDataU hf hFit decodeElem hLocal).symm, hAll⟩

private theorem splTransferFootprint_sub_slots {src dst : AccountView} {x : UInt64}
    (hx : SplTokenSpecs.SplTransferFootprint src dst x)
    (hSrcNW : src.toNat + 253 < 2 ^ 64) (hDstNW : dst.toNat + 253 < 2 ^ 64) :
    inSpan src 253 x ∨ inSpan dst 253 x := by
  have hSD : (AccountView.dataPtr src).toNat = src.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hDD : (AccountView.dataPtr dst).toNat = dst.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have hS64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hSD, h64]
  have hD64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by omega), hDD, h64]
  unfold SplTokenSpecs.SplTransferFootprint inSpan at *
  have : (8 : UInt64).toNat = 8 := rfl; have : (253 : UInt64).toNat = 253 := rfl
  rcases hx with h | h
  · left; rw [hS64] at h; omega
  · right; rw [hD64] at h; omega

/-- **Pointer-Disjoint `CPI.tokenTransferChecked` Struct Preservation (`splTransfer_preserves_struct`)**. -/
theorem splTransfer_preserves_struct
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8} {s s' : SvmState}
    {base sz : UInt64} (_hv : SpanValid base sz) (hBaseLo : ACC_MEM_LO.toNat ≤ base.toNat)
    (hDisjSrc : spansDisjoint base sz src 253) (hDisjDst : spansDisjoint base sz dst 253)
    (hHand : s.cpiHandler = hCpi) (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcNW : src.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s src ≠ accKey s dst) (hSlotsDisj : spansDisjoint src 253 dst 253)
    (hDel0 : s.readU32 (AccountView.dataPtr src + 72) = 0)
    (hNonNat : s.readU32 (AccountView.dataPtr src + 109) = 0)
    (hOk : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    AccMemUnchanged s s' base sz ∧
    s'.stackSp = s.stackSp - 376 ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
    splBalance s' src = splBalance s src - amt ∧ splBalance s' dst = splBalance s dst + amt := by
  rcases SplTokenSpecs.tokenTransferChecked_ok hPol hHand hSpLo hSpHi
      hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
      hDistinct hSlotsDisj hDel0 hNonNat hOk with
    ⟨hSp, hH, hC, _, _, hSB, hDB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFr⟩
  refine ⟨fun x hx => ?_, hSp, hH, hC, hSB, hDB⟩
  have hAcc : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpan at hx; omega
  refine (hFr x hAcc fun hf => ?_).symm
  rcases splTransferFootprint_sub_slots hf (by omega) (by omega) with hs | hd
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjSrc) hx hs
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjDst) hx hd

/-- **Pointer-Disjoint `CPI.tokenTransferChecked` Array Preservation (`splTransfer_preserves_array`)**. -/
theorem splTransfer_preserves_array
    {α : Type} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8} {s s' : SvmState}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count) (hBaseLo : ACC_MEM_LO.toNat ≤ base.toNat)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    (hDisjSrc : spansDisjoint base (count * stride) src 253)
    (hDisjDst : spansDisjoint base (count * stride) dst 253)
    (hHand : s.cpiHandler = hCpi) (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcNW : src.toNat + 253 + 10240 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 253 + 10240 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 170 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64)
    (hDistinct : accKey s src ≠ accKey s dst) (hSlotsDisj : spansDisjoint src 253 dst 253)
    (hDel0 : s.readU32 (AccountView.dataPtr src + 72) = 0)
    (hNonNat : s.readU32 (AccountView.dataPtr src + 109) = 0)
    (hOk : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    AccMemUnchanged s s' base (count * stride) ∧
    arrayView s' base count.toNat stride decodeElem = arrayView s base count.toNat stride decodeElem ∧
    arraySnapshot s' base count.toNat stride decodeElem = arraySnapshot s base count.toNat stride decodeElem := by
  have ⟨hUnch, _⟩ := splTransfer_preserves_struct hPol hf.array_spanValid hBaseLo hDisjSrc hDisjDst
    hHand hSpLo hSpHi hTokLo hTokNW hTokId hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    hDistinct hSlotsDisj hDel0 hNonNat hOk
  exact ⟨hUnch,
    (arrayView_eq_of_memEqRange hf hLocal hUnch).symm,
    (arraySnapshot_eq_of_memEqRange hf hLocal hUnch).symm⟩

/-! ### 3. System Program Transfer (`CPI.systemTransfer`) Spec & Framing -/

private theorem stackAlloc_ok' {n : UInt64} {s s' : SvmState} {p : Ptr}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hGe : n.toNat ≤ s.stackSp.toNat)
    (hOk : stackAlloc n s = .ok p s') :
    p = s.stackSp - n ∧ p.toNat + n.toNat = s.stackSp.toNat ∧ s' = { s with stackSp := p } := by
  unfold stackAlloc rawStackAlloc at hOk; rw [hAlign] at hOk; cases hOk
  exact ⟨rfl, by rw [u64_sub_toNat_noWrap hGe]; omega, rfl⟩

private theorem writeMeta_slot {m : Ptr} {a : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m a w sg s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h; cases h; rfl

private theorem writeAccountInfo_slot {p : Ptr} {a : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p a s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
  cases h; rfl

private theorem writeInstruction_slot {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h; cases h; rfl

/-- State-level specification and exact `MemStackOr` frame for `CPI.systemTransfer`. -/
theorem systemTransfer_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg fromAcc toAcc : AccountView} {lamports : UInt64} {s s' : SvmState}
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 ≤ 2 ^ 64)
    (hSysId : accKey s sysProg = systemProgId)
    (hFromLo : ACC_MEM_LO.toNat ≤ fromAcc.toNat) (hFromNW : fromAcc.toNat + 88 ≤ 2 ^ 64)
    (hToLo : ACC_MEM_LO.toNat ≤ toAcc.toNat) (hToNW : toAcc.toNat + 88 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (fromAcc + ABI.accLamportsOffset) 8 (toAcc + ABI.accLamportsOffset) 8)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.stackSp = s.stackSp - 200 ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    s.mem (fromAcc + ABI.accIsSignerOffset) ≠ 0 ∧
    s.mem (fromAcc + ABI.accIsWritableOffset) ≠ 0 ∧
    s.mem (toAcc + ABI.accIsWritableOffset) ≠ 0 ∧
    lamports.toNat ≤ (s.readU64 (fromAcc + ABI.accLamportsOffset)).toNat ∧
    (s.readU64 (toAcc + ABI.accLamportsOffset)).toNat + lamports.toNat < 2 ^ 64 ∧
    s'.readU64 (fromAcc + ABI.accLamportsOffset) = s.readU64 (fromAcc + ABI.accLamportsOffset) - lamports ∧
    s'.readU64 (toAcc + ABI.accLamportsOffset) = s.readU64 (toAcc + ABI.accLamportsOffset) + lamports ∧
    MemStackOr s s' (fun x =>
      inSpan (fromAcc + ABI.accLamportsOffset) 8 x ∨ inSpan (toAcc + ABI.accLamportsOffset) 8 x) := by
  unfold CPI.systemTransfer at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨b, sA, hAlloc, hOk⟩
  have ⟨hB, hBHi, hsA⟩ := stackAlloc_ok' (n := 200) (by decide) hSpLo hAlloc
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD0, hD0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sD1, hD1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM0, hM0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sM1, hM1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI0, hI0, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sI1, hI1, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sPrep, hIx, hOk⟩
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, sPost, hSys, hReq⟩
  unfold SolanaM.require at hReq
  by_cases hRc : (rc == 0) = true
  · simp only [hRc, ↓reduceIte] at hReq
    rcases (pure_ok_iff ..).mp hReq with ⟨_, rfl⟩
    have hRc0 : rc = 0 := beq_iff_eq.mp hRc; subst hRc0
    cases hD0; cases hD1
    have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h4n : (4 : UInt64).toNat = 4 := rfl
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have h10n : (10 : UInt64).toNat = 10 := rfl
    have h16n : (16 : UInt64).toNat = 16 := rfl
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h51n : (51 : UInt64).toNat = 51 := rfl
    have h56n : (56 : UInt64).toNat = 56 := rfl
    have h72n : (72 : UInt64).toNat = 72 := rfl
    have h184n : (184 : UInt64).toNat = 184 := rfl
    have h200n : (200 : UInt64).toNat = 200 := rfl
    have hLamOff : ABI.accLamportsOffset.toNat = 72 := rfl
    have hDLOff : ABI.accDataLenOffset.toNat = 80 := rfl
    have hSigOff : ABI.accIsSignerOffset.toNat = 1 := rfl
    have hWrtOff : ABI.accIsWritableOffset.toNat = 2 := rfl
    have h184 : (b + 184).toNat = b.toNat + 184 := by rw [u64_add_toNat_noWrap (by omega), h184n]
    have h188 : (b + 184 + 4).toNat = b.toNat + 188 := by rw [u64_add_toNat_noWrap (by omega), h184, h4n]
    have h40 : (b + 40).toNat = b.toNat + 40 := by rw [u64_add_toNat_noWrap (by omega), h40n]
    have h56 : (b + 40 + 16).toNat = b.toNat + 56 := by rw [u64_add_toNat_noWrap (by omega), h40, h16n]
    have h72 : (b + 72).toNat = b.toNat + 72 := by rw [u64_add_toNat_noWrap (by omega), h72n]
    have h128 : (b + 72 + 56).toNat = b.toNat + 128 := by rw [u64_add_toNat_noWrap (by omega), h72, h56n]
    have hSM0 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM0
    have hSM1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hM1
    have hSI0 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI0
    have hSI1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) hI1
    have hSIx := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hIx
    have hAbvSt : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sPrep.mem x = s.mem x := fun x hx => by
      rw [hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
          mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega)
            (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; omega), hsA]
    have hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x :=
      fun x hx => hAbvSt x (by omega)
    have hDataEq : ∀ x, inSpanNat (b + 184) 12 x →
        sPrep.mem x = (((sA.writeU32 (b + 184 + 0) 2).writeU64 (b + 184 + 4) lamports)).mem x := fun x hx => by
      unfold inSpanNat at hx
      rw [hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
          hSM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
    obtain ⟨_, _, _, proposedMem, hHandCall, hSp', hH', hC', hSl', hMem'⟩ :=
      sysInvokeSignedC_ok0_elim b (b + 72) 2 0 0 sPrep s' hSys
    have hPrepSp : sPrep.stackSp = b := by
      rw [hSIx.1, hSI1.1, hSI0.1, hSM1.1, hSM0.1]; change sA.stackSp = b; rw [hsA]
    have hPrepHand : sPrep.cpiHandler = hCpi := by
      rw [hSIx.2.1, hSI1.2.1, hSI0.2.1, hSM1.2.1, hSM0.2.1]; change sA.cpiHandler = hCpi; rw [hsA]; exact hHand
    have hPrepCaller : sPrep.callerProgramId = s.callerProgramId := by
      rw [hSIx.2.2.1, hSI1.2.2.1, hSI0.2.2.1, hSM1.2.2.1, hSM0.2.2.1]; change sA.callerProgramId = _; rw [hsA]
    have hPrepSlot : sPrep.slot = s.slot := by
      rw [writeInstruction_slot hIx, writeAccountInfo_slot hI1, writeAccountInfo_slot hI0,
          writeMeta_slot hM1, writeMeta_slot hM0]
      change sA.slot = s.slot; rw [hsA]
    let inv := decodeCpiInvocation sPrep.mem b (b + 72) 2 0 0 sPrep.callerProgramId sPrep.txDataAllocated
    have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := hSIx.2.2.2.2.1
    have hInvDP : inv.dataPtr = b + 184 := hSIx.2.2.2.2.2.2.2.1
    have hInvDL : inv.dataLen = 12 := hSIx.2.2.2.2.2.2.2.2.1
    have hProgSys : isSystemProgInv sPrep.mem inv := by
      rw [isSystemProgInv_iff_readPubkey sPrep inv, hInvProg]
      have hKP : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 := keyPtr_toNat_of_lt (by omega)
      rw [readPubkey_eq_of_memEqRange (s1 := sPrep) (s2 := s) (by omega)
        (fun x hx => hAbv x (by unfold inSpan at hx; omega))]
      exact hSysId
    have hDefOk : defaultCpiHandler sPrep.mem inv = (0, proposedMem) := by
      rw [hPrepHand] at hHandCall; exact (hPol.1 sPrep.mem inv (Or.inr hProgSys)).symm.trans hHandCall
    have hOp2 : memReadU32 sPrep.mem (b + 184) = 2 := by
      show sPrep.readU32 (b + 184) = 2
      rw [readU32_eq_of_memEqRange (s1 := sPrep)
        (s2 := (sA.writeU32 (b + 184 + 0) 2).writeU64 (b + 184 + 4) lamports) (by omega)
        (fun x hx => hDataEq x (by unfold inSpan at hx; unfold inSpanNat; omega)),
        readU32_eq_of_memEqRange (s2 := sA.writeU32 (b + 184 + 0) 2) (by omega)
        (fun x hx => mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hx hin; omega)),
        u64_add_0, readU32_writeU32_same]
    have hAmt : memReadU64 sPrep.mem (b + 184 + 4) = lamports := by
      show sPrep.readU64 (b + 184 + 4) = lamports
      rw [readU64_eq_of_memEqRange (s1 := sPrep)
        (s2 := (sA.writeU32 (b + 184 + 0) 2).writeU64 (b + 184 + 4) lamports) (by omega)
        (fun x hx => hDataEq x (by unfold inSpan at hx; unfold inSpanNat; omega)),
        SvmState.readU64_writeU64_same]
    have hInfo0 : decodeCpiInfos sPrep.mem (b + 72) 2 = [
        { infoPtr := b + 72, keyPtr := AccountView.keyPtr fromAcc, lamportsPtr := fromAcc + ABI.accLamportsOffset,
          dataLen := s.readU64 (fromAcc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr fromAcc,
          ownerPtr := AccountView.ownerPtr fromAcc,
          isSigner := s.mem (fromAcc + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (fromAcc + ABI.accIsWritableOffset) != 0 },
        { infoPtr := b + 72 + 56, keyPtr := AccountView.keyPtr toAcc, lamportsPtr := toAcc + ABI.accLamportsOffset,
          dataLen := s.readU64 (toAcc + ABI.accDataLenOffset), dataPtr := AccountView.dataPtr toAcc,
          ownerPtr := AccountView.ownerPtr toAcc,
          isSigner := s.mem (toAcc + ABI.accIsSignerOffset) != 0,
          isWritable := s.mem (toAcc + ABI.accIsWritableOffset) != 0 }] := by
      have hAbvI0 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sI0.mem x = s.mem x := fun x hx => by
        rw [hSI0.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            hSM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
            mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega)
              (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; omega), hsA]
      have hAbvM1 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sM1.mem x = s.mem x := fun x hx => by
        rw [hSM1.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            hSM0.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
            mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by unfold inSpan at hin; omega),
            mem_writeU32_outside _ _ x _ (by rw [u64_add_0]; omega)
              (fun hin => by unfold inSpan at hin; rw [u64_add_0] at hin; omega), hsA]
      have hF80 : (fromAcc + ABI.accDataLenOffset).toNat = fromAcc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), hDLOff]
      have hT80 : (toAcc + ABI.accDataLenOffset).toNat = toAcc.toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), hDLOff]
      have hDLF : sM1.readU64 (fromAcc + ABI.accDataLenOffset) = s.readU64 (fromAcc + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) (fun x hx => hAbvM1 x (by unfold inSpan at hx; omega))
      have hDLT : sI0.readU64 (toAcc + ABI.accDataLenOffset) = s.readU64 (toAcc + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) (fun x hx => hAbvI0 x (by unfold inSpan at hx; omega))
      have hSigF : sM1.mem (fromAcc + ABI.accIsSignerOffset) = s.mem (fromAcc + ABI.accIsSignerOffset) :=
        hAbvM1 _ (by rw [u64_add_toNat_noWrap (by omega), hSigOff]; omega)
      have hWrtF : sM1.mem (fromAcc + ABI.accIsWritableOffset) = s.mem (fromAcc + ABI.accIsWritableOffset) :=
        hAbvM1 _ (by rw [u64_add_toNat_noWrap (by omega), hWrtOff]; omega)
      have hSigT : sI0.mem (toAcc + ABI.accIsSignerOffset) = s.mem (toAcc + ABI.accIsSignerOffset) :=
        hAbvI0 _ (by rw [u64_add_toNat_noWrap (by omega), hSigOff]; omega)
      have hWrtT : sI0.mem (toAcc + ABI.accIsWritableOffset) = s.mem (toAcc + ABI.accIsWritableOffset) :=
        hAbvI0 _ (by rw [u64_add_toNat_noWrap (by omega), hWrtOff]; omega)
      have hEq0 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (b + 72 + off) = sI0.readU64 (b + 72 + off) := fun off ho => by
        have hOff := u64_add_toNat_noWrap (a := b + 72) (b := off) (by omega)
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          rw [hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega),
              hSI1.2.2.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)]
      have hEq08 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (b + 72 + off) = sI0.mem (b + 72 + off) := fun off ho => by
        have hOff := u64_add_toNat_noWrap (a := b + 72) (b := off) (by omega)
        rw [hSIx.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega),
            hSI1.2.2.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega)]
      have hEq1 : ∀ off : UInt64, off.toNat + 8 ≤ 51 → memReadU64 sPrep.mem (b + 72 + 56 + off) = sI1.readU64 (b + 72 + 56 + off) := fun off ho => by
        have hOff := u64_add_toNat_noWrap (a := b + 72 + 56) (b := off) (by omega)
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact hSIx.2.2.2.2.2.2.2.2.2 x (fun hin => by unfold inSpanNat at hin; omega)
      have hEq18 : ∀ off : UInt64, off.toNat < 51 → sPrep.mem (b + 72 + 56 + off) = sI1.mem (b + 72 + 56 + off) := fun off ho => by
        have hOff := u64_add_toNat_noWrap (a := b + 72 + 56) (b := off) (by omega)
        exact hSIx.2.2.2.2.2.2.2.2.2 _ (fun hin => by unfold inSpanNat at hin; omega)
      unfold decodeCpiInfos; dsimp only
      have hK0 : memReadU64 sPrep.mem (b + 72) = AccountView.keyPtr fromAcc := by
        have h0 := hEq0 0 (by decide); rw [u64_add_0] at h0; exact h0.trans hSI0.2.2.2.2.1
      have hK1 : memReadU64 sPrep.mem (b + 72 + 56) = AccountView.keyPtr toAcc := by
        have h0 := hEq1 0 (by decide); rw [u64_add_0] at h0; exact h0.trans hSI1.2.2.2.2.1
      rw [hK0, (hEq0 8 (by decide)).trans hSI0.2.2.2.2.2.1, (hEq0 16 (by decide)).trans (hSI0.2.2.2.2.2.2.1.trans hDLF),
          (hEq0 24 (by decide)).trans hSI0.2.2.2.2.2.2.2.1, (hEq0 32 (by decide)).trans hSI0.2.2.2.2.2.2.2.2.1,
          (hEq08 48 (by decide)).trans (hSI0.2.2.2.2.2.2.2.2.2.1.trans hSigF),
          (hEq08 49 (by decide)).trans (hSI0.2.2.2.2.2.2.2.2.2.2.1.trans hWrtF)]
      unfold decodeCpiInfos; dsimp only
      rw [hK1, (hEq1 8 (by decide)).trans hSI1.2.2.2.2.2.1, (hEq1 16 (by decide)).trans (hSI1.2.2.2.2.2.2.1.trans hDLT),
          (hEq1 24 (by decide)).trans hSI1.2.2.2.2.2.2.2.1, (hEq1 32 (by decide)).trans hSI1.2.2.2.2.2.2.2.2.1,
          (hEq18 48 (by decide)).trans (hSI1.2.2.2.2.2.2.2.2.2.1.trans hSigT),
          (hEq18 49 (by decide)).trans (hSI1.2.2.2.2.2.2.2.2.2.2.1.trans hWrtT)]
      rfl
    have hFLam : (fromAcc + ABI.accLamportsOffset).toNat = fromAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), hLamOff]
    have hTLam : (toAcc + ABI.accLamportsOffset).toNat = toAcc.toNat + 72 := by
      rw [u64_add_toNat_noWrap (by omega), hLamOff]
    have hFLamNW : (fromAcc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by omega
    have hTLamNW : (toAcc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 := by omega
    rcases defaultCpiHandler_systemTransfer_frame_ok sPrep.mem proposedMem inv _ _ []
        hProgSys (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp2) hInfo0
        hDisj hFLamNW hTLamNW hDefOk with
      ⟨hCS0, hCW0, hCW1, _, hOwn0, hBalLe, hNoOv, hFromPost, hToPost, hFr⟩
    rw [hInvDP, hAmt] at hBalLe hNoOv hFromPost hToPost
    have hFLamPre : memReadU64 sPrep.mem (fromAcc + ABI.accLamportsOffset) = s.readU64 (fromAcc + ABI.accLamportsOffset) := by
      rw [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange hFLamNW fun x hx =>
        hAbv x (by unfold inSpan at hx; omega)
    have hTLamPre : memReadU64 sPrep.mem (toAcc + ABI.accLamportsOffset) = s.readU64 (toAcc + ABI.accLamportsOffset) := by
      rw [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange hTLamNW fun x hx =>
        hAbv x (by unfold inSpan at hx; omega)
    rw [hFLamPre] at hBalLe hFromPost; rw [hTLamPre] at hNoOv hToPost
    have hSig0 : s.mem (fromAcc + ABI.accIsSignerOffset) ≠ 0 := fun hz => by
      unfold cpiCalleeIsSigner at hCS0; dsimp only at hCS0
      have hSL0 : inv.seedsLen = 0 := rfl
      rw [hSL0, cpiSignedBySeeds_eq_false_of_zero] at hCS0
      simp only [hz, bne_self_eq_false, Bool.false_or, Bool.and_false] at hCS0
      split at hCS0
      · cases hCS0
      · split at hCS0 <;> cases hCS0
    have hWrt0 : s.mem (fromAcc + ABI.accIsWritableOffset) ≠ 0 := fun hz => by
      unfold cpiCalleeIsWritable at hCW0; dsimp only at hCW0; simp [hz] at hCW0
    have hWrt1 : s.mem (toAcc + ABI.accIsWritableOffset) ≠ 0 := fun hz => by
      unfold cpiCalleeIsWritable at hCW1; dsimp only at hCW1; simp [hz] at hCW1
    have hInWrt : ∀ (info : CpiAccountInfo) (acc : AccountView) (idx : Nat), info ∈ inv.infos →
        cpiCalleeIsWritable sPrep.mem inv idx info = true → info.lamportsPtr = acc + ABI.accLamportsOffset →
        (acc + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 →
        (memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr = true ∨
          memReadU64 sPrep.mem info.lamportsPtr ≤ memReadU64 proposedMem info.lamportsPtr) →
        ∀ x, inSpan (acc + ABI.accLamportsOffset) 8 x → s'.mem x = proposedMem x := by
      intro info acc idx hMemI hWI hLP hNW hLamOk x hx
      rw [hMem' x]
      have hIn : x - info.lamportsPtr < 8 := by
        rw [hLP]; unfold inSpan at hx
        exact UInt64.lt_iff_toNat_lt.mpr (by rw [u64_sub_toNat_noWrap hx.1]; omega)
      have hAllow : (memEq32 sPrep.mem info.ownerPtr inv.progKeyPtr ||
          decide (memReadU64 sPrep.mem info.lamportsPtr ≤ memReadU64 proposedMem info.lamportsPtr)) = true := by
        rcases hLamOk with hO | hL
        · simp [hO]
        · simp [hL]
      have hAW : cpiAddrWritable sPrep.mem proposedMem inv x = true := by
        unfold cpiAddrWritable; refine List.any_eq_true.mpr ⟨info, hMemI, ?_⟩
        unfold cpiAccountWritable cpiWriteWindowOf
        simp [cpiMetaAllowsWrite_of_calleeWritable sPrep.mem inv idx info hWI, CpiWriteWindow.contains, hIn, hAllow]
      rw [hAW]; rfl
    have hFromOwn : memEq32 sPrep.mem (AccountView.ownerPtr fromAcc) inv.progKeyPtr = true := by
      rw [memEq32_iff_readPubkey sPrep]
      have hFO := (memIsZero32_iff_readPubkey sPrep (AccountView.ownerPtr fromAcc)).mp hOwn0
      have hIP := (isSystemProgInv_iff_readPubkey sPrep inv).mp hProgSys
      exact hFO.trans hIP.symm
    have hToLe : s.readU64 (toAcc + ABI.accLamportsOffset) ≤ s.readU64 (toAcc + ABI.accLamportsOffset) + lamports :=
      UInt64.le_iff_toNat_le.mpr (by rw [u64_add_toNat_noWrap hNoOv]; omega)
    have hFromPost' : s'.readU64 (fromAcc + ABI.accLamportsOffset) =
        s.readU64 (fromAcc + ABI.accLamportsOffset) - lamports := by
      rw [readU64_eq_of_memEqRange (s1 := s') (s2 := { SvmState.empty with mem := proposedMem }) hFLamNW
        (hInWrt _ fromAcc 0 (by show _ ∈ decodeCpiInfos sPrep.mem (b + 72) 2; rw [hInfo0]; simp) hCW0 rfl hFLamNW (Or.inl hFromOwn))]
      exact hFromPost
    have hToPost' : s'.readU64 (toAcc + ABI.accLamportsOffset) =
        s.readU64 (toAcc + ABI.accLamportsOffset) + lamports := by
      rw [readU64_eq_of_memEqRange (s1 := s') (s2 := { SvmState.empty with mem := proposedMem }) hTLamNW
        (hInWrt _ toAcc 1 (by show _ ∈ decodeCpiInfos sPrep.mem (b + 72) 2; rw [hInfo0]; simp) hCW1 rfl hTLamNW
          (Or.inr (by dsimp only; rw [hToPost, hTLamPre]; exact hToLe)))]
      exact hToPost
    have hMemStack : MemStackOr s s' (fun x =>
        inSpan (fromAcc + ABI.accLamportsOffset) 8 x ∨ inSpan (toAcc + ABI.accLamportsOffset) 8 x) := by
      intro x hx
      have hSt : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun h => hx (Or.inl h)
      rw [hMem' x]; split
      · rw [hFr x (fun hor => hx (Or.inr hor))]; exact hAbvSt x hSt
      · exact hAbvSt x hSt
    exact ⟨hSp'.trans (hPrepSp.trans hB), hH'.trans (hPrepHand.trans hHand.symm), hC'.trans hPrepCaller,
      hSl'.trans hPrepSlot, hSig0, hWrt0, hWrt1, hBalLe, hNoOv, hFromPost', hToPost', hMemStack⟩
  · simp [hRc, SolanaM.fail] at hReq

/-- **Pointer-Disjoint `CPI.systemTransfer` Struct Preservation (`systemTransfer_preserves_struct`)**. -/
theorem systemTransfer_preserves_struct
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg fromAcc toAcc : AccountView} {lamports : UInt64} {s s' : SvmState}
    {base sz : UInt64} (hv : SpanValid base sz)
    (hDisjFrom : spansDisjoint base sz (fromAcc + ABI.accLamportsOffset) 8)
    (hDisjTo : spansDisjoint base sz (toAcc + ABI.accLamportsOffset) 8)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 ≤ 2 ^ 64)
    (hSysId : accKey s sysProg = systemProgId)
    (hFromLo : ACC_MEM_LO.toNat ≤ fromAcc.toNat) (hFromNW : fromAcc.toNat + 88 ≤ 2 ^ 64)
    (hToLo : ACC_MEM_LO.toNat ≤ toAcc.toNat) (hToNW : toAcc.toNat + 88 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (fromAcc + ABI.accLamportsOffset) 8 (toAcc + ABI.accLamportsOffset) 8)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    AccMemUnchanged s s' base sz ∧
    s'.stackSp = s.stackSp - 200 ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  rcases systemTransfer_ok hPol hHand hSpLo hSpHi hSysLo hSysNW hSysId hFromLo hFromNW hToLo hToNW hDisj hOk with
    ⟨hSp, hH, hC, hSl, _, _, _, _, _, _, _, hMem⟩
  refine ⟨hMem.accMemUnchanged hv ?_, hSp, hH, hC, hSl⟩
  rintro x hx (hf | ht)
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjFrom) hx hf
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisjTo) hx ht

/-- **Pointer-Disjoint `CPI.systemTransfer` Array Preservation (`systemTransfer_preserves_array`)**. -/
theorem systemTransfer_preserves_array
    {α : Type} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {sysProg fromAcc toAcc : AccountView} {lamports : UInt64} {s s' : SvmState}
    {base stride count : UInt64} (hf : ArraySlotFrame base 0 stride count)
    (decodeElem : SvmState → Ptr → α)
    (hLocal : ∀ {st1 st2 : SvmState} {p : Ptr},
      SpanValid p stride → memEqRange st1.mem st2.mem p stride → decodeElem st1 p = decodeElem st2 p)
    (hDisjFrom : spansDisjoint base (count * stride) (fromAcc + ABI.accLamportsOffset) 8)
    (hDisjTo : spansDisjoint base (count * stride) (toAcc + ABI.accLamportsOffset) 8)
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ sysProg.toNat) (hSysNW : sysProg.toNat + 88 ≤ 2 ^ 64)
    (hSysId : accKey s sysProg = systemProgId)
    (hFromLo : ACC_MEM_LO.toNat ≤ fromAcc.toNat) (hFromNW : fromAcc.toNat + 88 ≤ 2 ^ 64)
    (hToLo : ACC_MEM_LO.toNat ≤ toAcc.toNat) (hToNW : toAcc.toNat + 88 ≤ 2 ^ 64)
    (hDisj : spansDisjoint (fromAcc + ABI.accLamportsOffset) 8 (toAcc + ABI.accLamportsOffset) 8)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    AccMemUnchanged s s' base (count * stride) ∧
    arrayView s' base count.toNat stride decodeElem = arrayView s base count.toNat stride decodeElem ∧
    arraySnapshot s' base count.toNat stride decodeElem = arraySnapshot s base count.toNat stride decodeElem := by
  have ⟨hUnch, _⟩ := systemTransfer_preserves_struct hPol hf.array_spanValid hDisjFrom hDisjTo
    hHand hSpLo hSpHi hSysLo hSysNW hSysId hFromLo hFromNW hToLo hToNW hDisj hOk
  exact ⟨hUnch,
    (arrayView_eq_of_memEqRange hf hLocal hUnch).symm,
    (arraySnapshot_eq_of_memEqRange hf hLocal hUnch).symm⟩

/-! ### 4. Smoke Test: Zero-Boilerplate State-Struct Update + SPL Transfer Preservation -/

private def sampleWithdrawHandler
    (stateAcc tokProg src mint dst pda : AccountView)
    (amt : UInt64) (dec : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  storeU64 (AccountView.dataPtr stateAcc) 16 amt
  CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump

theorem smoke_typed_cpi_preserves_struct
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (b : TxSlotBundle c metas signers ix progId 6)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    (hNd0 : b.nonDup 0 = true) (hNd1 : b.nonDup 1 = true)
    (hNd2 : b.nonDup 2 = true) (hNd4 : b.nonDup 4 = true)
    (hTokId : b.key 1 = splTokenProgId)
    (hStateSize : 24 ≤ (b.acct 0).data.size)
    (hHand : b.sPre.cpiHandler = hCpi)
    (hSpLo : 448 ≤ b.sPre.stackSp.toNat) (hSpHi : b.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amt : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {sPost : SvmState}
    (hOk : sampleWithdrawHandler (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2)
      (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) amt dec tagU32 keySeedPtr bump b.sPre = .ok () sPost) :
    sPost.readU64 (b.dataPtr 0 + 16) = amt ∧
    MemStackOr b.sPre sPost (b.inDirtySlots [2, 4, 0]) := by
  unfold sampleWithdrawHandler at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, sMid, hStore, hCpiOk⟩
  have hSv0 := (b.slot_spanValid hNd0).1
  have hSz0 : (b.acct 0).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta 0) (List.getElem_mem (Nat.lt_of_lt_of_le (0 : Fin 6).isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hFit : (16 : UInt64).toNat + 8 ≤ (UInt64.ofNat (b.acct 0).data.size).toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; exact hStateSize
  have hNW16 : (b.dataPtr 0 + 16).toNat + 8 ≤ 2 ^ 64 := (hSv0.field_noWrap hFit).2.1
  have hStore' : LeanSVM.storeU64 (b.dataPtr 0) 16 amt b.sPre = .ok () sMid := hStore
  have hW0 : StructMemWrites (b.dataPtr 0) [⟨16, 8⟩] b.sPre sMid := StructMemWrites.storeU64 hNW16 hStore'
  have hDirty0 : MemStackOr b.sPre sMid (b.inDirtyDataSlots [0]) :=
    hW0.to_memStackOr.weaken fun x ⟨g, hg, hx⟩ => by
      simp only [List.mem_singleton] at hg; subst hg
      refine ⟨0, by simp, hNd0, ?_⟩
      have hSub := hSv0.inSpan_sub hFit hx
      unfold inSpan at hSub; unfold inSpanNat
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hSub
      have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; exact ⟨hSub.1, by omega⟩
  rw [storeU64_ok_iff] at hStore'
  have hSpMid : sMid.stackSp = b.sPre.stackSp := by rw [hStore']; rfl
  have hHandMid : sMid.cpiHandler = hCpi := by rw [hStore']; exact hHand
  have hNe02 : (0 : Fin 6) ≠ 2 := by decide
  have hNe04 : (0 : Fin 6) ≠ 4 := by decide
  have ⟨hDataU, _, hAll⟩ := splTransferCheckedSigned_bundle_preserves_struct b hPol
    (iTok := 1) (iSrc := 2) (iMint := 3) (iDst := 4) (iAuth := 5) (iTarget := 0)
    hNd1 hNd2 hNd4 hNd0 hNe02 hNe04 hTokId hDirty0 hHandMid (by rw [hSpMid]; exact hSpLo)
    (by rw [hSpMid]; exact hSpHi) hCpiOk
  have hReadMid : sMid.readU64 (b.dataPtr 0 + 16) = amt := by
    rw [hStore']; exact SvmState.readU64_writeU64_same _ _ _
  exact ⟨(hDataU.readU64 hSv0 hFit).symm.trans hReadMid, hAll⟩

end LeanSVM.Verify

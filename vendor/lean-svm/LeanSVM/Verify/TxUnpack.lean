/-
  LeanSVM.Verify.TxUnpack
  Declarative Multi-Account `serializeTx` Unpacker & `commitTx` Bridge (`TxSlotBundle`):
    1. `TxSlotBundle c metas signers ix progId k`: packages `AgaveTxBounds`, `k ≤ metas.length`,
       and a per-slot `nonDup : Fin k → Bool` predicate (supporting both all-non-dup and
       optional/dup slots).
    2. `nextCursor_chain_ok` & cursor/parse extractors (`firstAcc_eq`, `nextCursor_at`,
       `bind_nextCursor`, `skipAccounts_ok`), eliminating per-program `mkNC` boilerplate.
    3. Pairwise disjointness & geometry (`slot_info`, `slot_spanValid`, `key_ne`,
       `disj_data`, `disj_hdr`, `disj_stack`, `disj_progId`).
    4. Single-call account-check extractors (`unpack_requireWritable_meta`,
       `unpack_requireSigner_meta`, `unpack_owned_magic_slot`).
    5. `commitTx` readback bridge (`inDirtySlots`, `inDirtyDataSlots`,
       `commitTx_untouched_of_memStackOr`, `commitTx_dirty_readback`,
       `commitTx_dirty_readback_of_dataWrites`).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.StructFrame

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. `TxSlotBundle` Structure & Basic Slot Accessors -/

/-- Declarative multi-account bundle for the first `k ≤ metas.length` serialized accounts.
    `nonDup i = true` certifies that slot `i` is a non-duplicate account entry. -/
structure TxSlotBundle (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (k : Nat) where
  hB      : AgaveTxBounds c metas signers ix
  hLen    : k ≤ metas.length
  nonDup  : Fin k → Bool := fun _ => true
  hNonDup : ∀ i : Fin k, nonDup i = true →
    ((txAccSpecs c metas signers)[i.val]'(by
      rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt hLen)).isDup = false

namespace TxSlotBundle

section Core

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {k : Nat}

def specs (_b : TxSlotBundle c metas signers ix progId k) : List SerializedAccSpec :=
  txAccSpecs c metas signers
def sPre (_b : TxSlotBundle c metas signers ix progId k) : SvmState :=
  serializeTx c metas signers ix progId
def sPreCpi (_b : TxSlotBundle c metas signers ix progId k) (hCpi : VerifyCpiHandler) : SvmState :=
  serializeTxWithCpi c metas signers ix progId hCpi
def slotPtr (b : TxSlotBundle c metas signers ix progId k) (i : Nat) : Ptr :=
  accPtr ACC_MEM_LO b.specs i
def dataPtr (b : TxSlotBundle c metas signers ix progId k) (i : Nat) : Ptr :=
  AccountView.dataPtr (b.slotPtr i)
def progIdPtr (b : TxSlotBundle c metas signers ix progId k) : Ptr :=
  afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size

def accMeta (b : TxSlotBundle c metas signers ix progId k) (i : Fin k) : TxAccMeta :=
  metas[i.val]'(Nat.lt_of_lt_of_le i.isLt b.hLen)
def key (b : TxSlotBundle c metas signers ix progId k) (i : Fin k) : Pubkey := (b.accMeta i).key
def acct (b : TxSlotBundle c metas signers ix progId k) (i : Fin k) : ChainAcct :=
  c.acctOrEmpty (b.key i)

variable (b : TxSlotBundle c metas signers ix progId k)

theorem validInput : ValidSerializedInput b.sPre ACC_MEM_LO b.specs (UInt64.ofNat ix.size) :=
  serializeTx_valid_input_of_bounds c metas signers ix progId b.hB

theorem validInputWithCpi (hCpi : VerifyCpiHandler) :
    ValidSerializedInput (b.sPreCpi hCpi) ACC_MEM_LO b.specs (UInt64.ofNat ix.size) :=
  serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi b.hB

theorem sPreCpi_mem (hCpi : VerifyCpiHandler) : (b.sPreCpi hCpi).mem = b.sPre.mem := rfl
theorem sPreCpi_readU8 (hCpi : VerifyCpiHandler) (p : Ptr) : (b.sPreCpi hCpi).readU8 p = b.sPre.readU8 p := rfl
theorem sPreCpi_readU32 (hCpi : VerifyCpiHandler) (p : Ptr) : (b.sPreCpi hCpi).readU32 p = b.sPre.readU32 p := rfl
theorem sPreCpi_readU64 (hCpi : VerifyCpiHandler) (p : Ptr) : (b.sPreCpi hCpi).readU64 p = b.sPre.readU64 p := rfl
theorem sPreCpi_readPubkey (hCpi : VerifyCpiHandler) (p : Ptr) : readPubkey (b.sPreCpi hCpi) p = readPubkey b.sPre p := rfl

theorem firstAcc_eq : Input.firstAccount ACC_MEM_LO = b.slotPtr 0 := by
  unfold Input.firstAccount slotPtr accPtr specs
  have h0 : accOffsetNat (txAccSpecs c metas signers) 0 = 0 := by
    cases txAccSpecs c metas signers <;> rfl
  rw [h0]; exact (u64_add_0 _).symm

/-! ### 2. Cursor Chain & `skipAccounts` Extractors -/

theorem nextCursor_at {i : Nat} (hi : i < metas.length) :
    AccountView.nextCursor (b.slotPtr i) b.sPre = .ok (b.slotPtr (i + 1)) b.sPre :=
  b.validInput.nextCursor_at (by rw [specs, txAccSpecs_length]; exact hi)

theorem nextCursor_at_cpi (hCpi : VerifyCpiHandler) {i : Nat} (hi : i < metas.length) :
    AccountView.nextCursor (b.slotPtr i) (b.sPreCpi hCpi) = .ok (b.slotPtr (i + 1)) (b.sPreCpi hCpi) :=
  (b.validInputWithCpi hCpi).nextCursor_at (by rw [specs, txAccSpecs_length]; exact hi)

theorem nextCursor_chain_upto (n : Nat) (hn : n ≤ metas.length) :
    (∀ (i : Nat), i < n → AccountView.nextCursor (b.slotPtr i) b.sPre = .ok (b.slotPtr (i + 1)) b.sPre) ∧
    cursorAt ACC_MEM_LO n b.sPre = .ok (b.slotPtr n) b.sPre :=
  ⟨fun _ hi => b.nextCursor_at (Nat.lt_of_lt_of_le hi hn),
   b.validInput.cursorAt_valid n (by rw [specs, txAccSpecs_length]; exact hn)⟩

theorem nextCursor_chain_ok :
    (∀ (i : Nat), i < k → AccountView.nextCursor (b.slotPtr i) b.sPre = .ok (b.slotPtr (i + 1)) b.sPre) ∧
    cursorAt ACC_MEM_LO k b.sPre = .ok (b.slotPtr k) b.sPre :=
  b.nextCursor_chain_upto k b.hLen

theorem nextCursor_chain_upto_cpi (hCpi : VerifyCpiHandler) (n : Nat) (hn : n ≤ metas.length) :
    (∀ (i : Nat), i < n → AccountView.nextCursor (b.slotPtr i) (b.sPreCpi hCpi) =
      .ok (b.slotPtr (i + 1)) (b.sPreCpi hCpi)) ∧
    cursorAt ACC_MEM_LO n (b.sPreCpi hCpi) = .ok (b.slotPtr n) (b.sPreCpi hCpi) :=
  ⟨fun _ hi => b.nextCursor_at_cpi hCpi (Nat.lt_of_lt_of_le hi hn),
   (b.validInputWithCpi hCpi).cursorAt_valid n (by rw [specs, txAccSpecs_length]; exact hn)⟩

theorem nextCursor_chain_ok_cpi (hCpi : VerifyCpiHandler) :
    (∀ (i : Nat), i < k → AccountView.nextCursor (b.slotPtr i) (b.sPreCpi hCpi) =
      .ok (b.slotPtr (i + 1)) (b.sPreCpi hCpi)) ∧
    cursorAt ACC_MEM_LO k (b.sPreCpi hCpi) = .ok (b.slotPtr k) (b.sPreCpi hCpi) :=
  b.nextCursor_chain_upto_cpi hCpi k b.hLen

theorem bind_nextCursor {β : Type} {i : Nat} (hi : i < metas.length)
    (f : AccountView → SolanaM β) {res : β} {s' : SvmState}
    (h : (AccountView.nextCursor (b.slotPtr i) >>= f) b.sPre = .ok res s') :
    f (b.slotPtr (i + 1)) b.sPre = .ok res s' :=
  bind_nextCursor_at_ok b.validInput (k := i) (by rw [specs, txAccSpecs_length]; exact hi) f h

theorem bind_nextCursor_cpi {β : Type} (hCpi : VerifyCpiHandler) {i : Nat} (hi : i < metas.length)
    (f : AccountView → SolanaM β) {res : β} {s' : SvmState}
    (h : (AccountView.nextCursor (b.slotPtr i) >>= f) (b.sPreCpi hCpi) = .ok res s') :
    f (b.slotPtr (i + 1)) (b.sPreCpi hCpi) = .ok res s' :=
  bind_nextCursor_at_ok (b.validInputWithCpi hCpi) (k := i)
    (by rw [specs, txAccSpecs_length]; exact hi) f h

theorem skipAccounts_ok {n : Nat} (hn : n ≤ metas.length) :
    Input.skipAccounts (b.slotPtr n) (UInt64.ofNat (metas.length - n)) b.sPre =
      .ok (afterAccsPtr ACC_MEM_LO b.specs) b.sPre := by
  have hS := b.validInput.skipAccounts_valid n (by rw [specs, txAccSpecs_length]; exact hn)
  unfold specs at hS; rw [txAccSpecs_length] at hS; exact hS

/-! ### 3. Slot Geometry, Span Validity, & Pairwise Disjointness -/

theorem slot_info {i : Fin k} (hnd : b.nonDup i = true) :
    let p := b.slotPtr i.val
    let a := b.acct i
    ACC_MEM_LO.toNat ≤ p.toNat ∧
    p.toNat + 88 + a.data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 ∧
    b.sPre.mem p = ABI.nonDupMarker ∧
    readPubkey b.sPre (AccountView.keyPtr p) = b.key i ∧
    readPubkey b.sPre (AccountView.ownerPtr p) = a.owner ∧
    b.sPre.readU64 (p + ABI.accLamportsOffset) = a.lamports ∧
    b.sPre.readU64 (p + ABI.accDataLenOffset) = UInt64.ofNat a.data.size ∧
    (b.sPre.mem (p + ABI.accIsSignerOffset) ≠ 0 ↔ b.key i ∈ signers) ∧
    (b.sPre.mem (p + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable metas (b.key i) = true) ∧
    (∀ off : Nat, off < a.data.size →
      b.sPre.mem (AccountView.dataPtr p + UInt64.ofNat off) = byteArrayRead a.data off) :=
  serializeTx_slot_info c metas signers ix progId b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd)

theorem slot_spanValid {i : Fin k} (hnd : b.nonDup i = true) :
    SpanValid (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) ∧
    SpanValid (b.slotPtr i.val) (UInt64.ofNat (88 + (b.acct i).data.size)) := by
  have hI := b.slot_info hnd
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSzLt : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hPD : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hDSz : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSSz : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨by rw [hPD]; omega, by rw [hPD, hDSz]; omega⟩, ⟨by omega, by rw [hSSz]; omega⟩⟩

theorem slot_dataSpanValid_of_eq {i : Fin k} (hnd : b.nonDup i = true) {sz : UInt64}
    (hLen : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz) :
    SpanValid (b.dataPtr i.val) sz := by
  have hI := b.slot_info hnd
  have hSzLt : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hEq : sz.toNat = (b.acct i).data.size := by
    rw [← hLen, hI.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hv := (b.slot_spanValid hnd).1
  exact ⟨hv.1, by have := hv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; omega⟩

theorem key_ne {i j : Fin k} (hne : i ≠ j)
    (hndi : b.nonDup i = true) (hndj : b.nonDup j = true) : b.key i ≠ b.key j :=
  txAccSpecs_nonDup_key_ne c metas signers
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
    (fun h => hne (Fin.ext h)) (b.hNonDup i hndi) (b.hNonDup j hndj)

private theorem slot_disj_nat {i j : Fin k} (hne : i ≠ j)
    (hndi : b.nonDup i = true) (hndj : b.nonDup j = true) :
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.slotPtr j.val).toNat ∨
    (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      (b.slotPtr i.val).toNat :=
  serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
    (fun h => hne (Fin.ext h)) (b.hNonDup i hndi) (b.hNonDup j hndj)

theorem disj_data {i j : Fin k} (hne : i ≠ j)
    (hndi : b.nonDup i = true) (hndj : b.nonDup j = true) :
    spansDisjoint (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease)
                  (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease) := by
  have hi := b.slot_info hndi; have hj := b.slot_info hndj
  have hd := b.slot_disj_nat hne hndi hndj
  have hpi := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hpj := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hSzJ : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLenI : (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat := by
    rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hLenJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
    rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  unfold spansDisjoint dataPtr; rw [hpi, hpj, hLenI, hLenJ]
  rcases hd with h | h
  · left; omega
  · right; omega

theorem disj_hdr {i j : Fin k} (hne : i ≠ j)
    (hndi : b.nonDup i = true) (hndj : b.nonDup j = true) :
    spansDisjoint (b.slotPtr i.val) 88 (b.slotPtr j.val) 88 ∧
    spansDisjoint (b.slotPtr i.val) 88 (b.dataPtr j.val)
      (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease) := by
  have hi := b.slot_info hndi; have hj := b.slot_info hndj
  have hd := b.slot_disj_nat hne hndi hndj
  have hpj := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have hSzJ : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hLenJ : (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat =
      (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat := by
    rw [u64_add_toNat_noWrap, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have h88 : (88 : UInt64).toNat = 88 := rfl
  refine ⟨?_, ?_⟩
  · unfold spansDisjoint; rw [h88]
    rcases hd with h | h
    · left; omega
    · right; omega
  · unfold spansDisjoint dataPtr; rw [h88, hpj, hLenJ]
    rcases hd with h | h
    · left; omega
    · right; omega

theorem disj_stack {i : Fin k} (hnd : b.nonDup i = true) :
    STACK_MEM_HI.toNat < (b.slotPtr i.val).toNat ∧
    ∀ x, inSlotFull (b.slotPtr i.val) (b.acct i).data.size x → STACK_MEM_HI.toNat < x.toNat := by
  have hI := b.slot_info hnd
  have hSep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  exact ⟨by omega, fun x hx => by unfold inSlotFull inSpanNat at hx; omega⟩

theorem disj_progId {i : Fin k} (hnd : b.nonDup i = true) :
    (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤
      b.progIdPtr.toNat ∧
    b.progIdPtr.toNat + 32 < 2 ^ 64 :=
  serializeTx_nonDup_disj_progId c metas signers ix progId b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd)

/-! ### 4. Single-Call Account-Check Extractors -/

theorem unpack_requireWritable_meta_of_eq {i : Fin k} (hnd : b.nonDup i = true)
    {s s' : SvmState} {err : UInt64}
    (hAgree : s.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) =
      b.sPre.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset))
    (hReq : requireWritable (b.slotPtr i.val) err s = .ok () s') :
    metaIsWritable metas (b.key i) = true ∧ s' = s := by
  rcases (requireWritable_ok_iff _ err s s').mp hReq with ⟨hW, rfl⟩
  rw [hAgree] at hW
  exact ⟨(b.slot_info hnd).2.2.2.2.2.2.2.2.1.mp hW, rfl⟩

theorem unpack_requireWritable_meta {i : Fin k} (hnd : b.nonDup i = true)
    {s' : SvmState} {err : UInt64}
    (hReq : requireWritable (b.slotPtr i.val) err b.sPre = .ok () s') :
    metaIsWritable metas (b.key i) = true ∧ s' = b.sPre :=
  b.unpack_requireWritable_meta_of_eq hnd rfl hReq

theorem unpack_requireSigner_meta_of_eq {i : Fin k} (hnd : b.nonDup i = true)
    {s s' : SvmState} {err : UInt64}
    (hAgree : s.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset) =
      b.sPre.readU8 (b.slotPtr i.val + ABI.accIsSignerOffset))
    (hReq : requireSigner (b.slotPtr i.val) err s = .ok () s') :
    b.key i ∈ signers ∧ s' = s := by
  rcases (requireSigner_ok_iff _ err s s').mp hReq with ⟨hS, rfl⟩
  rw [hAgree] at hS
  exact ⟨(b.slot_info hnd).2.2.2.2.2.2.2.1.mp hS, rfl⟩

theorem unpack_requireSigner_meta {i : Fin k} (hnd : b.nonDup i = true)
    {s' : SvmState} {err : UInt64}
    (hReq : requireSigner (b.slotPtr i.val) err b.sPre = .ok () s') :
    b.key i ∈ signers ∧ s' = b.sPre :=
  b.unpack_requireSigner_meta_of_eq hnd rfl hReq

theorem unpack_owned_magic_slot_of_agree {i : Fin k} (hnd : b.nonDup i = true)
    {s : SvmState} {ownerId : Pubkey} {sz : UInt64} {magic : UInt32}
    (hLenGe4 : 4 ≤ sz.toNat)
    (hAgree : ∀ x : UInt64, inSpanNat (b.slotPtr i.val) 92 x → s.mem x = b.sPre.mem x)
    (hOwn : accOwner s (b.slotPtr i.val) = ownerId)
    (hLen : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
    (hMag : s.readU32 (b.dataPtr i.val) = magic) :
    ∃ a : ChainAcct, c.accts (b.key i) = some a ∧
      a.owner = ownerId ∧ a.data.size = sz.toNat ∧ byteArrayReadU32 a.data 0 = magic ∧
      SpanValid (b.dataPtr i.val) sz := by
  have ⟨a, hGet, hO, hSz, hM⟩ := checkOwnedExactMagic_chain_facts_of_mem_eq b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd) hLenGe4 hAgree hOwn hLen hMag
  have hLenPre : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz := by
    have hI := b.slot_info hnd
    have h80 : (b.slotPtr i.val + ABI.accDataLenOffset).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← readU64_eq_of_memEqRange (s1 := s) (s2 := b.sPre) (by rw [h80]; omega)
      (fun x hx => hAgree x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hLen
  exact ⟨a, hGet, hO, hSz, hM, b.slot_dataSpanValid_of_eq hnd hLenPre⟩

theorem unpack_owned_magic_slot {i : Fin k} (hnd : b.nonDup i = true)
    {ownerId : Pubkey} {sz : UInt64} {magic : UInt32} (hLenGe4 : 4 ≤ sz.toNat)
    (hOwn : accOwner b.sPre (b.slotPtr i.val) = ownerId)
    (hLen : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
    (hMag : b.sPre.readU32 (b.dataPtr i.val) = magic) :
    ∃ a : ChainAcct, c.accts (b.key i) = some a ∧
      a.owner = ownerId ∧ a.data.size = sz.toNat ∧ byteArrayReadU32 a.data 0 = magic ∧
      SpanValid (b.dataPtr i.val) sz :=
  b.unpack_owned_magic_slot_of_agree hnd hLenGe4 (fun _ _ => rfl) hOwn hLen hMag

/-! ### 5. `commitTx` Untouched-Account & Dirty-Slot Readback Bridge -/

def inDirtySlots (dirty : List Nat) (x : UInt64) : Prop :=
  ∃ i : Fin k, i.val ∈ dirty ∧ b.nonDup i = true ∧
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x

def inDirtyDataSlots (dirty : List Nat) (x : UInt64) : Prop :=
  ∃ i : Fin k, i.val ∈ dirty ∧ b.nonDup i = true ∧
    inSpanNat (b.dataPtr i.val) ((b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) x

theorem inDirtyDataSlots_sub_inDirtySlots {dirty : List Nat} {x : UInt64}
    (hx : b.inDirtyDataSlots dirty x) : b.inDirtySlots dirty x := by
  rcases hx with ⟨i, hMem, hnd, hIn⟩
  have hI := b.slot_info hnd
  have hPD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  refine ⟨i, hMem, hnd, ?_⟩
  unfold inSlotFull inSpanNat; unfold dataPtr inSpanNat at hIn; rw [hPD] at hIn; omega

theorem commitTx_untouched_of_memStackOr
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
    (hFrame : MemStackOr s0 sPost (b.inDirtySlots dirty)) {key : Pubkey}
    (hNotDirty : ∀ i : Fin k, b.nonDup i = true → b.key i = key → i.val ∉ dirty)
    (hNotNewWritable : c.accts key = none → metaIsWritable metas key = false) :
    (commitTx c metas signers sPost).accts key = c.accts key := by
  have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  cases hC : c.accts key with
  | none => rw [commitTx_readOnly_eq c metas signers sPost (hNotNewWritable hC), hC]
  | some oldAcct =>
    rw [commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost key oldAcct b.hB hC]
    intro j hj hkj hnd _ x hx
    have hI := serializeTx_slot_info c metas signers ix progId b.hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by unfold Chain.acctOrEmpty; rw [hkj, hC]
    have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; rw [hOr] at hI; omega)
    have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
      rw [hOr]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [h40] at hx; omega
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := by
      unfold inSlotFull inSpanNat at hInJ; omega
    change sPost.mem x = b.sPre.mem x
    rw [← hs0]; apply hFrame x
    rintro (hSt | ⟨i, hiMem, hiNd, hiIn⟩)
    · exact hNotSt hSt
    · by_cases hEq : i.val = j
      · have hKeyEq : b.key i = key := by unfold TxSlotBundle.key TxSlotBundle.accMeta; simp only [hEq, hkj]
        exact hNotDirty i hiNd hKeyEq hiMem
      · exact inSlotFull_disjoint_of_ne c metas signers ix progId b.hB
          (Nat.lt_of_lt_of_le i.isLt b.hLen) hj hEq (b.hNonDup i hiNd) hnd hInJ hiIn

theorem commitTx_dirty_readback
    (sPost : SvmState) {i : Fin k} (hnd : b.nonDup i = true)
    {oldAcct : ChainAcct} (hOld : c.accts (b.key i) = some oldAcct)
    (hWrt : metaIsWritable metas (b.key i) = true)
    (hOwnUnch : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + 40) 32 x → sPost.mem x = b.sPre.mem x)
    (hLenUnch : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + 80) 8 x → sPost.mem x = b.sPre.mem x) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      (∀ off : Nat, off < oldAcct.data.size → byteArrayRead a'.data off = sPost.mem (b.dataPtr i.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 2 ≤ oldAcct.data.size → byteArrayReadU16 a'.data off = sPost.readU16 (b.dataPtr i.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 4 ≤ oldAcct.data.size → byteArrayReadU32 a'.data off = sPost.readU32 (b.dataPtr i.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 8 ≤ oldAcct.data.size → byteArrayReadU64 a'.data off = sPost.readU64 (b.dataPtr i.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 32 ≤ oldAcct.data.size → byteArrayReadPubkey a'.data off = readPubkey sPost (b.dataPtr i.val + UInt64.ofNat off)) :=
  commitTx_writable_slot_read c metas signers ix progId sPost (b.key i) oldAcct b.hB hOld
    i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i hnd) hWrt hOwnUnch hLenUnch

theorem commitTx_dirty_readback_of_dataWrites
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
    (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
    {i : Fin k} (hnd : b.nonDup i = true)
    {oldAcct : ChainAcct} (hOld : c.accts (b.key i) = some oldAcct)
    (hWrt : metaIsWritable metas (b.key i) = true) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      (∀ off : Nat, off < oldAcct.data.size → byteArrayRead a'.data off = sPost.mem (b.dataPtr i.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 2 ≤ oldAcct.data.size → byteArrayReadU16 a'.data off = sPost.readU16 (b.dataPtr i.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 4 ≤ oldAcct.data.size → byteArrayReadU32 a'.data off = sPost.readU32 (b.dataPtr i.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 8 ≤ oldAcct.data.size → byteArrayReadU64 a'.data off = sPost.readU64 (b.dataPtr i.val + UInt64.ofNat off)) ∧
      (∀ off : Nat, off + 32 ≤ oldAcct.data.size → byteArrayReadPubkey a'.data off = readPubkey sPost (b.dataPtr i.val + UInt64.ofNat off)) := by
  have hI := b.slot_info hnd
  have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h40 : (b.slotPtr i.val + 40).toNat = (b.slotPtr i.val).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 :=
    u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
  have hHdrNotDirty : ∀ x : UInt64,
      (b.slotPtr i.val).toNat + 40 ≤ x.toNat → x.toNat < (b.slotPtr i.val).toNat + 88 →
      sPost.mem x = b.sPre.mem x := by
    intro x hx1 hx2; rw [← hs0]; apply hFrame x
    rintro (hSt | ⟨j, _, hjNd, hjIn⟩)
    · omega
    · have hJ := b.slot_info hjNd
      have hPD := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
      unfold dataPtr at hjIn; unfold inSpanNat at hjIn; rw [hPD] at hjIn
      by_cases hEq : j = i
      · subst hEq; omega
      · have hd := b.slot_disj_nat hEq hjNd hnd; rcases hd with h | h <;> omega
  exact b.commitTx_dirty_readback sPost hnd hOld hWrt
    (fun x hx => hHdrNotDirty x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; omega))
    (fun x hx => hHdrNotDirty x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; omega))

end Core

end TxSlotBundle

end LeanSVM.Verify

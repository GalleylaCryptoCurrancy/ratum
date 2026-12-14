import LeanSVM.Verify.ExecAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.Hygiene

/-! Constructive transaction bounds, serialized input readback, and successful Agave traces. -/

namespace LeanSVM.Verify.TxBuilderAuto

open ExecAuto FrameAuto MathSpecs TxCommitFrame

/-- Build metas in slot order from keys and writable flags. Signers are supplied separately. -/
def mkMetas (slots : List (Pubkey × Bool)) : List TxAccMeta :=
  slots.map fun (key, writable) => ⟨key, writable⟩

@[simp] theorem mkMetas_length (slots : List (Pubkey × Bool)) :
    (mkMetas slots).length = slots.length := by simp [mkMetas]

@[simp] theorem mkMetas_keys (slots : List (Pubkey × Bool)) :
    (mkMetas slots).map TxAccMeta.key = slots.map Prod.fst := by
  simp [mkMetas, List.map_map, Function.comp_def]

theorem mkMetas_nodup {slots : List (Pubkey × Bool)} (h : (slots.map Prod.fst).Nodup) :
    ((mkMetas slots).map TxAccMeta.key).Nodup := by simpa using h

section Transaction

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {n : Nat}

private theorem totalBytes_le (seen : List Pubkey) (slots : List TxAccMeta)
    (hData : ∀ m ∈ slots, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    totalAccsBytes (txAccSpecsAux c metas signers seen slots) ≤
      slots.length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) := by
  induction slots generalizing seen with
  | nil => simp [txAccSpecsAux, totalAccsBytes, accOffsetNat]
  | cons m rest ih =>
    have hRest := ih (m.key :: seen) fun m' hm' => hData m' (List.mem_cons_of_mem _ hm')
    have hSize := hData m List.mem_cons_self
    have hLimit : MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by decide
    have hPad : 8 ≤ MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat := by decide
    have hNat : (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat = (c.acctOrEmpty m.key).data.size :=
      Nat.mod_eq_of_lt (by omega)
    have hStride := (accStride_bounds (UInt64.ofNat (c.acctOrEmpty m.key).data.size)
      (by rw [hNat]; omega)).2
    rw [hNat] at hStride
    unfold txAccSpecsAux
    dsimp only
    cases findKeyIdx m.key seen.reverse with
    | some _ =>
      change 8 + totalAccsBytes (txAccSpecsAux c metas signers (m.key :: seen) rest) ≤
        (rest.length + 1) * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | none =>
      change ((UInt64.ofNat (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd) &&&
        ABI.align8Mask).toNat + totalAccsBytes (txAccSpecsAux c metas signers (m.key :: seen) rest) ≤
        (rest.length + 1) * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat)
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Build serialization bounds using data-size bounds only for the accounts named in the metas.
    Absent accounts use the same empty-account default as serialization. -/
theorem agaveTxBounds_of_slot_sizes (hCount : metas.length ≤ MAX_TX_ACCOUNTS)
    (hIx : ix.size ≤ PACKET_DATA_SIZE)
    (hData : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    AgaveTxBounds c metas signers ix := by
  have hLimit : MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by decide
  refine ⟨hCount, fun m hm => Nat.lt_of_le_of_lt (Nat.add_le_add_right (hData m hm) _) hLimit, ?_⟩
  have hTotal : totalAccsBytes (txAccSpecs c metas signers) ≤
      MAX_TX_ACCOUNTS * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) :=
    Nat.le_trans (totalBytes_le (metas := metas) (signers := signers) [] metas hData)
      (Nat.mul_le_mul_right _ hCount)
  have hMax : ACC_MEM_LO.toNat + 8 +
      MAX_TX_ACCOUNTS * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) +
      8 + PACKET_DATA_SIZE + 32 < 2 ^ 64 := by decide
  omega

/-- Build the full bundle and certify that each serialized slot is a full account entry. -/
def mkBundle (hKeys : (metas.map TxAccMeta.key).Nodup)
    (hCount : metas.length ≤ MAX_TX_ACCOUNTS) (hIx : ix.size ≤ PACKET_DATA_SIZE)
    (hData : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    TxSlotBundle c metas signers ix pid metas.length :=
  AgaveConstructiveStep.ofBounds (agaveTxBounds_of_slot_sizes hCount hIx hData) hKeys

variable (b : TxSlotBundle c metas signers ix pid n)

/-- The exact instruction slice after every transaction slot, including any unparsed suffix. -/
def ixSlice : ByteSlice :=
  ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩

private theorem specCount (h : n' ≤ metas.length) : n' ≤ b.specs.length := by
  simpa only [TxSlotBundle.specs, txAccSpecs_length] using h

theorem parseIxOnly_ok :
    Input.parseIxOnly ACC_MEM_LO b.sPre =
      .ok (UInt64.ofNat metas.length, b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre := by
  simpa only [ixSlice, TxSlotBundle.slotPtr, TxSlotBundle.progIdPtr, TxSlotBundle.specs, txAccSpecs_length]
    using b.validInput.parseIxOnly_valid

theorem parse1_ok (h : 1 ≤ metas.length) :
    Input.parse1 ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre :=
  b.validInput.parse1_valid (specCount b h)

theorem parse2_ok (h : 2 ≤ metas.length) :
    Input.parse2 ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, ixSlice b, b.progIdPtr) b.sPre :=
  b.validInput.parse2_valid (specCount b h)

theorem parse3_ok (h : 3 ≤ metas.length) :
    Input.parse3 ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, ixSlice b, b.progIdPtr) b.sPre :=
  b.validInput.parse3_valid (specCount b h)

theorem parse4_ok (h : 4 ≤ metas.length) :
    Input.parse4 ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, ixSlice b, b.progIdPtr) b.sPre :=
  b.validInput.parse4_valid (specCount b h)

theorem parse5_ok (h : 5 ≤ metas.length) :
    Input.parse5 ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, ixSlice b, b.progIdPtr) b.sPre :=
  b.validInput.parse5_valid (specCount b h)

theorem parse6_ok (h : 6 ≤ metas.length) :
    Input.parse6 ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
        ixSlice b, b.progIdPtr) b.sPre :=
  b.validInput.parse6_valid (specCount b h)

theorem parse7_ok (h : 7 ≤ metas.length) :
    Input.parse7 ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ixSlice b, b.progIdPtr) b.sPre :=
  b.validInput.parse7_valid (specCount b h)

theorem parse8_ok (h : 8 ≤ metas.length) :
    Input.parse8 ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 7,
        ixSlice b, b.progIdPtr) b.sPre :=
  b.validInput.parse8_valid (specCount b h)

/-- Each prefix cursor step succeeds, and walking the whole prefix reaches its exact end pointer. -/
theorem nextCursor_chain_ok :
    (∀ i < n, AccountView.nextCursor (b.slotPtr i) b.sPre = .ok (b.slotPtr (i + 1)) b.sPre) ∧
    cursorAt ACC_MEM_LO n b.sPre = .ok (b.slotPtr n) b.sPre :=
  b.nextCursor_chain_ok

/-- Readbacks through the same header accessors used by program handlers. -/
structure SlotHeader (i : Fin n) : Prop where
  key : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = b.key i
  owner : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr i.val)) = (b.acct i).owner
  lamports : AccountView.lamports (b.slotPtr i.val) b.sPre = .ok (b.acct i).lamports b.sPre
  dataLen : AccountView.dataLen (b.slotPtr i.val) b.sPre = .ok (UInt64.ofNat (b.acct i).data.size) b.sPre
  isSigner : AccountView.isSigner (b.slotPtr i.val) b.sPre = .ok (signers.contains (b.key i)) b.sPre
  isWritable : AccountView.isWritable (b.slotPtr i.val) b.sPre = .ok (metaIsWritable metas (b.key i)) b.sPre

theorem slotHeader {i : Fin n} (hNonDup : b.nonDup i = true) : SlotHeader b i := by
  obtain ⟨_, _, _, hKey, hOwner, hLam, hLen, hSigner, hWritable, _⟩ := b.slot_info hNonDup
  refine ⟨hKey, hOwner, ?_, ?_, ?_, ?_⟩
  · exact (rawLoadU64_ok_iff ..).2 ⟨hLam.symm, rfl⟩
  · exact (rawLoadU64_ok_iff ..).2 ⟨hLen.symm, rfl⟩
  · change SvmStep.ok (_ != (0 : UInt8)) b.sPre = _
    congr 1
    apply Bool.eq_iff_iff.mpr
    simpa only [SvmState.readU8, bne_iff_ne, List.contains_iff_mem] using hSigner
  · change SvmStep.ok (_ != (0 : UInt8)) b.sPre = _
    congr 1
    apply Bool.eq_iff_iff.mpr
    simpa only [SvmState.readU8, bne_iff_ne] using hWritable

/-- Read a codec at the start of a full account slot, including the default account when it fits. -/
theorem readStruct {i : Fin n} (hNonDup : b.nonDup i = true)
    {α : Type} (codec : TypedStructCodec α) (hFit : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.read b.sPre (b.dataPtr i.val) = codec.readBytes (b.acct i).data := by
  have hSpan := (b.slot_spanValid hNonDup).1
  have hSize := b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  change (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 at hSize
  have hLen : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size :=
    Nat.mod_eq_of_lt (by omega)
  have hEnd := hSpan.2
  rw [hLen] at hEnd
  apply Eq.symm
  apply codec.readBytes_eq ⟨hSpan.1, by omega⟩
  intro off hOff
  obtain ⟨_, _, _, _, _, _, _, _, _, hData⟩ := b.slot_info hNonDup
  exact (hData off (by omega)).symm

theorem readIxByte (off : Nat) (hFit : off < ix.size) :
    b.sPre.readU8 ((ixSlice b).ptr + UInt64.ofNat off) = byteArrayRead ix off :=
  ChainLiveness.serializeTx_ix_readU8 c metas signers ix pid b.hB off hFit

theorem readIxWord (off : UInt64) (hFit : off.toNat + 8 ≤ ix.size) :
    b.sPre.readU64 ((ixSlice b).ptr + off) = byteArrayReadU64 ix off.toNat := by
  have hBound : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have hLen : (ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by omega)
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl b.specs.length)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPtr : (ixSlice b).ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hStack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  apply Eq.symm
  apply rb_u64_of_mem (sz := (ixSlice b).len) (hv := ⟨by omega, by omega⟩) (hFit := by omega)
  intro k hk
  exact (readIxByte b k (by omega)).symm

theorem serializeTx_stackRoom (hNeed : need ≤ STACK_MEM_HI.toNat) :
    StackRoom (serializeTx c metas signers ix pid) need :=
  ⟨hNeed, Nat.le_refl _⟩

theorem stackRoom (hNeed : need ≤ STACK_MEM_HI.toNat) : StackRoom b.sPre need :=
  serializeTx_stackRoom hNeed

end Transaction

section AgaveTrace

variable {c cStart cEnd : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {n : Nat} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}
  {dirty : List (Fin n)} {Post : Unit → SvmState → Prop}

local notation "Step" => ProgramAgaveStep pid prog isOffCurve isProgPda
  allowedSigners allowedInboundPdas matcherIxGuard
local notation "Trace" => ProgramAgaveTrace pid prog isOffCurve isProgPda
  allowedSigners allowedInboundPdas matcherIxGuard

/-- Commit the actual successful run as a target transaction and retain its postcondition. -/
theorem agaveStep_of_execOk (b : TxSlotBundle c metas signers ix pid n)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (hExec : ExecOk (prog ACC_MEM_LO) b.sPre Post) :
    ∃ sPost, Step c (commitTx c metas signers sPost) signers ∧ Post () sPost := by
  obtain ⟨⟨⟩, sPost, hRun, hPost⟩ := hExec
  exact ⟨sPost, AgaveConstructiveStep.target_of_ok b hSign hRun, hPost⟩

/-- Commit a data-only framed execution, retaining its postcondition and exact account readbacks. -/
theorem agaveStep_of_execFramed (b : TxSlotBundle c metas signers ix pid n)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (hExec : ExecFramed (prog ACC_MEM_LO) b.sPre (dirtyData b dirty) Post)
    (hw : ∀ i ∈ dirty, WritableSlot b i) (hCover : CommitCoverage b dirty) :
    ∃ sPost, Step c (commitTx c metas signers sPost) signers ∧ Post () sPost ∧
      CleanAccounts b dirty sPost ∧ ∀ i ∈ dirty, SlotReadback b sPost i := by
  obtain ⟨⟨⟩, sPost, hRun, hFrame, _, hPost⟩ := hExec
  exact ⟨sPost, AgaveConstructiveStep.target_of_ok b hSign hRun, hPost, lift_data_commit rfl hFrame hw hCover⟩

theorem agaveTrace_snoc (hTrace : Trace cStart c) (hStep : Step c cEnd signers) :
    Trace cStart cEnd :=
  hTrace.step hStep

/-- Extend a trace and expose the committed state for the next transaction's bundle. -/
theorem agaveTrace_snoc_execFramed (b : TxSlotBundle c metas signers ix pid n)
    (hTrace : Trace cStart c) (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (hExec : ExecFramed (prog ACC_MEM_LO) b.sPre (dirtyData b dirty) Post)
    (hw : ∀ i ∈ dirty, WritableSlot b i) (hCover : CommitCoverage b dirty) :
    ∃ sPost, Trace cStart (commitTx c metas signers sPost) ∧ Post () sPost ∧
      CleanAccounts b dirty sPost ∧ ∀ i ∈ dirty, SlotReadback b sPost i := by
  obtain ⟨sPost, hStep, hFacts⟩ := agaveStep_of_execFramed b hSign hExec hw hCover
  exact ⟨sPost, agaveTrace_snoc hTrace hStep, hFacts⟩

/-- Prove the rest of a trace from the actual commit and readbacks of its first transaction. -/
theorem agaveTrace_cons_execFramed (b : TxSlotBundle c metas signers ix pid n)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (hExec : ExecFramed (prog ACC_MEM_LO) b.sPre (dirtyData b dirty) Post)
    (hw : ∀ i ∈ dirty, WritableSlot b i) (hCover : CommitCoverage b dirty)
    (next : ∀ sPost, Post () sPost → CleanAccounts b dirty sPost →
      (∀ i ∈ dirty, SlotReadback b sPost i) → Trace (commitTx c metas signers sPost) cEnd) :
    Trace c cEnd := by
  obtain ⟨sPost, hStep, hPost, hClean, hReadback⟩ := agaveStep_of_execFramed b hSign hExec hw hCover
  exact (ProgramAgaveTrace.single hStep).trans (next sPost hPost hClean hReadback)

end AgaveTrace

section InstructionBytes

/-- The total single-byte reader, with the same zero default as `byteArrayRead`. -/
abbrev byteArrayReadU8 := byteArrayRead

/-- A one-byte instruction tag. -/
def mkIx1 (tag : UInt8) : ByteArray := ⟨#[tag]⟩

/-- A tag followed by one byte. -/
def mkIxU8 (tag arg : UInt8) : ByteArray := ⟨#[tag, arg]⟩

private def leWord (v : UInt64) : ByteArray := readByteArray (SvmState.empty.writeU64 0 v) 0 8

/-- A tag followed by a little-endian word. -/
def mkIxU8U64 (tag : UInt8) (arg : UInt64) : ByteArray := mkIx1 tag ++ leWord arg

/-- A tag followed by two little-endian words in argument order. -/
def mkIxU8U64U64 (tag : UInt8) (first second : UInt64) : ByteArray :=
  mkIxU8U64 tag first ++ leWord second

@[simp] theorem mkIx1_size (tag : UInt8) : (mkIx1 tag).size = 1 := rfl
@[simp] theorem mkIxU8_size (tag arg : UInt8) : (mkIxU8 tag arg).size = 2 := rfl
@[simp] theorem mkIxU8U64_size (tag : UInt8) (arg : UInt64) : (mkIxU8U64 tag arg).size = 9 := by
  simp [mkIxU8U64, ByteArray.size_append, show (leWord arg).size = 8 from rfl]

@[simp] theorem mkIxU8U64U64_size (tag : UInt8) (first second : UInt64) :
    (mkIxU8U64U64 tag first second).size = 17 := by
  simp [mkIxU8U64U64, ByteArray.size_append, show (leWord second).size = 8 from rfl]

@[simp] theorem mkIx1_tag (tag : UInt8) : byteArrayReadU8 (mkIx1 tag) 0 = tag := rfl
@[simp] theorem mkIxU8_tag (tag arg : UInt8) : byteArrayReadU8 (mkIxU8 tag arg) 0 = tag := rfl
@[simp] theorem mkIxU8_arg (tag arg : UInt8) : byteArrayReadU8 (mkIxU8 tag arg) 1 = arg := rfl

private theorem readByte_append_left (a b : ByteArray) {i : Nat} (h : i < a.size) :
    byteArrayRead (a ++ b) i = byteArrayRead a i := by
  have hIn : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [byteArrayRead, hIn, h, ↓reduceDIte, ByteArray.getElem_append_left h]

private theorem readByte_append_right (a b : ByteArray) {i : Nat} (h : i < b.size) :
    byteArrayRead (a ++ b) (a.size + i) = byteArrayRead b i := by
  have hIn : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [byteArrayRead, hIn, h, ↓reduceDIte, ByteArray.getElem_append_right (Nat.le_add_right a.size i),
    Nat.add_sub_cancel_left]

private theorem readWord_congr {a b : ByteArray} {i j : Nat}
    (h : ∀ k < 8, byteArrayRead a (i + k) = byteArrayRead b (j + k)) :
    byteArrayReadU64 a i = byteArrayReadU64 b j := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [byteArrayReadU64, byteArrayReadU32, Nat.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem readWord_leWord (v : UInt64) : byteArrayReadU64 (leWord v) 0 = v :=
  (byteArrayReadU64_readByteArray _ 0 8 0 (by decide) (by decide)).trans (SvmState.readU64_writeU64_same _ 0 v)

private theorem readWord_append_leWord (pre : ByteArray) (v : UInt64) :
    byteArrayReadU64 (pre ++ leWord v) pre.size = v :=
  (readWord_congr (i := pre.size) (j := 0) fun _ hk => by
    simpa only [Nat.zero_add] using readByte_append_right pre (leWord v) hk).trans
    (readWord_leWord v)

@[simp] theorem mkIxU8U64_tag (tag : UInt8) (arg : UInt64) : byteArrayReadU8 (mkIxU8U64 tag arg) 0 = tag :=
  (readByte_append_left (mkIx1 tag) (leWord arg) (by simp)).trans (mkIx1_tag tag)

@[simp] theorem mkIxU8U64_arg (tag : UInt8) (arg : UInt64) : byteArrayReadU64 (mkIxU8U64 tag arg) 1 = arg :=
  readWord_append_leWord (mkIx1 tag) arg

@[simp] theorem mkIxU8U64U64_tag (tag : UInt8) (first second : UInt64) :
    byteArrayReadU8 (mkIxU8U64U64 tag first second) 0 = tag :=
  (readByte_append_left (mkIxU8U64 tag first) (leWord second) (by simp)).trans (mkIxU8U64_tag tag first)

@[simp] theorem mkIxU8U64U64_first (tag : UInt8) (first second : UInt64) :
    byteArrayReadU64 (mkIxU8U64U64 tag first second) 1 = first := by
  refine (readWord_congr (a := mkIxU8U64U64 tag first second) (b := mkIxU8U64 tag first)
    (i := 1) (j := 1) ?_).trans (mkIxU8U64_arg tag first)
  intro k hk
  exact readByte_append_left (mkIxU8U64 tag first) (leWord second) (by rw [mkIxU8U64_size]; omega)

@[simp] theorem mkIxU8U64U64_second (tag : UInt8) (first second : UInt64) :
    byteArrayReadU64 (mkIxU8U64U64 tag first second) 9 = second := by
  simpa only [mkIxU8U64U64, mkIxU8U64_size] using readWord_append_leWord (mkIxU8U64 tag first) second

end InstructionBytes

section AccountBytes

/-- Construct an account from an already encoded data buffer. -/
def mkChainAcct (key owner : Pubkey) (lamports : UInt64) (data : ByteArray) (executable : Bool := false) :
    ChainAcct :=
  ⟨key, owner, lamports, data, executable⟩

/-- Insert or replace an account under its own key, preserving chain metadata and other lookups. -/
def putChainAcct (c : Chain) (acct : ChainAcct) : Chain :=
  { c with
    accts := fun key => if key = acct.key then some acct else c.accts key
    keysConsistent := by
      intro key found h
      split at h
      · next hKey => cases h; exact hKey.symm
      · exact c.keysConsistent key found h }

@[simp] theorem putChainAcct_lookup (c : Chain) (acct : ChainAcct) :
    (putChainAcct c acct).accts acct.key = some acct := by simp [putChainAcct]

theorem putChainAcct_lookup_of_ne (c : Chain) (acct : ChainAcct) {key : Pubkey} (h : key ≠ acct.key) :
    (putChainAcct c acct).accts key = c.accts key := by simp [putChainAcct, h]

@[simp] theorem putChainAcct_acctOrEmpty (c : Chain) (acct : ChainAcct) :
    (putChainAcct c acct).acctOrEmpty acct.key = acct := by
  simp [Chain.acctOrEmpty]

/-- Copy the struct-sized prefix from memory. Preserve any existing suffix and extend a short buffer. -/
def setStructBytes {α : Type} (acct : ChainAcct) (codec : TypedStructCodec α) (s : SvmState) (base : Ptr) :
    ChainAcct :=
  { acct with data := ⟨Array.ofFn (n := max acct.data.size codec.size.toNat) fun i =>
      if i.val < codec.size.toNat then s.mem (base + UInt64.ofNat i.val) else byteArrayRead acct.data i.val⟩ }

@[simp] theorem setStructBytes_size {α : Type} (acct : ChainAcct) (codec : TypedStructCodec α)
    (s : SvmState) (base : Ptr) :
    (setStructBytes acct codec s base).data.size = max acct.data.size codec.size.toNat := by
  exact Array.size_ofFn

theorem setStructBytes_readByte {α : Type} (acct : ChainAcct) (codec : TypedStructCodec α)
    (s : SvmState) (base : Ptr) (i : Nat) (hi : i < max acct.data.size codec.size.toNat) :
    byteArrayRead (setStructBytes acct codec s base).data i =
      if i < codec.size.toNat then s.mem (base + UInt64.ofNat i) else byteArrayRead acct.data i := by
  unfold byteArrayRead at ⊢
  simp only [setStructBytes_size, hi, ↓reduceDIte]
  change (Array.ofFn (n := max acct.data.size codec.size.toNat) fun j =>
      if j.val < codec.size.toNat then s.mem (base + UInt64.ofNat j.val)
      else byteArrayRead acct.data j.val)[i]'(by rwa [Array.size_ofFn]) = _
  simp only [Array.getElem_ofFn, byteArrayRead]

theorem setStructBytes_readStruct {α : Type} (acct : ChainAcct) (codec : TypedStructCodec α)
    {s : SvmState} {base : Ptr} (hSpan : SpanValid base codec.size) :
    codec.readBytes (setStructBytes acct codec s base).data = codec.read s base := by
  apply codec.readBytes_eq hSpan
  intro i hi
  rw [setStructBytes_readByte acct codec s base i (Nat.lt_of_lt_of_le hi (Nat.le_max_right ..)), ite_eq_left hi]

/-- Construct an account whose data is exactly the codec-sized copy of a struct in memory. -/
def mkStructChainAcct {α : Type} (key owner : Pubkey) (lamports : UInt64)
    (codec : TypedStructCodec α) (s : SvmState) (base : Ptr) (executable : Bool := false) : ChainAcct :=
  mkChainAcct key owner lamports (readByteArray s base codec.size.toNat) executable

theorem mkStructChainAcct_readStruct {α : Type} (key owner : Pubkey) (lamports : UInt64)
    (codec : TypedStructCodec α) {s : SvmState} {base : Ptr} (hSpan : SpanValid base codec.size)
    (executable : Bool := false) :
    codec.readBytes (mkStructChainAcct key owner lamports codec s base executable).data = codec.read s base :=
  codec.readBytes_eq hSpan fun i hi => byteArrayRead_readByteArray s base codec.size.toNat i hi

end AccountBytes

section SelfTests

private def counterKey : Pubkey := ⟨1, 0, 0, 0⟩
private def counterPid : Pubkey := ⟨2, 0, 0, 0⟩
private def counterMetas : List TxAccMeta := mkMetas [(counterKey, true)]
private def counterSigners : List Pubkey := [counterKey]
private def counterSlot : Fin counterMetas.length := ⟨0, by decide⟩

private def counterGenesis : Chain :=
  putChainAcct { accts := fun _ => none } (mkChainAcct counterKey counterPid 1 (mkIx1 0))

private def counterEntry (input : Ptr) : SolanaM Unit := do
  let (acc, slice, _) ← Input.parse1 input
  let signed ← AccountView.isSigner acc
  SolanaM.require signed Err.missingRequiredSignature
  let delta ← rawLoadU8 slice.ptr
  let current ← rawLoadU8 (AccountView.dataPtr acc)
  rawStoreU8 (AccountView.dataPtr acc) (current + delta)

private abbrev CounterTrace :=
  ProgramAgaveTrace counterPid counterEntry (fun _ => False) (fun _ => False)
    (· = counterKey) (fun _ => False) (fun _ => True)

private def counterBundle (c : Chain) (delta : UInt8) (hSize : (c.acctOrEmpty counterKey).data.size = 1) :
    TxSlotBundle c counterMetas counterSigners (mkIx1 delta) counterPid counterMetas.length :=
  mkBundle (mkMetas_nodup (by simp)) (by decide) (by simp; decide) fun m hm => by
    change m ∈ [⟨counterKey, true⟩] at hm
    obtain rfl := List.mem_singleton.mp hm
    change (c.acctOrEmpty counterKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH
    rw [hSize]
    decide

private theorem counterExec {c : Chain} (delta old : UInt8)
    (hSize : (c.acctOrEmpty counterKey).data.size = 1)
    (hOld : byteArrayRead (c.acctOrEmpty counterKey).data 0 = old) :
    let b := counterBundle c delta hSize
    ExecFramed (counterEntry ACC_MEM_LO) b.sPre (dirtyData b [counterSlot])
      (fun _ s => s.readU8 (b.dataPtr 0) = old + delta) := by
  intro b
  have hParse := parse1_ok b (by decide)
  have hSigner : AccountView.isSigner (b.slotPtr 0) b.sPre = .ok true b.sPre :=
    (slotHeader b (i := counterSlot) rfl).isSigner
  have hDelta : b.sPre.readU8 (ixSlice b).ptr = delta := by
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using
      (readIxByte b 0 (by simp)).trans (mkIx1_tag delta)
  have hCurrent : b.sPre.readU8 (b.dataPtr 0) = old := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hData⟩ := b.slot_info (i := counterSlot) rfl
    have hByte := hData 0 (by change 0 < (c.acctOrEmpty counterKey).data.size; omega)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hByte
    exact hByte.trans hOld
  unfold counterEntry
  refine ExecFramed.bind (ExecFramed.of_eq
    (P := fun a s => a = (b.slotPtr 0, ixSlice b, b.progIdPtr) ∧ s = b.sPre)
    hParse (MemStackOr.refl _ _) rfl ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine ExecFramed.bind (ExecFramed.of_eq (P := fun signed s => signed = true ∧ s = b.sPre)
    hSigner (MemStackOr.refl _ _) rfl ⟨rfl, rfl⟩) ?_
  rintro _ _ ⟨rfl, rfl⟩
  apply ExecFramed.bind (ExecFramed.require rfl (P := fun _ s => s = b.sPre) rfl)
  rintro _ _ rfl
  refine ExecFramed.bind ((exec_rawLoadU8 (ixSlice b).ptr b.sPre).weaken (fun _ => False.elim)) ?_
  rintro val sNext ⟨hVal, hState⟩
  rw [hVal, hDelta, hState]
  refine ExecFramed.bind ((exec_rawLoadU8 (b.dataPtr 0) b.sPre).weaken (fun _ => False.elim)) ?_
  rintro current sNext ⟨hVal, hState⟩
  rw [hVal, hCurrent, hState]
  refine ((exec_rawStoreU8 (b.dataPtr 0) (old + delta) b.sPre).weaken ?_).mono fun _ _ h => h.2
  intro x hx
  apply in_dirtyData (b := b) (i := counterSlot) (off := 0) (size := 1) (by simp) rfl
  · change 1 ≤ (c.acctOrEmpty counterKey).data.size
    exact Nat.le_of_eq hSize.symm
  · change inSpan (b.dataPtr 0 + 0) 1 x
    simpa only [u64_add_0] using hx

private theorem counterTx {c : Chain} (delta old : UInt8)
    (hTrace : CounterTrace counterGenesis c) (hSize : (c.acctOrEmpty counterKey).data.size = 1)
    (hOld : byteArrayRead (c.acctOrEmpty counterKey).data 0 = old) :
    ∃ c', CounterTrace counterGenesis c' ∧ (c'.acctOrEmpty counterKey).data.size = 1 ∧
      byteArrayRead (c'.acctOrEmpty counterKey).data 0 = old + delta := by
  let b := counterBundle c delta hSize
  have hSign : ∀ key ∈ counterSigners, key = counterKey ∧ ¬ False := by
    simp [counterSigners]
  have hWritable : ∀ i ∈ [counterSlot], WritableSlot b i := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact ⟨rfl, rfl⟩
  have hCover : CommitCoverage b [counterSlot] := by
    intro key hKey
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hKey
    have hi : i = counterSlot := by
      apply Fin.ext
      have hLt : i.val < 1 := i.isLt
      change i.val = 0
      omega
    subst i
    exact List.mem_map_of_mem List.mem_cons_self
  obtain ⟨sPost, hNext, hPost, _, hRead⟩ :=
    agaveTrace_snoc_execFramed b hTrace hSign (counterExec delta old hSize hOld) hWritable hCover
  have hSlot := hRead counterSlot (by simp)
  have hCommittedSize := hSlot.data_size_eq
  have hCommittedData := hSlot.data_eq
  refine ⟨commitTx c counterMetas counterSigners sPost, hNext, hCommittedSize.trans hSize, ?_⟩
  change byteArrayRead ((commitTx c counterMetas counterSigners sPost).acctOrEmpty (b.key counterSlot)).data 0 = _
  rw [hCommittedData, byteArrayRead_readByteArray _ _ _ _ (by
    change 0 < (c.acctOrEmpty counterKey).data.size
    omega), show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
  exact hPost

/-- Two signed transactions carry the committed counter from 0 to 14 and then to 27. -/
private theorem twoTransactions :
    ∃ final, CounterTrace counterGenesis final ∧ byteArrayRead (final.acctOrEmpty counterKey).data 0 = 27 := by
  have hSize : (counterGenesis.acctOrEmpty counterKey).data.size = 1 := rfl
  have hZero : byteArrayRead (counterGenesis.acctOrEmpty counterKey).data 0 = 0 := rfl
  obtain ⟨_, hFirst, hSize1, hFirstValue⟩ := counterTx 14 0 (.refl _) hSize hZero
  obtain ⟨final, hSecond, _, hFinalValue⟩ := counterTx 13 14 hFirst hSize1 hFirstValue
  exact ⟨final, hSecond, hFinalValue⟩

end SelfTests

#eval Hygiene.auditNamespace "LeanSVM.Verify.TxBuilderAuto."

end LeanSVM.Verify.TxBuilderAuto

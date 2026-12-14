/-
  LeanSVM.Verify.SplTransferAuto
  Full-coverage SPL Token / Token-2022 transfer and TLV-guard specification engine:
    1. `token2022_tlv_guard_spec` / `token2022_mint_tlv_guard_spec`: account-level and mint-level
       Token-2022 extension rejection guards (`requireSafeAccountTlv`, `requireSafeMintTlv`) proved against
       `findExtensionOffset`'s exact TLV semantics (`findExtensionOffset_zero_absent`), plus native-wSOL
       guards (`requireNonNativeAccount`, `requireNotNativeMint`).
    2. `spl_transfer_checked_handler_spec`: every successful `defaultCpiHandler` SPL v1 `TransferChecked`
       run is a self-transfer (`mem' = mem`) or a distinct-account transfer with the exact
       `splTransferResultMem` (debit, credit, delegate decrement/clear, native-wSOL lamport sync, frame).
    3. `spl_transfer_checked_full_spec` / `spl_transfer_checked_signed_full_spec`: the same coverage for
       the compiled `CPI.tokenTransferChecked` / `CPI.tokenTransferCheckedSigned` (`SplTransferEffect`:
       exact `MemStackOr` frame plus no-op or exact debit/credit), exposed to `svm_symexec` through the
       scoped rules `step_splTransferChecked` / `step_splTransferCheckedSigned`
       (`open LeanSVM.Verify.SplTransferAuto` activates them over `AgaveAuto`'s distinct-only rules).
  Section 4 holds private copies of the stack-buffer decode lemmas of `SplTokenSpecs` (which keeps them
  private); they are used only by the self-transfer proofs.
-/
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.SplTransferAuto

open LeanSVM LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify.Token2022Specs
open LeanSVM.Verify.SvmPeel

/-! ### 1. TLV search completeness: a zero result means the extension is absent -/

private theorem four_le_ne {remaining : UInt64} (h : 4 ≤ remaining) : remaining ≠ 0 ∧ remaining ≠ 1 := by
  have h := UInt64.le_iff_toNat_le.mp h
  have h4 : (4 : UInt64).toNat = 4 := rfl
  constructor <;> intro hz <;> subst hz <;> simp_all

private theorem scanKeep {s : SvmState} {ptr : Ptr} {selector : UInt32}
    {remaining cursor found result : UInt64}
    (h : TlvScan s ptr selector remaining cursor found result) (nz : found ≠ 0) : result = found := by
  revert nz
  induction h with
  | empty => intro _; rfl
  | padding _ => intro _; rfl
  | uninitialized _ _ => intro _; rfl
  | @entry ty cursor remaining size found result _ _ _ _ _ _ _ _ ih =>
      intro nz
      have hif : (if found = 0 ∧ selector = ty.toUInt32 then cursor + 4 else found) = found :=
        ite_eq_right_iff.mpr (fun hc => absurd hc.1 nz)
      rw [ih (by rw [hif]; exact nz), hif]

private theorem cursor_add_ne_zero {cursor remaining : UInt64} (hb : 4 ≤ remaining)
    (inv : cursor.toNat + remaining.toNat < 2 ^ 64) : cursor + 4 ≠ 0 := by
  have hb := UInt64.le_iff_toNat_le.mp hb
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  intro h
  have := congrArg UInt64.toNat h
  rw [UInt64.toNat_add] at this
  simp only [h4, h0] at this hb
  omega

private theorem found_ne_zero {found cursor remaining : UInt64} (P : Prop) [Decidable P] (hP : P)
    (hb : 4 ≤ remaining) (inv : cursor.toNat + remaining.toNat < 2 ^ 64) :
    (if found = 0 ∧ P then cursor + 4 else found) ≠ 0 := by
  by_cases hf : found = 0
  · simpa [hf, hP] using cursor_add_ne_zero hb inv
  · simp [hf]

private theorem TlvScan.nonzero {s : SvmState} {ptr : Ptr} {target : UInt16}
    {remaining cursor found result payload : UInt64}
    (scan : TlvScan s ptr target.toUInt32 remaining cursor found result)
    (at_ : ExtensionAt s ptr target remaining cursor payload)
    (inv : cursor.toNat + remaining.toNat < 2 ^ 64) : result ≠ 0 := by
  induction at_ generalizing found with
  | here header tag present fits =>
      obtain ⟨h0, h1⟩ := four_le_ne header
      cases scan with
      | empty => exact absurd rfl h0
      | padding _ => exact absurd rfl h1
      | uninitialized _ htag => exact absurd (tag.symm.trans htag) present
      | @entry ty _ _ _ _ _ htag _ _ _ _ _ _ rest =>
          have hty : ty = target := htag.trans tag
          have hne := found_ne_zero (found := found) (target.toUInt32 = ty.toUInt32) (by rw [hty]) header inv
          rw [scanKeep rest hne]
          exact hne
  | later header tag length fits rest ih =>
      obtain ⟨h0, h1⟩ := four_le_ne header
      cases scan with
      | empty => exact absurd rfl h0
      | padding _ => exact absurd rfl h1
      | uninitialized _ htag => exact absurd htag tag
      | entry _ _ _ hh hlen hfits _ rest' =>
          cases length.trans hlen.symm
          refine ih rest' ?_
          have h4 : (4 : UInt64).toNat = 4 := rfl
          have hh' := UInt64.le_iff_toNat_le.mp hh
          have hf := UInt64.le_iff_toNat_le.mp hfits
          rw [UInt64.toNat_sub_of_le _ _ hh'] at hf
          rw [UInt64.toNat_sub_of_le _ _ hfits, UInt64.toNat_sub_of_le _ _ hh', UInt64.toNat_add,
            UInt64.toNat_add]
          simp only [h4] at hf hh' ⊢
          omega

/-- A zero search result on an extended account proves no TLV entry of that type is reachable. -/
theorem findExtensionOffset_zero_absent {ptr len : UInt64} {target : UInt16} {s s' : SvmState}
    (h : findExtensionOffset ptr len target s = .ok 0 s') (long : TLV_START_OFF ≤ len) :
    ∀ payload, ¬ ExtensionAt s ptr target (len - TLV_START_OFF) TLV_START_OFF payload := by
  intro payload entry
  rcases (findExtensionOffset_ok_iff.mp h).2 with ⟨base, _⟩ | ⟨_, _, scan⟩
  · rcases base with rfl | rfl <;> exact absurd long (by decide)
  · refine TlvScan.nonzero scan entry ?_ rfl
    rw [UInt64.toNat_sub_of_le _ _ long]
    have := UInt64.le_iff_toNat_le.mp long
    have hLen := len.toNat_lt
    omega

/-! ### 2. Account-level, mint-level and native-wSOL guards -/

/-- Account-level extensions a custody program must not hold: confidential balances, memo and
    CPI-guard restrictions, non-transferable, transfer-hook, confidential-fee and pausable state. -/
@[inline] def isRejectedAccountExtension (ty : UInt16) : Bool :=
  ty == ConfidentialTransferAccount || ty == MemoTransfer || ty == CpiGuard ||
  ty == NonTransferableAccount || ty == TransferHookAccount ||
  ty == ConfidentialTransferFeeAmount || ty == PausableAccount

/-- Fail unless the TLV region has no entry of `ty` (base-size accounts trivially pass). -/
@[inline] def requireNoExtension (ptr len : UInt64) (ty : UInt16) : SolanaM Unit := do
  SolanaM.require ((← findExtensionOffset ptr len ty) == 0) Err.invalidAccountData

theorem requireNoExtension_spec {ptr len : UInt64} {ty : UInt16} {s s' : SvmState}
    (h : requireNoExtension ptr len ty s = .ok () s') :
    s' = s ∧ (len = BASE_MINT_SIZE ∨ len = BASE_ACCOUNT_SIZE ∨
      (TLV_START_OFF ≤ len ∧ ptr ≤ ptr + len ∧
        ∀ payload, ¬ ExtensionAt s ptr ty (len - TLV_START_OFF) TLV_START_OFF payload)) := by
  unfold requireNoExtension at h
  obtain ⟨off, hFind, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hOff, rfl⟩ := (require_ok_iff ..).mp h
  have hOff : off = 0 := beq_iff_eq.mp hOff
  subst hOff
  refine ⟨rfl, ?_⟩
  rcases (findExtensionOffset_ok_iff.mp hFind).2 with ⟨base, _⟩ | ⟨long, bound, _⟩
  · exact base.elim Or.inl (fun b => Or.inr (Or.inl b))
  · exact Or.inr (Or.inr ⟨long, bound, findExtensionOffset_zero_absent hFind long⟩)

instance (ptr len : UInt64) (ty : UInt16) : PureOp (requireNoExtension ptr len ty) :=
  ⟨fun _ _ _ h => (requireNoExtension_spec h).1⟩

private theorem absent_of_run {ptr len : UInt64} {ty : UInt16} {s s' : SvmState}
    (long : TLV_START_OFF ≤ len) (h : requireNoExtension ptr len ty s = .ok () s') :
    ptr ≤ ptr + len ∧ ∀ payload, ¬ ExtensionAt s ptr ty (len - TLV_START_OFF) TLV_START_OFF payload := by
  rcases (requireNoExtension_spec h).2 with b | b | ⟨_, bound, absent⟩
  · exact absurd long (by rw [b]; decide)
  · exact absurd long (by rw [b]; decide)
  · exact ⟨bound, absent⟩

/-- Standard DeFi account guard (the owner check stays with the caller's token-program check): a base
    165-byte account, or an extended one of length `≥ 166`, not the 355-byte multisig size, with account
    type byte `2`; extended accounts must carry none of the dangerous account extensions. -/
@[inline] def requireSafeAccountTlv (acc : AccountView) : SolanaM Unit := do
  let len ← AccountView.dataLen acc
  SolanaM.require (len >= BASE_ACCOUNT_SIZE) Err.invalidAccountData
  SolanaM.require (len == BASE_ACCOUNT_SIZE || (len >= TLV_START_OFF && len != 355)) Err.invalidAccountData
  let ptr := AccountView.dataPtr acc
  let acctTy ← loadU8 ptr (if len > BASE_ACCOUNT_SIZE then ACCOUNT_TYPE_OFF else 0)
  SolanaM.require (len == BASE_ACCOUNT_SIZE || acctTy == ACCT_TYPE_ACCOUNT) Err.invalidAccountData
  requireNoExtension ptr len ConfidentialTransferAccount
  requireNoExtension ptr len MemoTransfer
  requireNoExtension ptr len CpiGuard
  requireNoExtension ptr len NonTransferableAccount
  requireNoExtension ptr len TransferHookAccount
  requireNoExtension ptr len ConfidentialTransferFeeAmount
  requireNoExtension ptr len PausableAccount

/-- **Account TLV guard**: success leaves the state unchanged and certifies `dataLen ≥ 165`; an
    extended account (`dataLen > 165`) additionally has `dataLen ≥ 166 ∧ dataLen ≠ 355`, account type
    byte `2`, and none of the rejected extension types among its reachable TLV entries. -/
theorem token2022_tlv_guard_spec {acc : AccountView} {s s' : SvmState}
    (h : requireSafeAccountTlv acc s = .ok () s') :
    s' = s ∧ BASE_ACCOUNT_SIZE ≤ s.readU64 (acc + ABI.accDataLenOffset) ∧
      (BASE_ACCOUNT_SIZE < s.readU64 (acc + ABI.accDataLenOffset) →
        TLV_START_OFF ≤ s.readU64 (acc + ABI.accDataLenOffset) ∧
        s.readU64 (acc + ABI.accDataLenOffset) ≠ 355 ∧
        s.readU8 (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = ACCT_TYPE_ACCOUNT ∧
        AccountView.dataPtr acc ≤ AccountView.dataPtr acc + s.readU64 (acc + ABI.accDataLenOffset) ∧
        ∀ ty, isRejectedAccountExtension ty = true → ∀ payload,
          ¬ ExtensionAt s (AccountView.dataPtr acc) ty
            (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) := by
  unfold requireSafeAccountTlv at h
  have h := bind_dataLen_ok h
  obtain ⟨hBase, h⟩ := bind_require_ok h
  obtain ⟨hShape, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h
  obtain ⟨hTy, h⟩ := bind_require_ok h
  obtain ⟨_, h1, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h2, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h3, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h4, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h5, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨_, h6, h7⟩ := SvmPeel.bind_pureM_ok h
  refine ⟨(requireNoExtension_spec h7).1, of_decide_eq_true hBase, fun big => ?_⟩
  have hBig : BASE_ACCOUNT_SIZE < s.readU64 (acc + ABI.accDataLenOffset) := big
  have hNe : s.readU64 (acc + ABI.accDataLenOffset) ≠ BASE_ACCOUNT_SIZE :=
    fun e => by rw [e] at hBig; exact absurd hBig (by decide)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hShape hTy
  have long : TLV_START_OFF ≤ s.readU64 (acc + ABI.accDataLenOffset) := (hShape.resolve_left hNe).1
  have hGt : (if s.readU64 (acc + ABI.accDataLenOffset) > BASE_ACCOUNT_SIZE then ACCOUNT_TYPE_OFF else 0) =
      ACCOUNT_TYPE_OFF := ite_eq_left big
  rw [hGt] at hTy
  have a1 := absent_of_run long h1
  refine ⟨long, (hShape.resolve_left hNe).2, hTy.resolve_left hNe, a1.1, fun ty hty => ?_⟩
  simp only [isRejectedAccountExtension, Bool.or_eq_true, beq_iff_eq] at hty
  rcases hty with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · exact a1.2
  · exact (absent_of_run long h2).2
  · exact (absent_of_run long h3).2
  · exact (absent_of_run long h4).2
  · exact (absent_of_run long h5).2
  · exact (absent_of_run long h6).2
  · exact (absent_of_run long h7).2

/-- The four dangerous mint extensions named by the custody policy are all rejected. -/
theorem rejectedMintExtension_named :
    isRejectedMintExtension TransferFeeConfig = true ∧ isRejectedMintExtension PermanentDelegate = true ∧
      isRejectedMintExtension TransferHook = true ∧ isRejectedMintExtension Pausable = true ∧
      isRejectedMintExtension MetadataPointer = false := by decide

/-- The seven account-level extensions are rejected while ordinary bookkeeping ones are accepted. -/
theorem rejectedAccountExtension_named :
    isRejectedAccountExtension ConfidentialTransferAccount = true ∧ isRejectedAccountExtension MemoTransfer = true ∧
      isRejectedAccountExtension CpiGuard = true ∧ isRejectedAccountExtension NonTransferableAccount = true ∧
      isRejectedAccountExtension TransferHookAccount = true ∧
      isRejectedAccountExtension ConfidentialTransferFeeAmount = true ∧
      isRejectedAccountExtension PausableAccount = true ∧ isRejectedAccountExtension ImmutableOwner = false := by
  decide

/-- **Mint TLV guard**: success certifies the typed mint header and the absence of every rejected
    mint extension (`TransferFeeConfig`, `PermanentDelegate`, `TransferHook`, `Pausable`, ...). -/
theorem token2022_mint_tlv_guard_spec {acc : AccountView} {s s' : SvmState}
    (h : requireSafeMintTlv acc s = .ok () s') :
    s' = s ∧ HasAccountType s acc ACCT_TYPE_MINT (s.readU64 (acc + ABI.accDataLenOffset)) ∧
      ∀ ty, isRejectedMintExtension ty = true → ∀ payload,
        ¬ ExtensionAt s (AccountView.dataPtr acc)
          ty (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload := by
  obtain ⟨rfl, hType, _, _⟩ := requireSafeMintTlv_spec h
  exact ⟨rfl, hType, fun _ rejected _ entry => requireSafeMintTlv_rejects rejected entry h⟩

/-! ### 3. Native wSOL guards -/

/-- Classic native mint `So11111111111111111111111111111111111111112` as four LE words. -/
abbrev NATIVE_MINT_W0 : UInt64 := 0x8481abfe57889b06
abbrev NATIVE_MINT_W1 : UInt64 := 0x35c01846637f68fb
abbrev NATIVE_MINT_W2 : UInt64 := 0x553beb1adc39c4da
abbrev NATIVE_MINT_W3 : UInt64 := 0x0100000000f0a098

/-- Token-2022 native mint `9pan9bMn5HatX4EJdBwg9VgCa7Uz5HL8N1m5D3NdXejP` as four LE words. -/
abbrev NATIVE_MINT_2022_W0 : UInt64 := 0xb8e65fde9ffc0d83
abbrev NATIVE_MINT_2022_W1 : UInt64 := 0x8a1ee976a4047caa
abbrev NATIVE_MINT_2022_W2 : UInt64 := 0x19fa90ad4a26bbc6
abbrev NATIVE_MINT_2022_W3 : UInt64 := 0x5e5b3e5cd849dfc9

@[inline] def keyMatchesWords (key : Ptr) (w0 w1 w2 w3 : UInt64) : SolanaM Bool := do
  let a ← loadU64 key 0
  let b ← loadU64 key 8
  let c ← loadU64 key 16
  let d ← loadU64 key 24
  return a == w0 && b == w1 && c == w2 && d == w3

private theorem keyMatchesWords_pure (key : Ptr) (w0 w1 w2 w3 : UInt64) (s : SvmState) :
    keyMatchesWords key w0 w1 w2 w3 s = .ok
      (s.readU64 (key + 0) == w0 && s.readU64 (key + 8) == w1 &&
       s.readU64 (key + 16) == w2 && s.readU64 (key + 24) == w3) s := rfl

private instance (key : Ptr) (w0 w1 w2 w3 : UInt64) : PureOp (keyMatchesWords key w0 w1 w2 w3) :=
  ⟨fun s _ _ h => by rw [keyMatchesWords_pure] at h; cases h; rfl⟩

/-- Reject both the classic and the Token-2022 native (wSOL) mint addresses. -/
@[inline] def requireNotNativeMint (mintKey : Ptr) : SolanaM Unit := do
  let classic ← keyMatchesWords mintKey NATIVE_MINT_W0 NATIVE_MINT_W1 NATIVE_MINT_W2 NATIVE_MINT_W3
  let ext ← keyMatchesWords mintKey NATIVE_MINT_2022_W0 NATIVE_MINT_2022_W1 NATIVE_MINT_2022_W2
    NATIVE_MINT_2022_W3
  SolanaM.require (!classic && !ext) Err.invalidAccountData

theorem requireNotNativeMint_spec {mintKey : Ptr} {s s' : SvmState}
    (h : requireNotNativeMint mintKey s = .ok () s') :
    s' = s ∧
      ¬ (s.readU64 (mintKey + 0) = NATIVE_MINT_W0 ∧ s.readU64 (mintKey + 8) = NATIVE_MINT_W1 ∧
        s.readU64 (mintKey + 16) = NATIVE_MINT_W2 ∧ s.readU64 (mintKey + 24) = NATIVE_MINT_W3) ∧
      ¬ (s.readU64 (mintKey + 0) = NATIVE_MINT_2022_W0 ∧ s.readU64 (mintKey + 8) = NATIVE_MINT_2022_W1 ∧
        s.readU64 (mintKey + 16) = NATIVE_MINT_2022_W2 ∧ s.readU64 (mintKey + 24) = NATIVE_MINT_2022_W3) := by
  unfold requireNotNativeMint at h
  obtain ⟨c, hc, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨e, he, h⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨hOk, rfl⟩ := (require_ok_iff ..).mp h
  rw [keyMatchesWords_pure] at hc he
  cases hc
  cases he
  refine ⟨rfl, fun ⟨ha, hb, hc, hd⟩ => ?_, fun ⟨ha, hb, hc, hd⟩ => ?_⟩
  · rw [u64_add_0] at ha hOk
    simp [ha, hb, hc, hd] at hOk
  · rw [u64_add_0] at ha hOk
    simp [ha, hb, hc, hd] at hOk

/-- Require the SPL `is_native` COption tag (the u32 at account-data offset 109) to be `None`. -/
@[inline] def requireNonNativeAccount (acc : AccountView) : SolanaM Unit := do
  SolanaM.require ((← loadU32 (AccountView.dataPtr acc) 109) == 0) Err.invalidAccountData

theorem requireNonNativeAccount_spec {acc : AccountView} {s s' : SvmState}
    (h : requireNonNativeAccount acc s = .ok () s') :
    s' = s ∧ s.readU32 (AccountView.dataPtr acc + 109) = 0 ∧ s.readU8 (AccountView.dataPtr acc + 109) = 0 := by
  unfold requireNonNativeAccount at h
  have h := bind_loadU32_ok h
  obtain ⟨hOk, rfl⟩ := (require_ok_iff ..).mp h
  have h32 := beq_iff_eq.mp hOk
  refine ⟨rfl, h32, ?_⟩
  have hByte := congrArg UInt32.toUInt8 h32
  unfold SvmState.readU32 at hByte
  rw [u32_byte0] at hByte
  exact hByte

/-! ### 4. Handler-level bridge (the stack-buffer decode lemmas come from `SplTokenSpecs`) -/

open LeanSVM.Verify.SplTokenSpecs


/-! ### 5. Self-transfer through the stack-buffer prelude -/

/-- Pre-state facts that any successful classic SPL `TransferChecked` CPI certifies, with or without
    distinct accounts: writable source and destination, token-program owners, 165-byte initialized
    accounts, and both token accounts on the mint account `mint`. -/
def SplSelfPre (s : SvmState) (src mint dst : AccountView) : Prop :=
  s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
  accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
  s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
  splState s src = 1 ∧ splState s dst = 1 ∧
  readPubkey s (AccountView.dataPtr src) = accKey s mint ∧
  readPubkey s (AccountView.dataPtr dst) = accKey s mint

/-- `SplSelfPre` only reads addresses above `ACC_MEM_LO`. -/
theorem SplSelfPre.of_above {sA s0 : SvmState} {src mint dst : AccountView}
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcNW : src.toNat + 253 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (h : SplSelfPre sA src mint dst) : SplSelfPre s0 src mint dst := by
  obtain ⟨hSW, hDW, hSO, hDO, hSL, hDL, hSS, hDS, hSM, hDM⟩ := h
  have hRS := accHeader_eq_of_above hSrcLo (by omega) hAbv
  have hRD := accHeader_eq_of_above hDstLo (by omega) hAbv
  have hSD := dataPtr_toNat_of_lt (a := src) (by omega)
  have hDD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hS108 : (AccountView.dataPtr src + 108).toNat = src.toNat + 196 := by
    rw [ptr_add 108 108 (by omega), hSD]
  have hD108 : (AccountView.dataPtr dst + 108).toNat = dst.toNat + 196 := by
    rw [ptr_add 108 108 (by omega), hDD]
  have hMk := key_eq_abv mint hMintLo hMintNW hAbv
  have hSk : readPubkey sA (AccountView.dataPtr src) = readPubkey s0 (AccountView.dataPtr src) :=
    pk_eq_abv _ (by omega) (by omega) hAbv
  have hDk : readPubkey sA (AccountView.dataPtr dst) = readPubkey s0 (AccountView.dataPtr dst) :=
    pk_eq_abv _ (by omega) (by omega) hAbv
  refine ⟨hRS.2.2 ▸ hSW, hRD.2.2 ▸ hDW, (owner_eq_abv src hSrcLo (by omega) hAbv).symm.trans hSO,
    (owner_eq_abv dst hDstLo (by omega) hAbv).symm.trans hDO, hRS.1.symm.trans hSL, hRD.1.symm.trans hDL,
    ?_, ?_, hSk.symm.trans (hSM.trans hMk), hDk.symm.trans (hDM.trans hMk)⟩
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8 at hSS ⊢
    exact (hAbv _ (by omega)).symm.trans hSS
  · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8 at hDS ⊢
    exact (hAbv _ (by omega)).symm.trans hDS

private theorem mirror_self
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {accs4Ptr signersPtr : Ptr}
    {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 344 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc0 : s0.readU64 accs4Ptr = source) (hAcc1 : s0.readU64 (accs4Ptr + 8) = mint)
    (hAcc2 : s0.readU64 (accs4Ptr + 16) = dest) (hAcc3 : s0.readU64 (accs4Ptr + 24) = authority)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hSelf : accKey s0 source = accKey s0 dest)
    (hExec : mirrorExecTransferChecked tokProg accs4Ptr amount decimals signersPtr s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧
      sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPost.mem x = s0.mem x) ∧
      SplSelfPre s0 source mint dest ∧
      (s0.mem (authority + ABI.accIsSignerOffset) ≠ 0 ∨
        ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat (s0.stackSp - 344) 344 x → sPrep.mem x = s0.mem x) ∧
          cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority) signersPtr
            (if signersPtr == 0 then 0 else 1) = true) := by
  obtain ⟨sPrep, sI0, sI2, proposedMem, hAbvI0, hAbvI2, hPrepOut, hAboveEq, _, _, hPrepCaller, hSpPost, hHandPost,
    hCallerPost, hSlotPost, hInvProg, hInvDP, hInvDL, hOp, _, hInfos, hProgSpl, hDefOk, hMemPost⟩ :=
    mirrorExecTransferChecked_base hPol hHand hSpLo hSpHi hAcc0 hAcc1 hAcc2 hAcc3 hTokLo (by omega) hTokId
      hSrcLo (by omega) hDstLo (by omega) hExec
  have hRS1 := accHeader_eq_of_above hMintLo (by omega) hAbvI0
  have hRS3 := accHeader_eq_of_above hAuthLo hAuthNW hAbvI2
  dsimp only [tcInfo] at hInfos
  rw [hRS1.1, hRS1.2.1, hRS1.2.2, hRS3.1, hRS3.2.1, hRS3.2.2] at hInfos
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h1 := keyPtr_toNat_of_lt (a := source) (by omega)
  have h2 := keyPtr_toNat_of_lt (a := dest) (by omega)
  have hSelf' : readPubkey s0 (AccountView.keyPtr source) = readPubkey s0 (AccountView.keyPtr dest) := hSelf
  have hKeys : memEq32 sPrep.mem (AccountView.keyPtr source) (AccountView.keyPtr dest) = true := by
    rw [memEq32_iff_readPubkey]
    exact (pk_eq_abv _ (by omega) (by omega) hAboveEq).trans
      (hSelf'.trans (pk_eq_abv _ (by omega) (by omega) hAboveEq).symm)
  obtain ⟨hW0, hW2, hS3, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _, _, _, hSrcSt, hDstSt, hSrcMint, hSrcDstMint, _,
      hSelfMem, _⟩ :=
    defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem _ _ _ _ _ [] hProgSpl
      (by rw [hInvDL]; decide) (by rw [hInvDP]; exact hOp) hInfos hDefOk
  have hSD := dataPtr_toNat_of_lt (a := source) (by omega)
  have hDD := dataPtr_toNat_of_lt (a := dest) (by omega)
  have hS108 : (AccountView.dataPtr source + 108).toNat = source.toNat + 196 := by
    rw [ptr_add 108 108 (by omega), hSD]
  have hD108 : (AccountView.dataPtr dest + 108).toNat = dest.toNat + 196 := by
    rw [ptr_add 108 108 (by omega), hDD]
  have hOwn : ∀ acc : AccountView, ACC_MEM_LO.toNat ≤ acc.toNat → acc.toNat + 88 < 2 ^ 64 →
      memEq32 sPrep.mem (AccountView.ownerPtr acc) (AccountView.keyPtr tokProg) = true →
      accOwner s0 acc = splTokenProgId := fun acc hLo hNW h => by
    have h1 : accOwner sPrep acc = accKey sPrep tokProg := (memEq32_iff_readPubkey sPrep _ _).mp h
    rw [owner_eq_abv acc hLo hNW hAboveEq, key_eq_abv tokProg hTokLo hTokNW hAboveEq] at h1
    exact h1.trans hTokId
  have hSrcMintEq : readPubkey s0 (AccountView.dataPtr source) = accKey s0 mint := by
    have h1 : readPubkey sPrep (AccountView.dataPtr source) = accKey sPrep mint :=
      (memEq32_iff_readPubkey sPrep _ _).mp hSrcMint
    rw [pk_eq_abv (AccountView.dataPtr source) (by omega) (by omega) hAboveEq,
      key_eq_abv mint hMintLo hMintNW hAboveEq] at h1
    exact h1
  have hDstMintEq : readPubkey s0 (AccountView.dataPtr dest) = accKey s0 mint := by
    have h1 := (memEq32_iff_readPubkey sPrep _ _).mp hSrcDstMint
    rw [pk_eq_abv (AccountView.dataPtr source) (by omega) (by omega) hAboveEq,
      pk_eq_abv (AccountView.dataPtr dest) (by omega) (by omega) hAboveEq] at h1
    exact h1.symm.trans hSrcMintEq
  have hSrcSz165 : s0.readU64 (source + ABI.accDataLenOffset) = 165 := hSrcSz
  have hDstSz165 : s0.readU64 (dest + ABI.accDataLenOffset) = 165 := hDstSz
  have hSelfPre : SplSelfPre s0 source mint dest := by
    refine ⟨writable_nz_of_cpi rfl hW0, writable_nz_of_cpi rfl hW2,
      hOwn source hSrcLo (by omega) (by rw [← hInvProg]; exact hSrcOwn),
      hOwn dest hDstLo (by omega) (by rw [← hInvProg]; exact hDstOwn), hSrcSz165, hDstSz165, ?_, ?_,
      hSrcMintEq, hDstMintEq⟩
    · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rw [← hAboveEq _ (by omega)]; exact hSrcSt
    · unfold splState SPL_TOKEN_STATE_OFF SvmState.readU8; rw [← hAboveEq _ (by omega)]; exact hDstSt
  have hSigBlock : s0.mem (authority + ABI.accIsSignerOffset) ≠ 0 ∨
      ∃ sPrep : SvmState, (∀ x : UInt64, ¬ inSpanNat (s0.stackSp - 344) 344 x → sPrep.mem x = s0.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId (AccountView.keyPtr authority) signersPtr
          (if signersPtr == 0 then 0 else 1) = true := by
    by_cases hSig : s0.mem (authority + ABI.accIsSignerOffset) ≠ 0
    · exact Or.inl hSig
    · right; refine ⟨sPrep, hPrepOut, ?_⟩
      have hSd := signedBySeeds_of_cpi_nonSigner rfl (Classical.not_not.mp hSig) hS3
      rwa [show sPrep.callerProgramId = s0.callerProgramId from hPrepCaller] at hSd
  have hProp : proposedMem = sPrep.mem := hSelfMem hKeys
  subst hProp
  refine ⟨hSpPost, hHandPost, hCallerPost, hSlotPost, fun x hx => ?_, hSelfPre, hSigBlock⟩
  rw [hMemPost x, ite_self]
  exact hAboveEq x hx

/-- **Compiled unsigned `TransferChecked` self-transfer** (`src.key = dst.key`): the CPI succeeds and
    leaves every account byte untouched, so both balances are unchanged. It certifies `SplSelfPre`
    and a transaction-signer authority, exactly as in the distinct case. -/
theorem tokenTransferChecked_self_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest authority : AccountView} {amount : UInt64} {decimals : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hSelf : accKey s0 source = accKey s0 dest)
    (hOk : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 376 ∧ sPost.cpiHandler = s0.cpiHandler ∧
      sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPost.mem x = s0.mem x) ∧
      SplSelfPre s0 source mint dest ∧ s0.mem (authority + ABI.accIsSignerOffset) ≠ 0 := by
  have hDef : CPI.tokenTransferChecked tokProg source mint dest authority amount decimals s0 =
      (do let accs4 ← stackAlloc 32; storeU64 accs4 0 source; storeU64 accs4 8 mint; storeU64 accs4 16 dest
          storeU64 accs4 24 authority; mirrorExecTransferChecked tokProg accs4 amount decimals 0) s0 := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hA4, hA4Hi, hs1⟩ := stackAlloc_ok (n := 32) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩; have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩; have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩; have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA, hW3, hExec⟩; have hsA := storeU64_ok_elim hW3
  have hsAEq : sA = writePubkey s1 a ⟨source, mint, dest, authority⟩ := by
    rw [hsA, hs4, hs3, hs2, u64_add_0]; rfl
  have hS4 := store4_u64_spec (a := a) (v0 := source) (v1 := mint) (v2 := dest) (v3 := authority) (s := s1)
    (by omega)
  have hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x := fun x hx => by
    rw [hsAEq, stack_preserves_above_accLo (by omega) hS4.2.2.2.2 x hx, hs1]
  have hSAsp : sA.stackSp = a := by rw [hsAEq, hs1]; rfl
  have hCore := mirror_self hPol (s0 := sA) (accs4Ptr := a) (signersPtr := 0) (source := source) (mint := mint)
    (dest := dest) (authority := authority)
    (by rw [hsAEq, hs1]; exact hHand) (by rw [hSAsp]; omega) (by rw [hSAsp]; omega)
    (by rw [hsAEq]; try exact hS4.1) (by rw [hsAEq]; try exact hS4.2.1) (by rw [hsAEq]; try exact hS4.2.2.1)
    (by rw [hsAEq]; try exact hS4.2.2.2.1) hTokLo hTokNW ((key_eq_abv tokProg hTokLo hTokNW hAbv).trans hTokId)
    hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    (by rw [key_eq_abv source hSrcLo (by omega) hAbv, key_eq_abv dest hDstLo (by omega) hAbv]; exact hSelf) hExec
  obtain ⟨hSp, hH, hC, hSl, hMem, hPre, hSigA⟩ := hCore
  have hSpEq : a - 344 = s0.stackSp - 376 := by
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (376 : UInt64).toNat = 376 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega
  have hSAh : sA.cpiHandler = s0.cpiHandler := by rw [hsAEq, hs1]; rfl
  have hSAc : sA.callerProgramId = s0.callerProgramId := by rw [hsAEq, hs1]; rfl
  have hSAsl : sA.slot = s0.slot := by rw [hsAEq, hs1]; rfl
  refine ⟨hSp.trans (by rw [hSAsp]; exact hSpEq), hH.trans hSAh, hC.trans hSAc, hSl.trans hSAsl,
    fun x hx => (hMem x hx).trans (hAbv x hx),
    SplSelfPre.of_above hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAbv hPre, ?_⟩
  rcases hSigA with h | ⟨_, _, hSeed⟩
  · rwa [(accHeader_eq_of_above hAuthLo hAuthNW hAbv).2.1] at h
  · simp only [beq_self_eq_true, ↓reduceIte, cpiSignedBySeeds_eq_false_of_zero] at hSeed
    cases hSeed

/-- **Compiled PDA-signed `TransferChecked` self-transfer**: as `tokenTransferChecked_self_ok`, with the
    authority either a transaction signer or the exact off-curve PDA derived from the seeds. -/
theorem tokenTransferCheckedSigned_self_ok
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hHand : s0.cpiHandler = hCpi) (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hTokId : accKey s0 tokProg = splTokenProgId)
    (hSrcLo : ACC_MEM_LO.toNat ≤ source.toNat) (hSrcNW : source.toNat + 253 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dest.toNat) (hDstNW : dest.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ pdaAuthority.toNat) (hAuthNW : pdaAuthority.toNat + 88 < 2 ^ 64)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hSelf : accKey s0 source = accKey s0 dest)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32
      keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp = s0.stackSp - 448 ∧ sPost.cpiHandler = s0.cpiHandler ∧
      sPost.callerProgramId = s0.callerProgramId ∧ sPost.slot = s0.slot ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPost.mem x = s0.mem x) ∧
      SplSelfPre s0 source mint dest ∧
      (s0.mem (pdaAuthority + ABI.accIsSignerOffset) = 0 →
        pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump) s0.callerProgramId =
          pubkeyToBytes (accKey s0 pdaAuthority) ∧ ConcreteIsOffCurvePda (accKey s0 pdaAuthority)) := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32
      keySeedPtr bump =
      (do let sbuf ← stackAlloc 104; storeU64 sbuf 0 source; storeU64 sbuf 8 mint; storeU64 sbuf 16 dest
          storeU64 sbuf 24 pdaAuthority
          storeU32 (sbuf + 32) 0 tagU32; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 keySeedPtr
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          mirrorExecTransferChecked tokProg sbuf amount decimals (sbuf + 88)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ⟨hSb, hSbHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩; have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩; have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩; have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩; have hsA0 := storeU64_ok_elim hW3
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 by rw [u64_add_assoc]; rfl,
      show a + 88 = a + 32 + 56 by rw [u64_add_assoc]; rfl] at hOk
  obtain ⟨sA, hASp, hAH, hAC, _, hASl, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) hOk
  have hsA0Eq : sA0 = writePubkey s1 a ⟨source, mint, dest, pdaAuthority⟩ := by
    rw [hsA0, hs4, hs3, hs2, u64_add_0]; rfl
  have hS4 := store4_u64_spec (a := a) (v0 := source) (v1 := mint) (v2 := dest) (v3 := pdaAuthority) (s := s1)
    (by omega)
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin; omega, by unfold inSpanNat at hin; omega⟩),
        hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin; omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx => hPdaOut x (fun hin => by
      unfold inSpan at hx; unfold inSpanNat at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hSAsp : sA.stackSp = a := by rw [hASp, hsA0Eq, hs1]; rfl
  have hCore := mirror_self hPol (s0 := sA) (accs4Ptr := a) (signersPtr := a + 32 + 56) (source := source)
    (mint := mint) (dest := dest) (authority := pdaAuthority)
    (by rw [hAH, hsA0Eq, hs1]; exact hHand) (by rw [hSAsp]; omega) (by rw [hSAsp]; omega)
    (by rw [hEq0 a (by omega), hsA0Eq]; try exact hS4.1)
    (by rw [hEq0 _ (by rw [ptr_add 8 8 (by omega)]; omega), hsA0Eq]; try exact hS4.2.1)
    (by rw [hEq0 _ (by rw [ptr_add 16 16 (by omega)]; omega), hsA0Eq]; try exact hS4.2.2.1)
    (by rw [hEq0 _ (by rw [ptr_add 24 24 (by omega)]; omega), hsA0Eq]; try exact hS4.2.2.2.1)
    hTokLo hTokNW ((key_eq_abv tokProg hTokLo hTokNW hAbvA).trans hTokId)
    hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAuthLo hAuthNW
    (by rw [key_eq_abv source hSrcLo (by omega) hAbvA, key_eq_abv dest hDstLo (by omega) hAbvA]; exact hSelf)
    hExec
  obtain ⟨hSp, hH, hC, hSl, hMem, hPre, hSigA⟩ := hCore
  have hSpEq : a - 344 = s0.stackSp - 448 := by
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (448 : UInt64).toNat = 448 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]; omega
  have hSAh : sA.cpiHandler = s0.cpiHandler := by rw [hAH, hsA0Eq, hs1]; rfl
  have hSAc : sA.callerProgramId = s0.callerProgramId := by rw [hAC, hsA0Eq, hs1]; rfl
  have hSAsl : sA.slot = s0.slot := by rw [hASl, hsA0Eq, hs1]; rfl
  refine ⟨hSp.trans (by rw [hSAsp]; exact hSpEq), hH.trans hSAh, hC.trans hSAc, hSl.trans hSAsl,
    fun x hx => (hMem x hx).trans (hAbvA x hx),
    SplSelfPre.of_above hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW hAbvA hPre, ?_⟩
  intro hNotSig
  rw [← (accHeader_eq_of_above hAuthLo hAuthNW hAbvA).2.1] at hNotSig
  rcases hSigA with hs | ⟨sPrep, hPrepOut, hSeeds⟩
  · exact absurd hNotSig hs
  · rw [hSAsp] at hPrepOut
    have hBufHi : (a - 344).toNat + 344 = a.toNat := by
      have : (344 : UInt64).toNat = 344 := rfl
      rw [u64_sub_toNat_noWrap (by omega)]; omega
    have h88 : (a + 32 + 56).toNat = a.toNat + 88 := by rw [ptr_add 56 56 (by omega), ha32]
    have h56Ne : a + 32 + 56 ≠ 0 := fun h => by
      have := congrArg UInt64.toNat h; change (a + 32 + 56).toNat = 0 at this; omega
    simp only [beq_false_of_ne h56Ne, Bool.false_eq_true, ↓reduceIte] at hSeeds
    have hGeA : ∀ x, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x := fun x hx =>
      hPrepOut x (fun hin => by unfold inSpanNat at hin; omega)
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    rw [← hSAc]
    exact pda3_derive_from_buf (s := sPrep) (s0 := s0) (by omega) (by omega) hSeedLo hSeedNW
      (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => (hGeA x (by omega)).trans (hAbvA x hx))
      (pda3Buf_transfer (by omega) (fun x hx => hGeA x (by unfold inSpanNat at hx; omega)) hPdaBuf) hSeeds

/-! ### 6. Exact handler-level effect of a distinct-account `TransferChecked` -/

/-- Delegate bookkeeping of a successful transfer: the allowance is decremented when the authority
    is the (non-owner) delegate, and the 36 delegate bytes at `+72` are cleared once it reaches zero. -/
def splDelegateMem (mem : UInt64 → UInt8) (src auth : CpiAccountInfo) (amt : UInt64) : UInt64 → UInt8 :=
  let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
    memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
  if isDel then
    let newDel := memReadU64 mem (src.dataPtr + 121) - amt
    let md := memWriteU64 mem (src.dataPtr + 121) newDel
    if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
  else mem

/-- Token-balance bookkeeping on top of `splDelegateMem`: source debit and destination credit. -/
def splBalanceMem (mem : UInt64 → UInt8) (src dst auth : CpiAccountInfo) (amt : UInt64) :
    UInt64 → UInt8 :=
  let m1 := memWriteU64 (splDelegateMem mem src auth amt) (src.dataPtr + 64)
    (memReadU64 mem (src.dataPtr + 64) - amt)
  memWriteU64 m1 (dst.dataPtr + 64) (memReadU64 m1 (dst.dataPtr + 64) + amt)

/-- Exact post-memory of a successful distinct-account SPL `TransferChecked` (`defaultCpiHandler`):
    delegate bookkeeping, source debit, destination credit, and the native-wSOL lamport transfer. -/
def splTransferResultMem (mem : UInt64 → UInt8) (src dst auth : CpiAccountInfo) (amt : UInt64) :
    UInt64 → UInt8 :=
  let m2 := splBalanceMem mem src dst auth amt
  if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
    memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr
      (memReadU64 m2 dst.lamportsPtr + amt)
  else m2

/-- A successful distinct-account `TransferChecked` handler run equals `splTransferResultMem`. -/
theorem splTransfer_handler_result
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    mem' = splTransferResultMem mem src dst auth (memReadU64 mem (inv.dataPtr + 1)) := by
  rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
  have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
      memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem
          (inv.progKeyPtr + 24)) == 0) = false := by rw [hw0, hw1, hw2, hw3]; decide
  have hIsTok :
      (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 && memReadU64 mem (inv.progKeyPtr + 8) ==
          0xac79ebce46e1cbd9 &&
      memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c && memReadU64 mem
          (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by rw [hw0, hw1, hw2, hw3]; decide
  have hLen1 : ¬ (inv.dataLen < 1) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt
    have := UInt64.le_iff_toNat_le.mp hLen
    have : (1 : UInt64).toNat = 1 := rfl
    have : (10 : UInt64).toNat = 10 := rfl
    omega
  have hLen10 : ¬ (inv.dataLen < 10) := fun hlt => by
    have := UInt64.lt_iff_toNat_lt.mp hlt
    have := UInt64.le_iff_toNat_le.mp hLen
    omega
  unfold defaultCpiHandler at hOk
  simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
    show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
  by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
      mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
      !memEq32 mem src.dataPtr mint.keyPtr) = true
  · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
  simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
      cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
      memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
      (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
      memEq32 mem src.dataPtr dst.dataPtr)) = true
  · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
  simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
  · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
  simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
      !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr && memReadU32 mem (src.dataPtr + 72) == 1 &&
        memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide
            (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
  · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
  simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
  by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
  · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
  simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
    memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
  let m0 := if isDel then
      let newDel := memReadU64 mem (src.dataPtr + 121) - amt
      let md := memWriteU64 mem (src.dataPtr + 121) newDel
      if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
    else mem
  let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
  let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
  let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
  change (if dstAmt + amt < dstAmt then (1, mem)
    else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
      if (decide (memReadU64 m2 src.lamportsPtr < amt) || decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2
          dst.lamportsPtr)) = true then (1, mem)
      else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt)) dst.lamportsPtr
          (memReadU64 m2 dst.lamportsPtr + amt))
    else (0, m2)) = (0, mem') at hOk
  by_cases hOv : dstAmt + amt < dstAmt
  · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
  · by_cases hNat : (memReadU32 mem (src.dataPtr + 109) != 0) = true
    · simp -zeta only [hOv, hNat, ↓reduceIte] at hOk
      by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) ||
          decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
      · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
      · simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
        injection hOk with _ hm'
        rw [← hm']
        unfold splTransferResultMem splBalanceMem splDelegateMem
        rw [ite_eq_left hNat]
    · simp -zeta only [hOv, hNat, Bool.false_eq_true, ↓reduceIte] at hOk
      injection hOk with _ hm'
      rw [← hm']
      unfold splTransferResultMem splBalanceMem splDelegateMem
      rw [ite_eq_right hNat]

/-- Byte spans touched by a distinct-account transfer, with their no-wrap and disjointness facts. -/
structure SplHandlerGeom (src dst : CpiAccountInfo) : Prop where
  srcData : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64
  dstData : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64
  srcLam : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  dstLam : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64
  sd : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8
  slSrc : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 65
  slDst : spansDisjoint src.lamportsPtr 8 (dst.dataPtr + 64) 8
  dlSrc : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 65
  dlDst : spansDisjoint dst.lamportsPtr 8 (dst.dataPtr + 64) 8
  ll : spansDisjoint src.lamportsPtr 8 dst.lamportsPtr 8

/-- The authority spends a delegated allowance (it is not the owner and the allowance covers `amt`). -/
def DelegateSpend (mem : UInt64 → UInt8) (src auth : CpiAccountInfo) (amt : UInt64) : Prop :=
  memEq32 mem (src.dataPtr + 32) auth.keyPtr = false ∧ memReadU32 mem (src.dataPtr + 72) = 1 ∧
  memEq32 mem (src.dataPtr + 76) auth.keyPtr = true ∧ amt ≤ memReadU64 mem (src.dataPtr + 121)

private theorem srcData_offsets {P : UInt64} (h : (P + 64).toNat + 65 ≤ 2 ^ 64) :
    (P + 72).toNat = (P + 64).toNat + 8 ∧ (P + 121).toNat = (P + 64).toNat + 57 := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h57 : (57 : UInt64).toNat = 57 := rfl
  have e72 : P + 72 = P + 64 + 8 := by rw [u64_add_assoc]; rfl
  have e121 : P + 121 = P + 64 + 57 := by rw [u64_add_assoc]; rfl
  constructor
  · rw [e72, u64_add_toNat_noWrap (by omega), h8]
  · rw [e121, u64_add_toNat_noWrap (by omega), h57]

private theorem memReadU64_congr {m1 m2 : UInt64 → UInt8} {p : UInt64} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x, inSpan p 8 x → m1 x = m2 x) : memReadU64 m1 p = memReadU64 m2 p :=
  readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m1 }) (s2 := { SvmState.empty with mem := m2 })
    hNW h

theorem splDelegateMem_frame {mem : UInt64 → UInt8} {src auth : CpiAccountInfo} {amt : UInt64}
    (hSrc : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) :
    ∀ x, ¬ inSpan (src.dataPtr + 121) 8 x → ¬ inSpanNat (src.dataPtr + 72) 36 x →
      splDelegateMem mem src auth amt x = mem x := by
  intro x h121 h72
  obtain ⟨o72, o121⟩ := srcData_offsets hSrc
  have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by omega
  have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by omega
  unfold splDelegateMem
  dsimp only
  split
  · split
    · rw [memZeroBytes_outside _ _ x 36 h72NW h72, memWriteU64_outside mem _ x _ h121NW h121]
    · exact memWriteU64_outside mem _ x _ h121NW h121
  · rfl

theorem splDelegateMem_noDelegate {mem : UInt64 → UInt8} {src auth : CpiAccountInfo} {amt : UInt64}
    (h : ¬ DelegateSpend mem src auth amt) : splDelegateMem mem src auth amt = mem := by
  unfold splDelegateMem
  dsimp only
  have : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)) = false := by
    refine Bool.eq_false_iff.mpr (fun hc => h ?_)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  rw [this]
  simp

private theorem delegate_cond {mem : UInt64 → UInt8} {src auth : CpiAccountInfo} {amt : UInt64}
    (h : DelegateSpend mem src auth amt) :
    (!memEq32 mem (src.dataPtr + 32) auth.keyPtr && (memReadU32 mem (src.dataPtr + 72) == 1) &&
      memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)) = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [h1, h2, h3, h4]

theorem splDelegateMem_amount {mem : UInt64 → UInt8} {src auth : CpiAccountInfo} {amt : UInt64}
    (hSrc : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (h : DelegateSpend mem src auth amt) :
    memReadU64 (splDelegateMem mem src auth amt) (src.dataPtr + 121) =
      memReadU64 mem (src.dataPtr + 121) - amt := by
  obtain ⟨o72, o121⟩ := srcData_offsets hSrc
  have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by omega
  have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by omega
  unfold splDelegateMem
  dsimp only
  rw [ite_eq_left (delegate_cond h)]
  split
  · rw [memReadU64_congr h121NW (m2 := memWriteU64 mem (src.dataPtr + 121) (memReadU64 mem (src.dataPtr + 121) - amt))
      (fun x hx => memZeroBytes_outside _ _ x 36 h72NW (fun hin => by
              unfold inSpan at hx
              unfold inSpanNat at hin
              omega)),
      memReadU64_writeU64_same]
  · rw [memReadU64_writeU64_same]

theorem splDelegateMem_clears {mem : UInt64 → UInt8} {src auth : CpiAccountInfo} {amt : UInt64}
    (h : DelegateSpend mem src auth amt) (hZero : memReadU64 mem (src.dataPtr + 121) - amt = 0) :
    ∀ x, inSpanNat (src.dataPtr + 72) 36 x → splDelegateMem mem src auth amt x = 0 := by
  intro x hx
  unfold splDelegateMem
  dsimp only
  rw [ite_eq_left (delegate_cond h), ite_eq_left (by rw [hZero]; rfl)]
  exact memZeroBytes_inside _ _ x 36 hx

private theorem disj_sub {a la b lb c lc : UInt64} (h : spansDisjoint a la b lb) (hc : b.toNat ≤ c.toNat)
    (hlc : c.toNat + lc.toNat ≤ b.toNat + lb.toNat) : spansDisjoint a la c lc := by
  unfold spansDisjoint at h ⊢
  omega

private theorem SplHandlerGeom.s64 {src dst : CpiAccountInfo} (g : SplHandlerGeom src dst) :
    (src.dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by
  have := g.srcData
  omega

/-- The 8-byte balance spans are pairwise disjoint from the lamport spans and from each other. -/
private theorem SplHandlerGeom.eight {src dst : CpiAccountInfo} (g : SplHandlerGeom src dst) :
    spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 ∧
    spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 8 ∧
    spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 8 := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have := g.sd
    unfold spansDisjoint at this ⊢
    omega
  · exact disj_sub g.slSrc (Nat.le_refl _) (by omega)
  · exact disj_sub g.dlSrc (Nat.le_refl _) (by omega)

theorem splTransferResultMem_agrees {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) :
    ∀ x, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x → ¬ inSpan src.lamportsPtr 8 x →
      ¬ inSpan dst.lamportsPtr 8 x →
      splTransferResultMem mem src dst auth amt x = splDelegateMem mem src auth amt x := by
  intro x hS hD hSL hDL
  unfold splTransferResultMem splBalanceMem
  try dsimp only
  split
  · rw [memWriteU64_outside _ _ x _ g.dstLam hDL, memWriteU64_outside _ _ x _ g.srcLam hSL,
      memWriteU64_outside _ _ x _ g.dstData hD, memWriteU64_outside _ _ x _ g.s64 hS]
  · rw [memWriteU64_outside _ _ x _ g.dstData hD, memWriteU64_outside _ _ x _ g.s64 hS]

theorem splTransferResultMem_srcAmount {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) :
    memReadU64 (splTransferResultMem mem src dst auth amt) (src.dataPtr + 64) =
      memReadU64 mem (src.dataPtr + 64) - amt := by
  obtain ⟨hSD, hSLS, hDLS⟩ := g.eight
  have hDS : spansDisjoint (dst.dataPtr + 64) 8 (src.dataPtr + 64) 8 := hSD.symm
  unfold splTransferResultMem splBalanceMem
  try dsimp only
  split
  · rw [memReadU64_writeU64_disjoint _ _ _ _ g.dstLam g.s64 hDLS,
      memReadU64_writeU64_disjoint _ _ _ _ g.srcLam g.s64 hSLS,
      memReadU64_writeU64_disjoint _ _ _ _ g.dstData g.s64 hDS, memReadU64_writeU64_same]
  · rw [memReadU64_writeU64_disjoint _ _ _ _ g.dstData g.s64 hDS, memReadU64_writeU64_same]

private theorem m0_read_dst {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) :
    memReadU64 (splDelegateMem mem src auth amt) (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) := by
  obtain ⟨o72, o121⟩ := srcData_offsets g.srcData
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  refine memReadU64_congr g.dstData fun x hx => splDelegateMem_frame g.srcData x ?_ ?_
  · intro hin
    exact not_inSpan_of_spansDisjoint g.sd hx (by unfold inSpan at hin ⊢; omega)
  · intro hin
    exact not_inSpan_of_spansDisjoint g.sd hx (by unfold inSpanNat at hin; unfold inSpan; omega)

theorem splTransferResultMem_dstAmount {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) :
    memReadU64 (splTransferResultMem mem src dst auth amt) (dst.dataPtr + 64) =
      memReadU64 mem (dst.dataPtr + 64) + amt := by
  obtain ⟨hSD, hSLS, hDLS⟩ := g.eight
  have hDLD := g.dlDst
  have hSLD := g.slDst
  have hM1 : memReadU64 (memWriteU64 (splDelegateMem mem src auth amt) (src.dataPtr + 64)
      (memReadU64 mem (src.dataPtr + 64) - amt)) (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) := by
    rw [memReadU64_writeU64_disjoint _ _ _ _ g.s64 g.dstData hSD, m0_read_dst g]
  unfold splTransferResultMem splBalanceMem
  try dsimp only
  split
  · rw [memReadU64_writeU64_disjoint _ _ _ _ g.dstLam g.dstData hDLD,
      memReadU64_writeU64_disjoint _ _ _ _ g.srcLam g.dstData hSLD, memReadU64_writeU64_same, hM1]
  · rw [memReadU64_writeU64_same, hM1]

theorem splBalanceMem_lamports {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) :
    ∀ x, inSpan src.lamportsPtr 8 x ∨ inSpan dst.lamportsPtr 8 x → splBalanceMem mem src dst auth amt x = mem x := by
  obtain ⟨hSD, hSLS, hDLS⟩ := g.eight
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  obtain ⟨o72, o121⟩ := srcData_offsets g.srcData
  intro x hx
  have hS : ¬ inSpan (src.dataPtr + 64) 8 x := by
    rcases hx with hx | hx
    · exact not_inSpan_of_spansDisjoint hSLS.symm hx
    · exact not_inSpan_of_spansDisjoint hDLS.symm hx
  have hD : ¬ inSpan (dst.dataPtr + 64) 8 x := by
    rcases hx with hx | hx
    · exact not_inSpan_of_spansDisjoint g.slDst.symm hx
    · exact not_inSpan_of_spansDisjoint g.dlDst.symm hx
  have h65x : ¬ inSpan (src.dataPtr + 64) 65 x := by
    rcases hx with hx | hx
    · exact not_inSpan_of_spansDisjoint g.slSrc.symm hx
    · exact not_inSpan_of_spansDisjoint g.dlSrc.symm hx
  unfold splBalanceMem
  try dsimp only
  rw [memWriteU64_outside _ _ x _ g.dstData hD, memWriteU64_outside _ _ x _ g.s64 hS]
  exact splDelegateMem_frame g.srcData x (fun hin => h65x (by unfold inSpan at hin ⊢; omega))
    (fun hin => h65x (by unfold inSpanNat at hin; unfold inSpan; omega))

theorem splTransferResultMem_srcLamports {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) (hNat : (memReadU32 mem (src.dataPtr + 109) != 0) = true) :
    memReadU64 (splTransferResultMem mem src dst auth amt) src.lamportsPtr =
      memReadU64 mem src.lamportsPtr - amt := by
  unfold splTransferResultMem
  try dsimp only
  rw [ite_eq_left hNat, memReadU64_writeU64_disjoint _ _ _ _ g.dstLam g.srcLam g.ll.symm, memReadU64_writeU64_same,
    memReadU64_congr g.srcLam (m2 := mem) (fun x hx => splBalanceMem_lamports g x (Or.inl hx))]

theorem splTransferResultMem_dstLamports {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) (hNat : (memReadU32 mem (src.dataPtr + 109) != 0) = true) :
    memReadU64 (splTransferResultMem mem src dst auth amt) dst.lamportsPtr =
      memReadU64 mem dst.lamportsPtr + amt := by
  unfold splTransferResultMem
  try dsimp only
  rw [ite_eq_left hNat, memReadU64_writeU64_same,
    memReadU64_congr g.dstLam (m2 := mem) (fun x hx => splBalanceMem_lamports g x (Or.inr hx))]

theorem splTransferResultMem_lamportsKept {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) (hNat : (memReadU32 mem (src.dataPtr + 109) != 0) = false) :
    ∀ x, inSpan src.lamportsPtr 8 x ∨ inSpan dst.lamportsPtr 8 x →
      splTransferResultMem mem src dst auth amt x = mem x := by
  intro x hx
  unfold splTransferResultMem
  try dsimp only
  rw [ite_eq_right (by rw [hNat]; exact Bool.false_ne_true)]
  exact splBalanceMem_lamports g x hx

private theorem SplHandlerGeom.notWritten {src dst : CpiAccountInfo} (g : SplHandlerGeom src dst) {x : UInt64}
    (hx : inSpanNat (src.dataPtr + 72) 57 x) :
    ¬ inSpan (src.dataPtr + 64) 8 x ∧ ¬ inSpan (dst.dataPtr + 64) 8 x ∧ ¬ inSpan src.lamportsPtr 8 x ∧
      ¬ inSpan dst.lamportsPtr 8 x := by
  obtain ⟨o72, o121⟩ := srcData_offsets g.srcData
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h65x : inSpan (src.dataPtr + 64) 65 x := by unfold inSpanNat at hx; unfold inSpan; omega
  refine ⟨fun hin => ?_, fun hin => not_inSpan_of_spansDisjoint g.sd hin h65x,
    not_inSpan_of_spansDisjoint g.slSrc h65x, not_inSpan_of_spansDisjoint g.dlSrc h65x⟩
  unfold inSpanNat at hx
  unfold inSpan at hin
  omega

theorem splDelegateMem_keeps {mem : UInt64 → UInt8} {src auth : CpiAccountInfo} {amt : UInt64}
    (hSrc : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64) (h : DelegateSpend mem src auth amt)
    (hNZ : memReadU64 mem (src.dataPtr + 121) - amt ≠ 0) :
    ∀ x, inSpanNat (src.dataPtr + 72) 36 x → splDelegateMem mem src auth amt x = mem x := by
  intro x hx
  obtain ⟨o72, o121⟩ := srcData_offsets hSrc
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by omega
  unfold splDelegateMem
  dsimp only
  rw [ite_eq_left (delegate_cond h), ite_eq_right (by simpa using hNZ)]
  exact memWriteU64_outside mem _ x _ h121NW (fun hin => by unfold inSpan at hin; unfold inSpanNat at hx; omega)

theorem splTransferResultMem_frame {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) :
    ∀ x, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x → ¬ inSpan src.lamportsPtr 8 x →
      ¬ inSpan dst.lamportsPtr 8 x → splTransferResultMem mem src dst auth amt x = mem x := by
  obtain ⟨o72, o121⟩ := srcData_offsets g.srcData
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h65 : (65 : UInt64).toNat = 65 := rfl
  intro x h65x hD hSL hDL
  rw [splTransferResultMem_agrees g x (fun hin => h65x (by unfold inSpan at hin ⊢; omega)) hD hSL hDL]
  exact splDelegateMem_frame g.srcData x (fun hin => h65x (by unfold inSpan at hin ⊢; omega))
    (fun hin => h65x (by unfold inSpanNat at hin; unfold inSpan; omega))

private theorem result_eq_m0 {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) {x : UInt64} (hx : inSpanNat (src.dataPtr + 72) 57 x) :
    splTransferResultMem mem src dst auth amt x = splDelegateMem mem src auth amt x := by
  obtain ⟨h1, h2, h3, h4⟩ := g.notWritten hx
  exact splTransferResultMem_agrees g x h1 h2 h3 h4

theorem splTransferResultMem_delegateAmount {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo}
    {amt : UInt64} (g : SplHandlerGeom src dst) (h : DelegateSpend mem src auth amt) :
    memReadU64 (splTransferResultMem mem src dst auth amt) (src.dataPtr + 121) =
      memReadU64 mem (src.dataPtr + 121) - amt := by
  obtain ⟨o72, o121⟩ := srcData_offsets g.srcData
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hSrcNW := g.srcData
  have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by omega
  rw [memReadU64_congr h121NW (m2 := splDelegateMem mem src auth amt) (fun x hx =>
    result_eq_m0 g (by unfold inSpan at hx; unfold inSpanNat; omega))]
  exact splDelegateMem_amount g.srcData h

theorem splTransferResultMem_noDelegate {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo} {amt : UInt64}
    (g : SplHandlerGeom src dst) (h : ¬ DelegateSpend mem src auth amt) :
    ∀ x, inSpanNat (src.dataPtr + 72) 57 x → splTransferResultMem mem src dst auth amt x = mem x := by
  intro x hx
  rw [result_eq_m0 g hx, splDelegateMem_noDelegate h]

theorem splTransferResultMem_delegateCleared {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo}
    {amt : UInt64} (g : SplHandlerGeom src dst) (h : DelegateSpend mem src auth amt)
    (hZero : memReadU64 mem (src.dataPtr + 121) - amt = 0) :
    ∀ x, inSpanNat (src.dataPtr + 72) 36 x → splTransferResultMem mem src dst auth amt x = 0 := by
  intro x hx
  rw [result_eq_m0 g (by unfold inSpanNat at hx ⊢; omega)]
  exact splDelegateMem_clears h hZero x hx

theorem splTransferResultMem_delegateKept {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo}
    {amt : UInt64} (g : SplHandlerGeom src dst) (h : DelegateSpend mem src auth amt)
    (hNZ : memReadU64 mem (src.dataPtr + 121) - amt ≠ 0) :
    ∀ x, inSpanNat (src.dataPtr + 72) 36 x → splTransferResultMem mem src dst auth amt x = mem x := by
  intro x hx
  rw [result_eq_m0 g (by unfold inSpanNat at hx ⊢; omega)]
  exact splDelegateMem_keeps g.srcData h hNZ x hx

theorem splTransferResultMem_statusKept {mem : UInt64 → UInt8} {src dst auth : CpiAccountInfo}
    {amt : UInt64} (g : SplHandlerGeom src dst) :
    ∀ x, inSpan (src.dataPtr + 108) 13 x → splTransferResultMem mem src dst auth amt x = mem x := by
  obtain ⟨o72, o121⟩ := srcData_offsets g.srcData
  have h13 : (13 : UInt64).toNat = 13 := rfl
  have h108 : (src.dataPtr + 108).toNat = (src.dataPtr + 72).toNat + 36 := by
    have e : src.dataPtr + 108 = src.dataPtr + 72 + 36 := by rw [u64_add_assoc]; rfl
    have h36 : (36 : UInt64).toNat = 36 := rfl
    rw [e, u64_add_toNat_noWrap (by have := g.srcData; omega), h36]
  intro x hx
  unfold inSpan at hx
  rw [result_eq_m0 g (by unfold inSpanNat; omega)]
  exact splDelegateMem_frame g.srcData x (fun hin => by unfold inSpan at hin; omega)
    (fun hin => by unfold inSpanNat at hin; omega)

/-- Exact effect of a successful distinct-account `TransferChecked` on `mem'`. -/
def SplDistinctEffect (mem mem' : UInt64 → UInt8) (src dst auth : CpiAccountInfo) (amt : UInt64) : Prop :=
  amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
  (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
  memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
  memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
  (DelegateSpend mem src auth amt →
    memReadU64 mem' (src.dataPtr + 121) = memReadU64 mem (src.dataPtr + 121) - amt) ∧
  (¬ DelegateSpend mem src auth amt → ∀ x, inSpanNat (src.dataPtr + 72) 57 x → mem' x = mem x) ∧
  (DelegateSpend mem src auth amt → memReadU64 mem (src.dataPtr + 121) - amt = 0 →
    ∀ x, inSpanNat (src.dataPtr + 72) 36 x → mem' x = 0) ∧
  (DelegateSpend mem src auth amt → memReadU64 mem (src.dataPtr + 121) - amt ≠ 0 →
    ∀ x, inSpanNat (src.dataPtr + 72) 36 x → mem' x = mem x) ∧
  ((memReadU32 mem (src.dataPtr + 109) != 0) = true →
    memReadU64 mem' src.lamportsPtr = memReadU64 mem src.lamportsPtr - amt ∧
    memReadU64 mem' dst.lamportsPtr = memReadU64 mem dst.lamportsPtr + amt) ∧
  ((memReadU32 mem (src.dataPtr + 109) != 0) = false →
    ∀ x, inSpan src.lamportsPtr 8 x ∨ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
  (∀ x, inSpan (src.dataPtr + 108) 13 x → mem' x = mem x) ∧
  (∀ x, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x → ¬ inSpan src.lamportsPtr 8 x →
    ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x)

/-- **Handler-level full-coverage `TransferChecked` spec.** Every successful SPL v1 `TransferChecked`
    run of `defaultCpiHandler` is either a self-transfer (`mem' = mem`) or a distinct-account
    transfer whose post-memory is exactly `splTransferResultMem`, with debit/credit, delegate
    decrement (cleared at zero), native-wSOL lamport sync and an exact write frame. -/
theorem spl_transfer_checked_handler_spec
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hGeom : memEq32 mem src.keyPtr dst.keyPtr = false → SplHandlerGeom src dst)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    (memEq32 mem src.keyPtr dst.keyPtr = true ∧ mem' = mem) ∨
    (memEq32 mem src.keyPtr dst.keyPtr = false ∧
      mem' = splTransferResultMem mem src dst auth (memReadU64 mem (inv.dataPtr + 1)) ∧
      SplDistinctEffect mem mem' src dst auth (memReadU64 mem (inv.dataPtr + 1))) := by
  have hBase := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp
    hInfos hOk
  by_cases hs : memEq32 mem src.keyPtr dst.keyPtr = true
  · exact Or.inl ⟨hs, hBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs⟩
  · have hs' : memEq32 mem src.keyPtr dst.keyPtr = false := Bool.eq_false_iff.mpr hs
    refine Or.inr ⟨hs', ?_⟩
    have g := hGeom hs'
    have hRes := splTransfer_handler_result mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hs' hOk
    refine ⟨hRes, ?_⟩
    have hFull := SplTokenSpecs.defaultCpiHandler_splTransferChecked_full mem mem' inv src mint dst auth rest hProg
        hLen hOp
      hInfos hs' g.srcData g.dstData g.srcLam g.dstLam g.sd g.slSrc g.slDst g.dlSrc g.dlDst hOk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAmtLe, hNoOv, _⟩ := hFull
    subst hRes
    refine ⟨hAmtLe, hNoOv, splTransferResultMem_srcAmount g, splTransferResultMem_dstAmount g,
      splTransferResultMem_delegateAmount g, splTransferResultMem_noDelegate g, fun h hz =>
        splTransferResultMem_delegateCleared g h hz, fun h hnz => splTransferResultMem_delegateKept g h hnz,
      fun hNat => ⟨splTransferResultMem_srcLamports g hNat, splTransferResultMem_dstLamports g hNat⟩,
      fun hNat => splTransferResultMem_lamportsKept g hNat, splTransferResultMem_statusKept g,
      splTransferResultMem_frame g⟩

/-! ### 7. Full-coverage state-level `TransferChecked` spec (signed and unsigned) -/

/-- Serialized geometry of a classic SPL transfer, without any distinctness requirement. -/
structure TransferGeometry (s : SvmState) (token src mint dst authority : AccountView) : Prop where
  tokenLo : ACC_MEM_LO.toNat ≤ token.toNat
  tokenEnd : token.toNat + 88 < 2 ^ 64
  tokenId : accKey s token = splTokenProgId
  srcLo : ACC_MEM_LO.toNat ≤ src.toNat
  srcEnd : src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
  dstLo : ACC_MEM_LO.toNat ≤ dst.toNat
  dstEnd : dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat + 10240 < 2 ^ 64
  mintLo : ACC_MEM_LO.toNat ≤ mint.toNat
  mintEnd : mint.toNat + 170 < 2 ^ 64
  authorityLo : ACC_MEM_LO.toNat ≤ authority.toNat
  authorityEnd : authority.toNat + 88 < 2 ^ 64

/-- Every `AgaveAuto.TransferContext` is a `TransferGeometry` plus distinctness and disjointness. -/
theorem TransferGeometry.of_context {s : SvmState} {token src mint dst authority : AccountView}
    (ctx : AgaveAuto.TransferContext s token src mint dst authority) :
    TransferGeometry s token src mint dst authority ∧ accKey s src ≠ accKey s dst ∧
      spansDisjoint src 253 dst 253 :=
  ⟨⟨ctx.tokenLo, ctx.tokenEnd, ctx.tokenId, ctx.srcLo, ctx.srcEnd, ctx.dstLo, ctx.dstEnd, ctx.mintLo,
    ctx.mintEnd, ctx.authorityLo, ctx.authorityEnd⟩, ctx.distinct, ctx.disjoint⟩

/-- Post-state effect of one successful classic SPL `TransferChecked` CPI: the account frame, and
    either an exact no-op (self-transfer) or an exact debit/credit (distinct accounts). -/
def SplTransferEffect (src dst : AccountView) (amt : UInt64) (s t : SvmState) : Prop :=
  MemStackOr s t (AgaveAuto.transferWrites src dst) ∧
  ((accKey s src = accKey s dst ∧ splBalance t src = splBalance s src ∧ splBalance t dst = splBalance s dst) ∨
   (accKey s src ≠ accKey s dst ∧ amt.toNat ≤ (splBalance s src).toNat ∧
    (splBalance s dst).toNat + amt.toNat < 2 ^ 64 ∧
    splBalance t src = splBalance s src - amt ∧ splBalance t dst = splBalance s dst + amt))

/-- Privileges of an unsigned transfer, unconditionally (also for self-transfers): writable source and
    destination, and the authority was a transaction signer. -/
def SplTransferPrivileges (s : SvmState) (src dst authority : AccountView) : Prop :=
  s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    s.mem (authority + ABI.accIsSignerOffset) ≠ 0

/-- Privileges of a PDA-signed transfer, unconditionally: writable accounts, and an authority that did not
    sign is the exact off-curve PDA derived from the seeds. -/
def SplSignedPrivileges (s : SvmState) (src dst authority : AccountView) (tag : UInt32) (seed : Ptr)
    (bump : UInt8) : Prop :=
  s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    (s.mem (authority + ABI.accIsSignerOffset) = 0 →
      pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
        pubkeyToBytes (accKey s authority) ∧ ConcreteIsOffCurvePda (accKey s authority))

/-- **State-level post-facts of one successful classic SPL `TransferChecked` CPI** (signed or unsigned),
    for arbitrary (native, delegated, self or distinct) accounts: the `SplTransferEffect`, the general
    footprint (delegate allowance `data[64,129)` and native-wSOL lamport bytes included), the pre-state
    `SplSelfPre` facts, the post-state token-account fields, and (distinct accounts only) the
    owner-or-delegate authorization and the `is_native` agreement of source and destination. -/
structure SplTransferPostGen (s t : SvmState) (src mint dst authority : AccountView) (amt : UInt64) :
    Prop where
  effect : SplTransferEffect src dst amt s t
  frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTokenSpecs.SplTransferFootprintGen src dst x →
    t.mem x = s.mem x
  tight : s.readU32 (AccountView.dataPtr src + 72) = 0 →
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ SplTokenSpecs.SplTransferFootprintTight src dst x →
      t.mem x = s.mem x
  pre : SplSelfPre s src mint dst
  srcOwner : accOwner t src = splTokenProgId
  dstOwner : accOwner t dst = splTokenProgId
  srcLen : t.readU64 (src + ABI.accDataLenOffset) = 165
  dstLen : t.readU64 (dst + ABI.accDataLenOffset) = 165
  srcMint : splMint t src = accKey s mint
  dstMint : splMint t dst = accKey s mint
  srcOwnerKept : splOwner t src = splOwner s src
  dstOwnerKept : splOwner t dst = splOwner s dst
  srcState : splState t src = 1
  dstState : splState t dst = 1
  srcNative : t.readU32 (AccountView.dataPtr src + 109) = s.readU32 (AccountView.dataPtr src + 109)
  dstNative : t.readU32 (AccountView.dataPtr dst + 109) = s.readU32 (AccountView.dataPtr dst + 109)
  dstDelegate : t.readU32 (AccountView.dataPtr dst + 72) = s.readU32 (AccountView.dataPtr dst + 72)
  srcNoDelegate : s.readU32 (AccountView.dataPtr src + 72) = 0 → t.readU32 (AccountView.dataPtr src + 72) = 0
  distinct : accKey s src ≠ accKey s dst →
    (splOwner s src = accKey s authority ∨ s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    ((s.readU32 (AccountView.dataPtr src + 109) != 0) = (s.readU32 (AccountView.dataPtr dst + 109) != 0))

private theorem splBalance_eq_of_above {s t : SvmState} {a : AccountView} (hLo : ACC_MEM_LO.toNat ≤ a.toNat)
    (hNW : a.toNat + 88 + 72 ≤ 2 ^ 64) (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) :
    splBalance t a = splBalance s a := by
  have hOff : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl
  have hD := dataPtr_toNat_of_lt (a := a) (by omega)
  unfold splBalance
  refine u64_eq_abv _ ?_ ?_ hAbv
  · rw [u64_add_toNat_noWrap (by omega), hOff, hD]; omega
  · rw [u64_add_toNat_noWrap (by omega), hOff, hD]; omega

private theorem frame_of_above {s t : SvmState} {W : Ptr → Prop}
    (hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → t.mem x = s.mem x)
    (hW : ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → W x) : MemStackOr s t W := by
  intro x hx
  have h1 : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
  have h2 : ¬ W x := fun h => hx (Or.inr h)
  exact hAbv x (Nat.le_of_not_lt (fun h => h2 (hW x h))) h2

private theorem symFrame_of_above {s t : SvmState} {W : Ptr → Prop} {spent : UInt64}
    (hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ W x → t.mem x = s.mem x)
    (hW : ∀ x : UInt64, x.toNat < ACC_MEM_LO.toNat → W x) (room : spent.toNat ≤ s.stackSp.toNat)
    (sp : t.stackSp = s.stackSp - spent) (slot : t.slot = s.slot) : SymExec.SymFrame W s t :=
  ⟨fun x hx => hAbv x (Nat.le_of_not_lt fun h => hx (Or.inr (hW x h))) (fun h => hx (Or.inr h)),
    by rw [sp, u64_sub_toNat_noWrap room]; omega, slot⟩

private theorem transferWrites_low (src dst : AccountView) (x : UInt64) (h : x.toNat < ACC_MEM_LO.toNat) :
    AgaveAuto.transferWrites src dst x := Or.inl h

/-- A transfer, in either branch, conserves the combined token balance of source and destination. -/
theorem SplTransferEffect.conserves {src dst : AccountView} {amt : UInt64} {s t : SvmState}
    (h : SplTransferEffect src dst amt s t) :
    (splBalance t src).toNat + (splBalance t dst).toNat = (splBalance s src).toNat + (splBalance s dst).toNat := by
  obtain ⟨-, ⟨-, hs, hd⟩ | ⟨-, hLe, hNo, hs, hd⟩⟩ := h
  · rw [hs, hd]
  · rw [hs, hd, u64_sub_toNat_noWrap hLe, u64_add_toNat_noWrap hNo]
    omega

/-- The frame of a transfer leaves every address outside the stack and the transfer footprint alone. -/
theorem SplTransferEffect.frame {src dst : AccountView} {amt : UInt64} {s t : SvmState}
    (h : SplTransferEffect src dst amt s t) {x : UInt64} (hx : STACK_MEM_HI.toNat ≤ x.toNat)
    (hLo : ACC_MEM_LO.toNat ≤ x.toNat) (hOut : ¬ SplTokenSpecs.SplTransferFootprintGen src dst x) :
    t.mem x = s.mem x :=
  h.1 x (fun hn => hn.elim (fun h => absurd h (Nat.not_lt_of_ge hx))
    (fun hw => hw.elim (fun h => absurd h (Nat.not_lt_of_ge hLo)) hOut))

private theorem splMint_eq_readPubkey (s : SvmState) (a : AccountView) :
    splMint s a = readPubkey s (AccountView.dataPtr a) := by
  unfold splMint SPL_TOKEN_MINT_OFF; rw [u64_add_0]

/-- The self-transfer branch keeps token-account fields that the transfer would otherwise touch. -/
private theorem self_post_keeps {s t : SvmState} {src dst : AccountView}
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcNW : src.toNat + 253 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 253 < 2 ^ 64)
    (hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) :
    splOwner t src = splOwner s src ∧ splOwner t dst = splOwner s dst ∧
    t.readU32 (AccountView.dataPtr src + 109) = s.readU32 (AccountView.dataPtr src + 109) ∧
    t.readU32 (AccountView.dataPtr dst + 109) = s.readU32 (AccountView.dataPtr dst + 109) ∧
    t.readU32 (AccountView.dataPtr dst + 72) = s.readU32 (AccountView.dataPtr dst + 72) ∧
    t.readU32 (AccountView.dataPtr src + 72) = s.readU32 (AccountView.dataPtr src + 72) := by
  have hSD := dataPtr_toNat_of_lt (a := src) (by omega)
  have hDD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hS32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by rw [ptr_add 32 32 (by omega), hSD]
  have hD32 : (AccountView.dataPtr dst + 32).toNat = dst.toNat + 120 := by rw [ptr_add 32 32 (by omega), hDD]
  have hS72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by rw [ptr_add 72 72 (by omega), hSD]
  have hD72 : (AccountView.dataPtr dst + 72).toNat = dst.toNat + 160 := by rw [ptr_add 72 72 (by omega), hDD]
  have hS109 : (AccountView.dataPtr src + 109).toNat = src.toNat + 197 := by
    rw [ptr_add 109 109 (by omega), hSD]
  have hD109 : (AccountView.dataPtr dst + 109).toNat = dst.toNat + 197 := by
    rw [ptr_add 109 109 (by omega), hDD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold splOwner SPL_TOKEN_OWNER_OFF; exact pk_eq_abv _ (by omega) (by omega) hAbv
  · unfold splOwner SPL_TOKEN_OWNER_OFF; exact pk_eq_abv _ (by omega) (by omega) hAbv
  · exact u32_eq_abv _ (by omega) (by omega) hAbv
  · exact u32_eq_abv _ (by omega) (by omega) hAbv
  · exact u32_eq_abv _ (by omega) (by omega) hAbv
  · exact u32_eq_abv _ (by omega) (by omega) hAbv

/-- A self-transfer leaves memory above `ACC_MEM_LO` untouched, so every post-fact is a pre-fact. -/
private theorem postGen_of_self {s t : SvmState} {src mint dst authority : AccountView} {amt : UInt64}
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcNW : src.toNat + 253 < 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 253 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hSelf : accKey s src = accKey s dst) (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x)
    (hPre : SplSelfPre s src mint dst) : SplTransferPostGen s t src mint dst authority amt := by
  obtain ⟨-, -, hSO, hDO, hSL, hDL, hSS, hDS, hSMt, hDMt⟩ :=
    SplSelfPre.of_above hSrcLo hSrcNW hDstLo hDstNW hMintLo hMintNW (fun x hx => (hMem x hx).symm) hPre
  obtain ⟨hOwS, hOwD, hN109S, hN109D, hD72D, hD72S⟩ := self_post_keeps hSrcLo hSrcNW hDstLo hDstNW hMem
  have hMk := key_eq_abv mint hMintLo (by omega) hMem
  exact ⟨⟨frame_of_above (fun x hx _ => hMem x hx) (transferWrites_low src dst), Or.inl ⟨hSelf,
    splBalance_eq_of_above hSrcLo (by omega) hMem, splBalance_eq_of_above hDstLo (by omega) hMem⟩⟩,
    fun x hx _ => hMem x hx, fun _ x hx _ => hMem x hx, hPre, hSO, hDO, hSL, hDL,
    (splMint_eq_readPubkey t src).trans (hSMt.trans hMk), (splMint_eq_readPubkey t dst).trans (hDMt.trans hMk),
    hOwS, hOwD, hSS, hDS, hN109S, hN109D, hD72D, fun h => hD72S.trans h, fun ne => absurd hSelf ne⟩

/-- **Full state-level unsigned SPL `TransferChecked` spec (`PostGen`).** One theorem for distinct accounts
    (exact debit/credit), self-transfers (exact no-op), delegated and native-wSOL sources: besides
    `SplTransferEffect` it exports `SplTransferPostGen` (mint/owner/state/delegate facts on both accounts, the
    owner-or-delegate authorization and the general footprint including the delegate allowance and native
    lamport bytes) and the unconditional `SplTransferPrivileges`. The stack pointer drops by 376. -/
theorem spl_transfer_checked_postgen_spec {s t : SvmState} {token src mint dst authority : AccountView}
    {amt : UInt64} {decimals : UInt8}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (geo : TransferGeometry s token src mint dst authority)
    (slots : accKey s src ≠ accKey s dst → spansDisjoint src 253 dst 253)
    (run : CPI.tokenTransferChecked token src mint dst authority amt decimals s = .ok () t) :
    SplTransferPostGen s t src mint dst authority amt ∧ SymExec.SymFrame (AgaveAuto.transferWrites src dst) s t ∧
      SplTransferPrivileges s src dst authority ∧ t.stackSp = s.stackSp - 376 ∧ t.slot = s.slot ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  have h376 : (376 : UInt64).toNat = 376 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hr := room.1
  have hSrcE := geo.srcEnd
  have hDstE := geo.dstEnd
  have hMintE := geo.mintEnd
  by_cases hSelf : accKey s src = accKey s dst
  · obtain ⟨sp, hh, hc, sl, hMem, hPre, hSig⟩ := tokenTransferChecked_self_ok policy rfl room.1 room.2
      geo.tokenLo geo.tokenEnd geo.tokenId geo.srcLo (by omega) geo.dstLo (by omega) geo.mintLo (by omega)
      geo.authorityLo geo.authorityEnd hSelf run
    exact ⟨postGen_of_self geo.srcLo (by omega) geo.dstLo (by omega) geo.mintLo (by omega) hSelf hMem hPre,
      symFrame_of_above (fun x hx _ => hMem x hx) (transferWrites_low src dst) (by omega) sp sl,
      ⟨hPre.1, hPre.2.1, hSig⟩, sp, sl, hh, hc⟩
  · have hSl := slots hSelf
    have h253 : (253 : UInt64).toNat = 253 := rfl
    have hDisj : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat := by
      unfold spansDisjoint at hSl; omega
    obtain ⟨sp, hh, hc, sl, hLe, hNo, hSrc, hDst, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw, hSS, hDS,
        hSN, hDN, hNEq, hDDel, hSDel, hSW, hDW, hSig, hFr, hFrT, hP1, hP2, hP3, hP4, hP5, hP6⟩ :=
      SplTokenSpecs.tokenTransferChecked_general_ok policy rfl room.1 room.2 geo.tokenLo geo.tokenEnd geo.tokenId
        geo.srcLo geo.srcEnd geo.dstLo geo.dstEnd geo.mintLo geo.mintEnd geo.authorityLo geo.authorityEnd hSelf
        hSl run
    have hSrcE' : src.toNat + 253 + 10240 < 2 ^ 64 := by rw [hP3, h165] at hSrcE; omega
    have hDstE' : dst.toNat + 253 + 10240 < 2 ^ 64 := by rw [hP4, h165] at hDstE; omega
    obtain ⟨-, -, rMintS, rMintD, -, -⟩ := SplTokenSpecs.splTransfer_post_reads_pk (s0 := s) (sPost := t)
      geo.srcLo hSrcE' geo.dstLo hDstE' hDisj hFr
    have hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ AgaveAuto.transferWrites src dst x →
        t.mem x = s.mem x := fun x hx hn => hFr x hx (fun h => hn (Or.inr h))
    exact ⟨⟨⟨frame_of_above hAbv (transferWrites_low src dst), Or.inr ⟨hSelf, hLe, hNo, hSrc, hDst⟩⟩, hFr, hFrT,
      ⟨hSW, hDW, hP1, hP2, hP3, hP4, hP5, hP6, (splMint_eq_readPubkey s src).symm.trans (rMintS.symm.trans hSM),
        (splMint_eq_readPubkey s dst).symm.trans (rMintD.symm.trans hDM)⟩,
      hSO, hDO, hSL, hDL, hSM, hDM, hSOw, hDOw, hSS, hDS, hSN, hDN, hDDel, hSDel, fun _ => ⟨hAuthD, hNEq⟩⟩,
      symFrame_of_above hAbv (transferWrites_low src dst) (by omega) sp sl, ⟨hSW, hDW, hSig⟩, sp, sl, hh, hc⟩

/-- **Full state-level PDA-signed SPL `TransferChecked` spec (`PostGen`)**: as
    `spl_transfer_checked_postgen_spec`, with `SplSignedPrivileges` and a stack drop of 448. -/
theorem spl_transfer_checked_signed_postgen_spec {s t : SvmState} {token src mint dst authority : AccountView}
    {amt : UInt64} {decimals bump : UInt8} {tag : UInt32} {seed : Ptr}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 449) (geo : TransferGeometry s token src mint dst authority)
    (seedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (seedEnd : seed.toNat + 32 < 2 ^ 64)
    (slots : accKey s src ≠ accKey s dst → spansDisjoint src 253 dst 253)
    (run : CPI.tokenTransferCheckedSigned token src mint dst authority amt decimals tag seed bump s = .ok () t) :
    SplTransferPostGen s t src mint dst authority amt ∧ SymExec.SymFrame (AgaveAuto.transferWrites src dst) s t ∧
      SplSignedPrivileges s src dst authority tag seed bump ∧ t.stackSp = s.stackSp - 448 ∧ t.slot = s.slot ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  have h448 : (448 : UInt64).toNat = 448 := rfl
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hr := room.1
  have hSrcE := geo.srcEnd
  have hDstE := geo.dstEnd
  have hMintE := geo.mintEnd
  by_cases hSelf : accKey s src = accKey s dst
  · obtain ⟨sp, hh, hc, sl, hMem, hPre, hSig⟩ := tokenTransferCheckedSigned_self_ok policy rfl room.1 room.2
      geo.tokenLo geo.tokenEnd geo.tokenId geo.srcLo (by omega) geo.dstLo (by omega) geo.mintLo (by omega)
      geo.authorityLo geo.authorityEnd seedLo seedEnd hSelf run
    exact ⟨postGen_of_self geo.srcLo (by omega) geo.dstLo (by omega) geo.mintLo (by omega) hSelf hMem hPre,
      symFrame_of_above (fun x hx _ => hMem x hx) (transferWrites_low src dst) (by omega) sp sl,
      ⟨hPre.1, hPre.2.1, hSig⟩, sp, sl, hh, hc⟩
  · have hSl := slots hSelf
    have h253 : (253 : UInt64).toNat = 253 := rfl
    have hDisj : src.toNat + 253 ≤ dst.toNat ∨ dst.toNat + 253 ≤ src.toNat := by
      unfold spansDisjoint at hSl; omega
    obtain ⟨sp, hh, hc, sl, hLe, hNo, hSrc, hDst, hSO, hDO, hSL, hDL, hSM, hDM, hAuthD, hSOw, hDOw, hSS, hDS,
        hSN, hDN, hNEq, hDDel, hSDel, hSW, hDW, hSig, hFr, hFrT, hP1, hP2, hP3, hP4, hP5, hP6⟩ :=
      SplTokenSpecs.tokenTransferCheckedSigned_general_ok_spec policy rfl room.1 room.2 geo.tokenLo geo.tokenEnd
        geo.tokenId geo.srcLo geo.srcEnd geo.dstLo geo.dstEnd geo.mintLo geo.mintEnd geo.authorityLo
        geo.authorityEnd seedLo seedEnd hSelf hSl run
    have hSrcE' : src.toNat + 253 + 10240 < 2 ^ 64 := by rw [hP3, h165] at hSrcE; omega
    have hDstE' : dst.toNat + 253 + 10240 < 2 ^ 64 := by rw [hP4, h165] at hDstE; omega
    obtain ⟨-, -, rMintS, rMintD, -, -⟩ := SplTokenSpecs.splTransfer_post_reads_pk (s0 := s) (sPost := t)
      geo.srcLo hSrcE' geo.dstLo hDstE' hDisj hFr
    have hAbv : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ AgaveAuto.transferWrites src dst x →
        t.mem x = s.mem x := fun x hx hn => hFr x hx (fun h => hn (Or.inr h))
    exact ⟨⟨⟨frame_of_above hAbv (transferWrites_low src dst), Or.inr ⟨hSelf, hLe, hNo, hSrc, hDst⟩⟩, hFr, hFrT,
      ⟨hSW, hDW, hP1, hP2, hP3, hP4, hP5, hP6, (splMint_eq_readPubkey s src).symm.trans (rMintS.symm.trans hSM),
        (splMint_eq_readPubkey s dst).symm.trans (rMintD.symm.trans hDM)⟩,
      hSO, hDO, hSL, hDL, hSM, hDM, hSOw, hDOw, hSS, hDS, hSN, hDN, hDDel, hSDel, fun _ => ⟨hAuthD, hNEq⟩⟩,
      symFrame_of_above hAbv (transferWrites_low src dst) (by omega) sp sl, ⟨hSW, hDW, hSig⟩, sp, sl, hh, hc⟩

/-- **Full-coverage unsigned SPL `TransferChecked` spec**: the `SplTransferEffect` and frame part of
    `spl_transfer_checked_postgen_spec`. The account frame is `MemStackOr s t (transferWrites src dst)`. -/
theorem spl_transfer_checked_full_spec {s t : SvmState} {token src mint dst authority : AccountView}
    {amt : UInt64} {decimals : UInt8}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (geo : TransferGeometry s token src mint dst authority)
    (slots : accKey s src ≠ accKey s dst → spansDisjoint src 253 dst 253)
    (run : CPI.tokenTransferChecked token src mint dst authority amt decimals s = .ok () t) :
    SplTransferEffect src dst amt s t ∧ SymExec.SymFrame (AgaveAuto.transferWrites src dst) s t ∧
      SplTransferPrivileges s src dst authority ∧ t.stackSp = s.stackSp - 376 ∧ t.slot = s.slot ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  obtain ⟨post, frame, priv, rest⟩ := spl_transfer_checked_postgen_spec policy room geo slots run
  exact ⟨post.effect, frame, priv, rest⟩

/-- **Full-coverage PDA-signed SPL `TransferChecked` spec**: as `spl_transfer_checked_full_spec`. -/
theorem spl_transfer_checked_signed_full_spec {s t : SvmState} {token src mint dst authority : AccountView}
    {amt : UInt64} {decimals bump : UInt8} {tag : UInt32} {seed : Ptr}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 449) (geo : TransferGeometry s token src mint dst authority)
    (seedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (seedEnd : seed.toNat + 32 < 2 ^ 64)
    (slots : accKey s src ≠ accKey s dst → spansDisjoint src 253 dst 253)
    (run : CPI.tokenTransferCheckedSigned token src mint dst authority amt decimals tag seed bump s = .ok () t) :
    SplTransferEffect src dst amt s t ∧ SymExec.SymFrame (AgaveAuto.transferWrites src dst) s t ∧
      SplSignedPrivileges s src dst authority tag seed bump ∧ t.stackSp = s.stackSp - 448 ∧ t.slot = s.slot ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId := by
  obtain ⟨post, frame, priv, rest⟩ := spl_transfer_checked_signed_postgen_spec policy room geo seedLo seedEnd slots run
  exact ⟨post.effect, frame, priv, rest⟩

/-! ### 8. `svm_symexec` rules (scoped: they shadow `AgaveAuto`'s distinct-only rules when opened) -/

section Rules
variable {β : Type} {r : β} {s t : SvmState}

theorem step_splTransferChecked {token src mint dst authority : AccountView} {amt : UInt64} {decimals : UInt8}
    {f : Unit → SolanaM β}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 376) (geo : TransferGeometry s token src mint dst authority)
    (slots : accKey s src ≠ accKey s dst → spansDisjoint src 253 dst 253)
    (run : (CPI.tokenTransferChecked token src mint dst authority amt decimals >>= f) s = .ok r t) :
    ∃ u, CPI.tokenTransferChecked token src mint dst authority amt decimals s = .ok () u ∧
      SplTransferEffect src dst amt s u ∧ SymExec.SymFrame (AgaveAuto.transferWrites src dst) s u ∧
      SplTransferPrivileges s src dst authority ∧ MathSpecs.StackStep s u 376 ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨eff, frame, priv, sp, -⟩ := spl_transfer_checked_full_spec policy room geo slots hu
  have h376 : (376 : UInt64).toNat = 376 := rfl
  refine ⟨u, hu, eff, frame, priv, ?_, next⟩
  have hsp : u.stackSp.toNat = s.stackSp.toNat - 376 := by
    rw [sp, u64_sub_toNat_noWrap (by have := room.1; omega), h376]
  exact ⟨by omega, frame.spLe⟩

theorem step_splTransferCheckedSigned {token src mint dst authority : AccountView} {amt : UInt64}
    {decimals bump : UInt8} {tag : UInt32} {seed : Ptr} {f : Unit → SolanaM β}
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler)
    (room : MathSpecs.StackRoom s 449) (geo : TransferGeometry s token src mint dst authority)
    (seedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (seedEnd : seed.toNat + 32 < 2 ^ 64)
    (slots : accKey s src ≠ accKey s dst → spansDisjoint src 253 dst 253)
    (run : (CPI.tokenTransferCheckedSigned token src mint dst authority amt decimals tag seed bump >>= f) s =
      .ok r t) :
    ∃ u, CPI.tokenTransferCheckedSigned token src mint dst authority amt decimals tag seed bump s = .ok () u ∧
      SplTransferEffect src dst amt s u ∧ SymExec.SymFrame (AgaveAuto.transferWrites src dst) s u ∧
      SplSignedPrivileges s src dst authority tag seed bump ∧ MathSpecs.StackStep s u 448 ∧
      f () u = .ok r t := by
  obtain ⟨⟨⟩, u, hu, next⟩ := (bind_ok_iff _ _ _ _ _).mp run
  obtain ⟨eff, frame, priv, sp, -⟩ := spl_transfer_checked_signed_full_spec policy room geo seedLo seedEnd slots hu
  have h448 : (448 : UInt64).toNat = 448 := rfl
  refine ⟨u, hu, eff, frame, priv, ?_, next⟩
  have hsp : u.stackSp.toNat = s.stackSp.toNat - 448 := by
    rw [sp, u64_sub_toNat_noWrap (by have := room.1; omega), h448]
  exact ⟨by omega, frame.spLe⟩

attribute [scoped svm_symexec_rule] step_splTransferChecked step_splTransferCheckedSigned

end Rules

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.SplTransferAuto.")

end SplTransferAuto

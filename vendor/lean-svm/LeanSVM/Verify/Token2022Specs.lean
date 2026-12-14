import LeanSVM.Token2022
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.Token2022Specs

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify.SvmPeel
open LeanSVM.Token2022.ExtensionType

/-- TLV layout and search semantics, expressed solely in terms of input bytes.
    The accumulator keeps the first matching payload while the walk validates the suffix. -/
inductive TlvScan (s : SvmState) (ptr : Ptr) (selector : UInt32) :
    UInt64 → UInt64 → UInt64 → UInt64 → Prop where
  | empty : TlvScan s ptr selector 0 cursor found found
  | padding (zero : s.readU8 (ptr + cursor) = 0) : TlvScan s ptr selector 1 cursor found found
  | uninitialized (room : 2 ≤ remaining) (tag : s.readU16 (ptr + cursor) = Uninitialized) :
      TlvScan s ptr selector remaining cursor found found
  | entry (tag : ty = s.readU16 (ptr + cursor))
      (present : ty ≠ Uninitialized) (known : ty ≤ PermissionedBurn)
      (header : 4 ≤ remaining) (length : size = (s.readU16 (ptr + (cursor + 2))).toUInt64)
      (fits : size ≤ remaining - 4) (policy : selector = MINT_POLICY → isRejectedMintExtension ty = false)
      (rest : TlvScan s ptr selector (remaining - 4 - size) (cursor + 4 + size)
        (if found = 0 ∧ selector = ty.toUInt32 then cursor + 4 else found) result) :
      TlvScan s ptr selector remaining cursor found result

/-- An initialized TLV entry at `payload`, reached by following preceding TLV lengths. -/
inductive ExtensionAt (s : SvmState) (ptr : Ptr) (target : UInt16) : UInt64 → UInt64 → UInt64 → Prop where
  | here (header : 4 ≤ remaining) (tag : s.readU16 (ptr + cursor) = target)
      (present : target ≠ Uninitialized) (fits : (s.readU16 (ptr + (cursor + 2))).toUInt64 ≤ remaining - 4) :
      ExtensionAt s ptr target remaining cursor (cursor + 4)
  | later (header : 4 ≤ remaining) (tag : s.readU16 (ptr + cursor) ≠ Uninitialized)
      (length : size = (s.readU16 (ptr + (cursor + 2))).toUInt64) (fits : size ≤ remaining - 4)
      (rest : ExtensionAt s ptr target (remaining - 4 - size) (cursor + 4 + size) payload) :
      ExtensionAt s ptr target remaining cursor payload

private theorem hasHeader {remaining : UInt64} (h : 4 ≤ remaining) :
    remaining ≠ 0 ∧ remaining ≠ 1 ∧ 2 ≤ remaining := by
  rw [UInt64.le_iff_toNat_le] at h
  refine ⟨fun he => ?_, fun he => ?_, UInt64.le_iff_toNat_le.mpr ?_⟩ <;> first
    | subst remaining; exact (by decide : ¬ (4 : UInt64).toNat ≤ (0 : UInt64).toNat) h
    | subst remaining; exact (by decide : ¬ (4 : UInt64).toNat ≤ (1 : UInt64).toNat) h
    | exact Nat.le_trans (by decide) h

private theorem hasTag {remaining : UInt64} (h : 2 ≤ remaining) : remaining ≠ 0 ∧ remaining ≠ 1 := by
  constructor <;> intro hz <;> subst remaining <;> contradiction

private theorem hasTag_of_ne {remaining : UInt64} (h0 : remaining ≠ 0) (h1 : remaining ≠ 1) :
    2 ≤ remaining := by
  rw [UInt64.le_iff_toNat_le]
  have h0' : remaining.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
  have h1' : remaining.toNat ≠ 1 := fun h => h1 (UInt64.toNat_inj.mp h)
  change 2 ≤ remaining.toNat
  omega

private theorem scanExtensions_sound (ptr remaining cursor found : UInt64) (selector : UInt32)
    (s s' : SvmState) (result : UInt64)
    (h : scanExtensions ptr remaining cursor found selector s = .ok result s') :
    s' = s ∧ TlvScan s ptr selector remaining cursor found result := by
  rw [scanExtensions] at h
  by_cases h0 : remaining = 0
  · subst remaining
    change SolanaM.pure found s = .ok result s' at h
    cases h
    exact ⟨rfl, .empty⟩
  by_cases h1 : remaining = 1
  · simp only [beq_iff_eq, h1, ↓reduceIte] at h
    have h := bind_loadU8_ok h
    obtain ⟨zero, h⟩ := bind_require_ok h
    cases (pure_ok_iff ..).mp h with
    | intro he hs =>
      subst result; subst s'; subst remaining
      exact ⟨rfl, .padding (beq_iff_eq.mp zero)⟩
  simp only [beq_iff_eq, h0, h1, ↓reduceIte] at h
  have h := bind_loadU16_ok h
  by_cases tag : s.readU16 (ptr + cursor) = Uninitialized
  · simp only [tag, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, .uninitialized (hasTag_of_ne h0 h1) tag⟩
  simp only [tag, ↓reduceIte] at h
  obtain ⟨known, h⟩ := bind_require_ok h
  by_cases header : 4 ≤ remaining
  · simp only [header, ↓reduceDIte] at h
    have h := bind_loadU16_ok h
    let size := (s.readU16 (ptr + (cursor + 2))).toUInt64
    by_cases fits : size ≤ remaining - 4
    · change ((if _ : size ≤ remaining - 4 then _ else _ : SolanaM UInt64) s) = .ok result s' at h
      simp only [fits, ↓reduceDIte] at h
      obtain ⟨policy, h⟩ := bind_require_ok h
      have ⟨same, rest⟩ := scanExtensions_sound _ _ _ _ _ _ _ _ h
      refine ⟨same, .entry rfl tag (of_decide_eq_true known) header rfl fits ?_ ?_⟩
      · intro eq
        simpa [eq] using policy
      · simpa only [Bool.and_eq_true, beq_iff_eq] using rest
    · change ((if _ : size ≤ remaining - 4 then _ else _ : SolanaM UInt64) s) = .ok result s' at h
      simp [fits, SolanaM.fail] at h
  · simp [header, SolanaM.fail] at h
termination_by remaining.toNat
decreasing_by
  rw [UInt64.toNat_sub_of_le _ _ fits, UInt64.toNat_sub_of_le _ _ header]
  have hRemaining := UInt64.le_iff_toNat_le.mp header
  have hFour : (4 : UInt64).toNat = 4 := rfl
  omega

private theorem scanExtensions_complete {s : SvmState} {ptr : Ptr} {selector : UInt32}
    {remaining cursor found result : UInt64}
    (h : TlvScan s ptr selector remaining cursor found result) :
    scanExtensions ptr remaining cursor found selector s = .ok result s := by
  induction h with
  | empty => rw [scanExtensions]; rfl
  | padding zero =>
      rw [scanExtensions]
      simp [bind, SolanaM.bind, loadU8, rawLoadU8, pure, SolanaM.pure, SolanaM.require, zero]
  | uninitialized room tag =>
      have ⟨h0, h1⟩ := hasTag room
      rw [scanExtensions]
      simp [h0, h1, bind, SolanaM.bind, loadU16, rawLoadU16, pure, SolanaM.pure, tag]
  | @entry ty cursor remaining size found result tag present known header length fits policy _ ih =>
      subst length
      subst tag
      have ⟨h0, h1, _⟩ := hasHeader header
      have hPolicy : selector ≠ MINT_POLICY ∨ isRejectedMintExtension (s.readU16 (ptr + cursor)) = false := by
        by_cases hSel : selector = MINT_POLICY
        · exact Or.inr (policy hSel)
        · exact Or.inl hSel
      rw [scanExtensions]
      simpa [h0, h1, bind, SolanaM.bind, loadU16, rawLoadU16, SolanaM.require,
        SolanaM.pure, present, known, header, fits, hPolicy] using ih

/-- Exact success behavior, including the input state frame and full suffix validation. -/
theorem scanExtensions_ok_iff {s s' : SvmState} {ptr remaining cursor found result : UInt64}
    {selector : UInt32} :
    scanExtensions ptr remaining cursor found selector s = .ok result s' ↔
      s' = s ∧ TlvScan s ptr selector remaining cursor found result :=
  ⟨scanExtensions_sound _ _ _ _ _ _ _ _, fun ⟨rfl, h⟩ => scanExtensions_complete h⟩

private theorem scanAccountExtensions_ok_iff {ptr len result : UInt64} {selector : UInt32} {s s' : SvmState} :
    scanAccountExtensions ptr len selector s = .ok result s' ↔
      s' = s ∧ TLV_START_OFF ≤ len ∧ ptr ≤ ptr + len ∧
      TlvScan s ptr selector (len - TLV_START_OFF) TLV_START_OFF 0 result := by
  constructor
  · intro h
    unfold scanAccountExtensions at h
    obtain ⟨bounds, h⟩ := bind_require_ok h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    have ⟨same, scan⟩ := scanExtensions_ok_iff.mp h
    exact ⟨same, bounds.1, bounds.2, scan⟩
  · rintro ⟨rfl, hLen, hPtr, hScan⟩
    have hTrue : (decide (TLV_START_OFF ≤ len) && decide (ptr ≤ ptr + len)) = true :=
      by simp [hLen, hPtr]
    simpa [scanAccountExtensions, bind, SolanaM.bind, SolanaM.require, SolanaM.pure, hTrue] using
      scanExtensions_complete hScan

/-- Success on a base-only account returns zero. Extended accounts determine the result
    by a bounded walk over the entire initialized TLV region. -/
theorem findExtensionOffset_ok_iff {ptr len result : UInt64} {target : UInt16} {s s' : SvmState} :
    findExtensionOffset ptr len target s = .ok result s' ↔
      s' = s ∧ ((len = BASE_MINT_SIZE ∨ len = BASE_ACCOUNT_SIZE) ∧ result = 0 ∨
        TLV_START_OFF ≤ len ∧ ptr ≤ ptr + len ∧
          TlvScan s ptr target.toUInt32 (len - TLV_START_OFF) TLV_START_OFF 0 result) := by
  unfold findExtensionOffset
  simp only [Bool.or_eq_true, beq_iff_eq]
  by_cases base : len = BASE_MINT_SIZE ∨ len = BASE_ACCOUNT_SIZE
  · have short : ¬ TLV_START_OFF ≤ len := by rcases base with rfl | rfl <;> decide
    simp [base, short, and_comm]
  · simp [base, scanAccountExtensions_ok_iff]

instance (ptr len : UInt64) (target : UInt16) : PureOp (findExtensionOffset ptr len target) :=
  ⟨fun _ _ _ h => (findExtensionOffset_ok_iff.mp h).1⟩

/-- Read-only account-header facts established by both policy guards. -/
def HasAccountType (s : SvmState) (acc : AccountView) (expected : UInt8) (len : UInt64) : Prop :=
  s.readU8 acc = ABI.nonDupMarker ∧
  s.readU64 (AccountView.ownerPtr acc + 0) = CPI.TOKEN_2022_W0 ∧
  s.readU64 (AccountView.ownerPtr acc + 8) = CPI.TOKEN_2022_W1 ∧
  s.readU64 (AccountView.ownerPtr acc + 16) = CPI.TOKEN_2022_W2 ∧
  s.readU64 (AccountView.ownerPtr acc + 24) = CPI.TOKEN_2022_W3 ∧
  len = s.readU64 (acc + ABI.accDataLenOffset) ∧ TLV_START_OFF ≤ len ∧ len ≠ 355 ∧
  s.readU8 (AccountView.dataPtr acc + ACCOUNT_TYPE_OFF) = expected

private theorem keyIsToken2022_read (key : Ptr) (s : SvmState) :
    keyIsToken2022 key s = .ok
      (s.readU64 (key + 0) == CPI.TOKEN_2022_W0 && s.readU64 (key + 8) == CPI.TOKEN_2022_W1 &&
       s.readU64 (key + 16) == CPI.TOKEN_2022_W2 && s.readU64 (key + 24) == CPI.TOKEN_2022_W3) s := rfl

private instance (key : Ptr) : PureOp (keyIsToken2022 key) :=
  ⟨fun s _ _ h => by rw [keyIsToken2022_read] at h; cases h; rfl⟩

private theorem requireAccountType_sound {acc : AccountView} {expected : UInt8} {len : UInt64}
    {s s' : SvmState} (h : requireAccountType acc expected s = .ok len s') :
    s' = s ∧ HasAccountType s acc expected len := by
  unfold requireAccountType at h
  change (LeanSVM.requireNonDup acc Err.invalidAccountData >>= _) s = .ok len s' at h
  obtain ⟨_, hNonDup, h⟩ := bind_pureM_ok h
  have hNonDup := (requireNonDup_ok_iff acc Err.invalidAccountData s s).mp hNonDup
  obtain ⟨owner, hOwner, h⟩ := bind_pureM_ok h
  rw [keyIsToken2022_read] at hOwner
  cases hOwner
  obtain ⟨owner, h⟩ := bind_require_ok h
  have h := bind_dataLen_ok h
  obtain ⟨hBound, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h
  obtain ⟨hTy, h⟩ := bind_require_ok h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at owner
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hBound
  exact ⟨rfl, hNonDup.1, owner.1.1.1, owner.1.1.2, owner.1.2, owner.2, rfl, hBound.1, hBound.2,
    beq_iff_eq.mp hTy⟩

private instance (acc : AccountView) (ty : UInt8) : PureOp (requireAccountType acc ty) :=
  ⟨fun _ _ _ h => (requireAccountType_sound h).1⟩

/-- The mint guard validates the typed header and scans every initialized TLV under the policy. -/
theorem requireSafeMintTlv_spec {acc : AccountView} {s s' : SvmState}
    (h : requireSafeMintTlv acc s = .ok () s') :
    let len := s.readU64 (acc + ABI.accDataLenOffset)
    let ptr := AccountView.dataPtr acc
    s' = s ∧ HasAccountType s acc ACCT_TYPE_MINT len ∧ ptr ≤ ptr + len ∧
      ∃ result, TlvScan s ptr MINT_POLICY (len - TLV_START_OFF) TLV_START_OFF 0 result := by
  unfold requireSafeMintTlv at h
  obtain ⟨len, hType, h⟩ := bind_pureM_ok h
  have hType := (requireAccountType_sound hType).2
  obtain ⟨result, mid, hScan, hPure⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _, hBound, hScan⟩ := scanAccountExtensions_ok_iff.mp hScan
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hPure
  have hLen := hType.2.2.2.2.2.1
  subst len
  exact ⟨rfl, hType, hBound, result, hScan⟩

instance (acc : AccountView) : PureOp (requireSafeMintTlv acc) :=
  ⟨fun _ _ _ h => (requireSafeMintTlv_spec (by simpa using h)).1⟩

private theorem TlvScan.allowed {s : SvmState} {ptr : Ptr} {remaining cursor found result : UInt64}
    (h : TlvScan s ptr MINT_POLICY remaining cursor found result)
    {target : UInt16} {payload : UInt64} (atEntry : ExtensionAt s ptr target remaining cursor payload) :
    isRejectedMintExtension target = false := by
  induction atEntry generalizing found with
  | here header tag present _ =>
      have ⟨h0, h1, _⟩ := hasHeader header
      cases h with
      | empty => exact (h0 rfl).elim
      | padding => exact (h1 rfl).elim
      | uninitialized _ htag => exact (present (tag.symm.trans htag)).elim
      | entry htag _ _ _ _ _ checked _ => exact (htag.trans tag) ▸ checked rfl
  | later header tag length _ _ ih =>
      have ⟨h0, h1, _⟩ := hasHeader header
      cases h with
      | empty => exact (h0 rfl).elim
      | padding => exact (h1 rfl).elim
      | uninitialized _ htag => exact (tag htag).elim
      | entry _ _ _ _ hLen _ _ rem =>
          cases length.trans hLen.symm
          exact ih rem

/-- Any rejected extension at a reachable TLV entry prevents the mint guard from succeeding. -/
theorem requireSafeMintTlv_rejects {acc : AccountView} {s s' : SvmState} {target : UInt16} {payload : UInt64}
    (rejected : isRejectedMintExtension target = true)
    (entry : ExtensionAt s (AccountView.dataPtr acc) target
      (s.readU64 (acc + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) :
    requireSafeMintTlv acc s ≠ .ok () s' := by
  intro h
  obtain ⟨_, _, _, _, scan⟩ := requireSafeMintTlv_spec h
  exact Bool.noConfusion (rejected.symm.trans (scan.allowed entry))

private theorem TlvScan.found {s : SvmState} {ptr : Ptr} {target : UInt16}
    {remaining cursor found result : UInt64}
    (h : TlvScan s ptr target.toUInt32 remaining cursor found result) (nonzero : result ≠ 0) :
    found = result ∨ ExtensionAt s ptr target remaining cursor result := by
  induction h with
  | empty | padding | uninitialized => exact Or.inl rfl
  | @entry ty cursor remaining size found result tag present _ header length fits _ _ ih =>
      rcases ih nonzero with eq | rest
      · split at eq
        · next hMatch =>
          have ht : target = ty := UInt16.toNat_inj.mp (by
            have hn := congrArg UInt32.toNat hMatch.2
            simpa using hn)
          have hTag : s.readU16 (ptr + cursor) = target := tag.symm.trans ht.symm
          have hPresent : target ≠ Uninitialized := ht ▸ present
          exact Or.inr (eq ▸ .here header hTag hPresent (length ▸ fits))
        · exact Or.inl eq
      · exact Or.inr (.later header (tag ▸ present) length fits rest)

/-- A nonzero search result identifies a reachable, in-bounds entry of the requested type. -/
theorem findExtensionOffset_found {ptr len result : UInt64} {target : UInt16} {s s' : SvmState}
    (h : findExtensionOffset ptr len target s = .ok result s') (nonzero : result ≠ 0) :
    ExtensionAt s ptr target (len - TLV_START_OFF) TLV_START_OFF result := by
  rcases (findExtensionOffset_ok_iff.mp h).2 with ⟨_, zero⟩ | ⟨_, _, scan⟩
  · exact (nonzero zero).elim
  · exact (scan.found nonzero).resolve_left (Ne.symm nonzero)

/-- Successful hook execution requires a one-byte TransferHookAccount payload equal to one. -/
theorem requireTransferringFlag_spec {acc : AccountView} {s s' : SvmState}
    (h : requireTransferringFlag acc s = .ok () s') :
    let len := s.readU64 (acc + ABI.accDataLenOffset)
    let ptr := AccountView.dataPtr acc
    s' = s ∧ HasAccountType s acc ACCT_TYPE_ACCOUNT len ∧
      ∃ off, off ≠ 0 ∧ ExtensionAt s ptr TransferHookAccount (len - TLV_START_OFF) TLV_START_OFF off ∧
        s.readU16 (ptr + (off - 2)) = 1 ∧ s.readU8 (ptr + off) = 1 := by
  unfold requireTransferringFlag at h
  obtain ⟨len, hType, h⟩ := bind_pureM_ok h
  have hType := (requireAccountType_sound hType).2
  have hLen := hType.2.2.2.2.2.1
  subst len
  obtain ⟨off, hFind, h⟩ := bind_pureM_ok h
  have ⟨nonzero, h⟩ := bind_require_ok h
  have hOff : off ≠ 0 := by simpa using nonzero
  have hEntry := findExtensionOffset_found hFind hOff
  have h := bind_loadU16_ok h
  have ⟨hSize, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h
  obtain ⟨hFlag, rfl⟩ := (require_ok_iff ..).mp h
  exact ⟨rfl, hType, off, hOff, hEntry, beq_iff_eq.mp hSize, beq_iff_eq.mp hFlag⟩

instance (acc : AccountView) : PureOp (requireTransferringFlag acc) :=
  ⟨fun _ _ _ h => (requireTransferringFlag_spec (by simpa using h)).1⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.Token2022Specs.")

end LeanSVM.Verify.Token2022Specs

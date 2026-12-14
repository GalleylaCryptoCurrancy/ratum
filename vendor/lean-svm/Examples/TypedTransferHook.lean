/-
  The per-mint validation PDA stores an empty Execute extra-account list followed by
  a program-specific TLV record. SetConfig initializes a rent-funded PDA using the
  mint authority, then permits updates by that stored authority.
-/
import LeanSVM.Token2022
import LeanSVM.Verify.TypedAccounts
import LeanSVM.Verify.TypedStruct
import LeanSVM.Verify.TypedIx
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.MathAuto

open LeanSVM LeanSVM.Token2022 LeanSVM.Verify
namespace Examples.TypedTransferHook

abbrev SET_CONFIG_DISCRIMINATOR : UInt64 := 0xafd3d82e0fc1c198
abbrev CONFIG_DISCRIMINATOR : UInt64 := 0x463a0de0fe6bb9ff

svm_struct HookConfig where
  | listDiscriminator : u64
  | listLength        : u32
  | listCount         : u32
  | discriminator     : u64
  | configLength      : u32
  | authority         : pubkey
  | mint              : pubkey
  | maxTransfer       : u64
  | paused            : u8

svm_accounts ExecuteAccounts where
  | source      : readonly
  | mint        : readonly
  | destination : readonly
  | owner       : readonly
  | validation  : owned HookConfig.size

svm_accounts SetConfigAccounts where
  | authority  : signer
  | mint       : readonly
  | validation : writable
  | system     : executable

@[inline] def executePolicy (source : AccountView) (config : Ptr) (amount : UInt64) : SolanaM Unit := do
  requireTransferringFlag source
  SolanaM.require ((← HookConfig.get_paused config) == 0) Err.invalidAccountData
  SolanaM.require (amount <= (← HookConfig.get_maxTransfer config)) Err.invalidInstructionData

@[inline] private def execute (input : Ptr) : SolanaM Unit := do
  let (source, mint, _destination, _owner, validation, ix, _programId) ← ExecuteAccounts.unpack input
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  SolanaM.require ((← ixReadU64 ix 0) == EXECUTE_DISCRIMINATOR) Err.invalidInstructionData
  let config := AccountView.dataPtr validation
  SolanaM.require ((← HookConfig.get_discriminator config) == CONFIG_DISCRIMINATOR) Err.invalidAccountData
  let mintKey := AccountView.keyPtr mint
  HookConfig.require_mint config mintKey
  -- The first 32 base bytes are the token account's mint. The guard checks the source length first.
  executePolicy source config (← ixReadU64 ix 8)
  requireKeyEq (AccountView.dataPtr source) mintKey Err.invalidAccountData

@[noinline] private def initializeConfig (authority mint validation system : AccountView) (programId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (← keyIsToken2022 (AccountView.ownerPtr mint)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mint) >= BASE_MINT_SIZE) Err.invalidAccountData
  let mintData := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 mintData 0) == 1 && (← loadU8 mintData 45) == 1) Err.invalidAccountData
  requireKeyEq (mintData + 4) (AccountView.keyPtr authority) Err.illegalOwner
  let buf ← stackAlloc 112
  let seeds := buf + 24
  let derived := buf + 72
  let bump := buf + 104
  -- The 19 bytes of the SPL validation PDA seed `extra-account-metas`.
  storeU64 buf 0 0x63612d6172747865
  storeU64 buf 8 0x656d2d746e756f63
  storeU32 buf 16 0x736174
  storeU64 seeds 0 buf
  storeU64 seeds 8 19
  storeU64 seeds 16 (AccountView.keyPtr mint)
  storeU64 seeds 24 32
  let rc ← tryFindProgramAddress seeds 2 programId derived bump
  SolanaM.require (rc == 0) rc
  requireKeyEq (AccountView.keyPtr validation) derived Err.invalidSeeds
  storeU64 seeds 32 bump
  storeU64 seeds 40 1
  systemAllocateWithSeeds system validation HookConfig.size seeds 3
  systemAssignWithSeeds system validation programId seeds 3
  let config := AccountView.dataPtr validation
  HookConfig.set_listDiscriminator config EXECUTE_DISCRIMINATOR
  HookConfig.set_listLength config 4
  HookConfig.set_listCount config 0
  HookConfig.set_discriminator config CONFIG_DISCRIMINATOR
  HookConfig.set_configLength config (HookConfig.size - HookConfig.authorityOff).toUInt32
  HookConfig.copy_authority config (AccountView.keyPtr authority)
  HookConfig.copy_mint config (AccountView.keyPtr mint)

@[inline] def writePolicy (config : Ptr) (maxTransfer : UInt64) (paused : UInt8) : SolanaM Unit := do
  HookConfig.set_maxTransfer config maxTransfer
  HookConfig.set_paused config paused

@[inline] private def setConfig (input : Ptr) : SolanaM Unit := do
  let (authority, mint, validation, system, ix, programId) ← SetConfigAccounts.unpack input
  SolanaM.require (ix.len == 17) Err.invalidInstructionData
  SolanaM.require ((← ixReadU64 ix 0) == SET_CONFIG_DISCRIMINATOR) Err.invalidInstructionData
  let maxTransfer ← ixReadU64 ix 8
  let paused ← ixReadU8 ix 16
  SolanaM.require (paused <= 1) Err.invalidInstructionData
  let config := AccountView.dataPtr validation
  if (← AccountView.dataLen validation) == 0 then
    initializeConfig authority mint validation system programId
  else
    checkOwned validation programId HookConfig.size
    SolanaM.require ((← HookConfig.get_discriminator config) == CONFIG_DISCRIMINATOR) Err.invalidAccountData
    HookConfig.require_authority config (AccountView.keyPtr authority)
    HookConfig.require_mint config (AccountView.keyPtr mint)
  writePolicy config maxTransfer paused

def entrypoint (input : Ptr) : SolanaM Unit := do
  let count ← Input.numAccounts input
  if count == 5 then execute input
  else if count == 4 then setConfig input
  else SolanaM.fail Err.notEnoughAccountKeys

/-- A successful policy check permits transfers only while unpaused and within the configured cap. -/
theorem executePolicy_sound {source : AccountView} {config amount : UInt64} {s s' : SvmState}
    (h : executePolicy source config amount s = .ok () s') :
    s' = s ∧ requireTransferringFlag source s = .ok () s ∧
      (HookConfig.read s config).paused = 0 ∧ amount.toNat ≤ (HookConfig.read s config).maxTransfer.toNat := by
  unfold executePolicy HookConfig.get_paused HookConfig.get_maxTransfer at h
  obtain ⟨value, hFlag, h⟩ := SvmPeel.bind_pureM_ok h
  cases value
  have h := SvmPeel.bind_loadU8_ok h
  obtain ⟨hPaused, h⟩ := SvmPeel.bind_require_ok h
  have h := SvmPeel.bind_loadU64_ok h
  obtain ⟨hAmount, rfl⟩ := (require_ok_iff ..).mp h
  exact ⟨rfl, hFlag, beq_iff_eq.mp hPaused, MathAuto.le_iff_toNat.mp (of_decide_eq_true hAmount)⟩

/-- Updating the policy writes only the cap and pause fields. -/
theorem writePolicy_frame {config maxTransfer : UInt64} {paused : UInt8} {s s' : SvmState}
    (span : SpanValid config HookConfig.size) (h : writePolicy config maxTransfer paused s = .ok () s') :
    MemStackOr s s' (fun x =>
      inFieldSpans config [⟨HookConfig.maxTransferOff, 8⟩] x ∨
      inFieldSpans config [⟨HookConfig.pausedOff, 1⟩] x) := by
  unfold writePolicy at h
  obtain ⟨_, mid, hMax, hPause⟩ := (bind_ok_iff ..).mp h
  have ⟨_, wMax⟩ := HookConfig.read_after_set_maxTransfer config maxTransfer s mid span hMax
  have ⟨_, wPause⟩ := HookConfig.read_after_set_paused config paused mid s' span hPause
  unfold StructMemWrites at wMax wPause
  svm_frame

open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.Token2022Specs LeanSVM.Token2022.ExtensionType in
/-- Stricter hook-source policy (not wired into `entrypoint`): the live transfer flag, no `CpiGuard`
    extension and a non-native (non-wSOL) source, each checked on the same account data. -/
@[inline] def executeGuards (source : AccountView) : SolanaM Unit := do
  requireTransferringFlag source
  requireNoExtension (AccountView.dataPtr source) (← AccountView.dataLen source) CpiGuard
  requireNonNativeAccount source

open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.Token2022Specs LeanSVM.Token2022.ExtensionType in
/-- **Token-2022 guard showcase**: success certifies the hook flag, the absence of `CpiGuard` among the
    reachable TLV entries (`findExtensionOffset_zero_absent`), and a zero `is_native` tag. -/
theorem executeGuards_sound {source : AccountView} {s s' : SvmState}
    (h : executeGuards source s = .ok () s') :
    s' = s ∧ requireTransferringFlag source s = .ok () s ∧
      (∀ payload, ¬ ExtensionAt s (AccountView.dataPtr source) CpiGuard
        (s.readU64 (source + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) ∧
      s.readU32 (AccountView.dataPtr source + 109) = 0 := by
  unfold executeGuards at h
  obtain ⟨_, hFlag, h⟩ := SvmPeel.bind_pureM_ok h
  have h := SvmPeel.bind_dataLen_ok h
  obtain ⟨_, hNoExt, hNative⟩ := SvmPeel.bind_pureM_ok h
  obtain ⟨-, hType, -⟩ := requireTransferringFlag_spec hFlag
  have long : TLV_START_OFF ≤ s.readU64 (source + ABI.accDataLenOffset) := hType.2.2.2.2.2.2.1
  obtain ⟨-, hAbsent⟩ := requireNoExtension_spec hNoExt
  obtain ⟨hSame, hNat, -⟩ := requireNonNativeAccount_spec hNative
  refine ⟨hSame, hFlag, ?_, hNat⟩
  rcases hAbsent with b | b | ⟨-, -, absent⟩
  · exact absurd long (by rw [b]; decide)
  · exact absurd long (by rw [b]; decide)
  · exact absent

open CpiInvokeAuto MathSpecs in
/-- With the three validation seed descriptors installed by `initializeConfig`, a successful Allocate
for a non-transaction-signer validation account certifies the exact mint-specific PDA and requested size. -/
theorem validation_allocate_cpi {s t : SvmState} {system validation mint : AccountView} {seeds tag bump : Ptr}
    (room : StackRoom s 144) (header : AccountHeader validation)
    (ns : s.mem (validation + ABI.accIsSignerOffset) = 0)
    (table : SeedTable s seeds [⟨tag, 19⟩, ⟨mint.keyPtr, 32⟩, ⟨bump, 1⟩])
    (label : s.readBytes tag 19 = "extra-account-metas".toUTF8.data.toList)
    (run : systemAllocateWithSeeds system validation HookConfig.size seeds 3 s = .ok () t) :
    let buf := s.stackSp - 144
    let call : CpiCallArgs := ⟨buf, buf + 56, 1, buf + 128, 1⟩
    pdaDerive ("extra-account-metas".toUTF8.data.toList ++ pubkeyToBytes (accKey s mint) ++ [s.readU8 bump])
      s.callerProgramId = pubkeyToBytes (accKey s validation) ∧
      ∃ u, t.cpiTrace = s.cpiTrace ++ [call.inv u] ∧ u.readU32 (call.inv u).dataPtr = 8 ∧
        u.readU64 ((call.inv u).dataPtr + 4) = HookConfig.size := by
  obtain ⟨pda, u, trace, _, _, op, size⟩ := allocateWithSeeds_pda_spec room header ns table rfl run
  change pdaDerive (s.readBytes tag 19 ++ seedBytes s [⟨mint.keyPtr, 32⟩, ⟨bump, 1⟩]) _ = _ at pda
  rw [label, seedBytes_key_bump, ← List.append_assoc] at pda
  exact ⟨pda, u, trace, op, size⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "Examples.TypedTransferHook.")

end Examples.TypedTransferHook

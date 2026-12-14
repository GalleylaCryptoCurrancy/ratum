/-
  Examples.PdaReturnData
  Zero-heap, `--certify`-ready Solana program + kernel-checked formal proofs exercising all 3
  native Solana PDA & return-data syscalls:
    - `sol_create_program_address`   (`createProgramAddress`)
    - `sol_try_find_program_address` (`tryFindProgramAddress`)
    - `sol_get_return_data`          (`getReturnData`)
    - `sol_set_return_data`          (`setReturnData`)

  Accounts:
    0. `[writable]` Output state account (exact size = 80 bytes, owned by this program)

  Instructions (tag = ix[0]):
    0: `find_pda(seed)` — runs `sol_try_find_program_address` on `[seed]`, writes 32B PDA to
       `data[0..32)`, 1B bump to `data[32]`, `rcFind` to `data[33]`; if `rcFind == 0`, re-derives
       with `sol_create_program_address([seed, [bump]])` into `data[40..72)` and stores `rcCreate`
       at `data[34]`.
    1: `create_pda(bump, seed)` — fills `data[0..32)` with sentinel `0xAA`, runs
       `sol_create_program_address([seed, [bump]])` into `data[0..32)`, stores `rc` (u64) at
       `data[32..40)`.
    2: `return_data_roundtrip(maxLen: u64, payload)` — calls `sol_set_return_data(payload)`,
       fills `data[8..72)` with sentinel `0xBB`, calls
       `sol_get_return_data(data + 40, maxLen, data + 8)` (`maxLen ≤ 32`), stores returned
       actual length (u64) at `data[0..8)`.
    3: `get_return_data_null_probe()` — fills `data[8..72)` with sentinel `0xCC`, calls
       `sol_get_return_data(0, 0, 0)`, stores returned length at `data[0..8)`.
    4: `set_then_null_size_probe(payload)` — calls `sol_set_return_data(payload)`, calls
       `sol_get_return_data(0, 0, 0)`, stores returned length at `data[0..8)`.
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM

namespace Examples.PdaReturnData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable outAcc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr outAcc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen outAcc
  SolanaM.require (dlen == 80) Err.invalidAccountData
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData

  let tag ← loadU8 ix.ptr 0
  let dataPtr := AccountView.dataPtr outAcc

  if tag == 0 then
    -- Tag 0: `tryFindProgramAddress([seed])` + cross-check with `createProgramAddress([seed, [bump]])`
    let seedLen := ix.len - 1
    SolanaM.require (seedLen <= 32) Err.invalidInstructionData
    let seedsArr ← stackAlloc 32
    storeU64 seedsArr 0 (ix.ptr + 1)
    storeU64 seedsArr 8 seedLen
    let rcFind ← tryFindProgramAddress seedsArr 1 progId dataPtr (dataPtr + 32)
    storeU8 dataPtr 33 rcFind.toUInt8
    if rcFind == 0 then
      storeU64 seedsArr 16 (dataPtr + 32)
      storeU64 seedsArr 24 1
      let rcCreate ← createProgramAddress seedsArr 2 progId (dataPtr + 40)
      storeU8 dataPtr 34 rcCreate.toUInt8
    else
      storeU8 dataPtr 34 0xFF
  else if tag == 1 then
    -- Tag 1: `createProgramAddress([seed, [bump]])` over sentinel `0xAA`
    SolanaM.require (ix.len >= 2) Err.invalidInstructionData
    let seedLen := ix.len - 2
    SolanaM.require (seedLen <= 32) Err.invalidInstructionData
    memset dataPtr 0xAA 32
    let seedsArr ← stackAlloc 32
    storeU64 seedsArr 0 (ix.ptr + 2)
    storeU64 seedsArr 8 seedLen
    storeU64 seedsArr 16 (ix.ptr + 1)
    storeU64 seedsArr 24 1
    let rc ← createProgramAddress seedsArr 2 progId dataPtr
    storeU64 dataPtr 32 rc
  else if tag == 2 then
    -- Tag 2: `setReturnData(payload)` + `getReturnData(data + 40, maxLen, data + 8)` over sentinel `0xBB`
    SolanaM.require (ix.len >= 9) Err.invalidInstructionData
    let maxLen ← loadU64 ix.ptr 1
    SolanaM.require (maxLen <= 32) Err.invalidInstructionData
    let payloadLen := ix.len - 9
    setReturnData (ix.ptr + 9) payloadLen
    memset (dataPtr + 8) 0xBB 64
    let actualLen ← getReturnData (dataPtr + 40) maxLen (dataPtr + 8)
    storeU64 dataPtr 0 actualLen
  else if tag == 3 then
    -- Tag 3: Empty `getReturnData(0, 0, 0)` null-pointer probe over sentinel `0xCC`
    memset (dataPtr + 8) 0xCC 64
    let actualLen ← getReturnData 0 0 0
    storeU64 dataPtr 0 actualLen
  else if tag == 4 then
    -- Tag 4: `setReturnData(payload)` + `getReturnData(0, 0, 0)` non-empty null-pointer size probe
    let payloadLen := ix.len - 1
    setReturnData (ix.ptr + 1) payloadLen
    let actualLen ← getReturnData 0 0 0
    storeU64 dataPtr 0 actualLen
  else
    SolanaM.fail Err.invalidInstructionData

/-! ## Pure Kernel-Checked Formal Proofs (ZERO `sorry`, ZERO `bv_decide`, ZERO heartbeat/recDepth bumps!) -/

section Proofs

open LeanSVM.Verify

/-- Kernel-fast equivalent of `tryFindPdaLoop` using `LeanSVM.Verify.sha256`
    (proven bit-for-bit equal to `LeanSVM.Sha256.hash` by `sha256_eq_leanSvm_hash`). -/
def tryFindPdaLoopFast (seedBytes progId : List UInt8) : Nat → Option (List UInt8 × UInt8)
  | 0 => none
  | k + 1 =>
    let bump : UInt8 := UInt8.ofNat (k + 1)
    let digest := LeanSVM.Verify.sha256 (seedBytes ++ [bump] ++ progId ++ pdaMarkerBytes)
    if LeanSVM.Ed25519.isOffCurveBytes digest then
      some (digest, bump)
    else
      tryFindPdaLoopFast seedBytes progId k

theorem tryFindPdaLoop_eq_fast (seedBytes progId : List UInt8) (n : Nat) :
    tryFindPdaLoop seedBytes progId n = tryFindPdaLoopFast seedBytes progId n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold tryFindPdaLoop tryFindPdaLoopFast
    dsimp only
    rw [← sha256_eq_leanSvm_hash, ih]

theorem tryFindPda_eq_fast (seedBytes progId : List UInt8) :
    tryFindPda seedBytes progId = tryFindPdaLoopFast seedBytes progId 255 :=
  tryFindPdaLoop_eq_fast seedBytes progId 255

/-- Concrete test program ID `[0x55, 0, 0, ..., 0]` (32 bytes), shared verbatim with LiteSVM! -/
def testProgId : List UInt8 := 0x55 :: List.replicate 31 0

/-- Concrete seed `"vault"` (5 bytes), whose `bump = 255` lies ON the Ed25519 curve and whose
    canonical PDA is at `bump = 254` (`< 255`)! -/
def vaultSeed : List UInt8 := [0x76, 0x61, 0x75, 0x6c, 0x74]

/-- Exact 32-byte canonical PDA for `("vault", testProgId)` at `bump = 254`. -/
def expectedVaultPda : List UInt8 :=
  [30, 193, 231, 169, 157, 189, 30, 242, 33, 114, 131, 117, 96, 213, 9, 113,
   207, 4, 71, 217, 242, 242, 230, 227, 8, 12, 131, 187, 110, 233, 82, 92]

/-- Kernel `by decide` proof that `bump = 255` for `("vault", testProgId)` is ON the Ed25519 curve! -/
theorem vault_bump255_is_on_curve :
    LeanSVM.Ed25519.isOffCurveBytes
      (LeanSVM.Verify.sha256 (vaultSeed ++ [255] ++ testProgId ++ pdaMarkerBytes)) = false := by
  decide

/-- Kernel `by decide` proof that `tryFindPdaLoopFast vaultSeed testProgId 255` skips ON-CURVE
    `bump = 255` and returns canonical `(expectedVaultPda, 254)`! -/
theorem vault_tryFindPda_fast_eq :
    tryFindPdaLoopFast vaultSeed testProgId 255 = some (expectedVaultPda, 254) := by
  decide

/-- Kernel `by decide` proof that `expectedVaultPda` is the exact SHA-256 PDA digest at `bump = 254`
    and lies OFF the Ed25519 curve! -/
theorem vault_bump254_digest_and_off_curve :
    LeanSVM.Verify.sha256 (vaultSeed ++ [254] ++ testProgId ++ pdaMarkerBytes) = expectedVaultPda ∧
    LeanSVM.Ed25519.isOffCurveBytes expectedVaultPda = true := by
  decide

/-- **THEOREM (`pda_syscalls_bump_lt_255_kernel_verified`)**:
    End-to-end kernel proof on `sysTryFindProgramAddress` and `sysCreateProgramAddress`
    with ZERO `maxRecDepth`/`maxHeartbeats` bumps:
    1. `sysCreateProgramAddress` on ON-CURVE `["vault", [255]]` returns `.ok 1 s` WITHOUT
       overwriting sentinel `0xAA` at `outPtr`!
    2. `sysTryFindProgramAddress` on `["vault"]` skips ON-CURVE `255`, finds canonical
       `bump = 254` (`< 255`), writes exact `expectedVaultPda` (32 bytes) to `outPtr` and `254`
       to `bumpPtr`, and preserves all memory outside `[outPtr, outPtr + 32) ∪ {bumpPtr}`!
    3. `sysCreateProgramAddress` on OFF-CURVE `["vault", [254]]` returns `.ok 0 s'` and writes
       the EXACT same 32-byte `expectedVaultPda`! -/
theorem pda_syscalls_bump_lt_255_kernel_verified :
    let progPtr  : UInt64 := 0x200000000
    let seedPtr  : UInt64 := 0x200000040
    let bumpIn   : UInt64 := 0x200000060
    let seedsArr : UInt64 := 0x200000080
    let outPtr   : UInt64 := 0x200000100
    let bumpOut  : UInt64 := 0x200000120
    let sentinel : UInt64 := 0x200000140
    let mkState (b : UInt8) : SvmState :=
      let s0 := (SvmState.empty.writeBytes progPtr testProgId).writeBytes seedPtr vaultSeed
      let s1 := ((s0.writeU8 bumpIn b).writeBytes outPtr (List.replicate 32 0xAA)).writeU8 sentinel 0x77
      (((s1.writeU64 seedsArr seedPtr).writeU64 (seedsArr + 8) 5).writeU64
        (seedsArr + 16) bumpIn).writeU64 (seedsArr + 24) 1
    -- 1. On-curve bump = 255 rejected without mutating sentinel `0xAA`
    sysCreateProgramAddress seedsArr 2 progPtr outPtr (mkState 255) = .ok 1 (mkState 255) ∧
    -- 2. `tryFindProgramAddress` finds canonical bump = 254 (< 255) and writes exact PDA + bump
    (∃ s', sysTryFindProgramAddress seedsArr 1 progPtr outPtr bumpOut (mkState 0) = .ok 0 s' ∧
      s'.readBytes outPtr 32 = expectedVaultPda ∧
      s'.readU8 bumpOut = 254 ∧
      s'.readU8 sentinel = 0x77) ∧
    -- 3. `createProgramAddress` with bump = 254 succeeds with identical 32-byte PDA
    (∃ s', sysCreateProgramAddress seedsArr 2 progPtr outPtr (mkState 254) = .ok 0 s' ∧
      s'.readBytes outPtr 32 = expectedVaultPda ∧
      s'.readU8 sentinel = 0x77) := by
  intro progPtr seedPtr bumpIn seedsArr outPtr bumpOut sentinel mkState
  have hProg255 : (mkState 255).readBytes progPtr 32 = testProgId := by decide
  have hDec255 : decodeSignerSeedGroup (mkState 255).mem seedsArr (2 : UInt64).toNat =
      some (vaultSeed ++ [255]) := by decide
  have hProg0 : (mkState 0).readBytes progPtr 32 = testProgId := by decide
  have hDec1 : decodeSignerSeedGroup (mkState 0).mem seedsArr (1 : UInt64).toNat =
      some vaultSeed := by decide
  have hProg254 : (mkState 254).readBytes progPtr 32 = testProgId := by decide
  have hDec254 : decodeSignerSeedGroup (mkState 254).mem seedsArr (2 : UInt64).toNat =
      some (vaultSeed ++ [254]) := by decide
  have hSent0 : (mkState 0).readU8 sentinel = 0x77 := by decide
  have hSent254 : (mkState 254).readU8 sentinel = 0x77 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hSpec := (sysCreateProgramAddress_spec seedsArr 2 progPtr outPtr (mkState 255)).2
      (vaultSeed ++ [255]) (by decide) (by decide) (by decide) (Or.inr (by decide)) hDec255
    apply hSpec.1
    rw [hProg255, ← sha256_eq_leanSvm_hash]
    exact vault_bump255_is_on_curve
  · have hFind : tryFindPda vaultSeed ((mkState 0).readBytes progPtr 32) =
        some (expectedVaultPda, 254) := by
      rw [hProg0, tryFindPda_eq_fast]
      exact vault_tryFindPda_fast_eq
    have hSpec := (sysTryFindProgramAddress_spec seedsArr 1 progPtr outPtr bumpOut (mkState 0)).2
      vaultSeed (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
      (Or.inr (by decide)) hDec1
    rcases hSpec.2 expectedVaultPda 254 hFind (by decide) with ⟨s', hOk, hPda, hBump, _, hFrame⟩
    refine ⟨s', hOk, hPda, hBump, ?_⟩
    change s'.mem sentinel = 0x77
    rw [hFrame sentinel (Or.inr (by decide)) (by decide)]
    exact hSent0
  · have hSpec := (sysCreateProgramAddress_spec seedsArr 2 progPtr outPtr (mkState 254)).2
      (vaultSeed ++ [254]) (by decide) (by decide) (by decide) (Or.inr (by decide)) hDec254
    have hDig : Sha256.hash (vaultSeed ++ [254] ++ (mkState 254).readBytes progPtr 32 ++ pdaMarkerBytes) =
        expectedVaultPda := by
      rw [hProg254, ← sha256_eq_leanSvm_hash]
      exact vault_bump254_digest_and_off_curve.1
    have hOff : LeanSVM.Ed25519.isOffCurveBytes
        (Sha256.hash (vaultSeed ++ [254] ++ (mkState 254).readBytes progPtr 32 ++ pdaMarkerBytes)) = true := by
      rw [hDig]
      exact vault_bump254_digest_and_off_curve.2
    rcases hSpec.2 hOff (by decide) with ⟨s', hOk, hPda, hFrame⟩
    refine ⟨s', hOk, ?_, ?_⟩
    · rw [hPda, hDig]
    · change s'.mem sentinel = 0x77
      rw [hFrame sentinel (Or.inr (by decide))]
      exact hSent254

/-- **THEOREM (`return_data_all_modes_kernel_verified`)**:
    Pure kernel verification of `sysSetReturnData` + `sysGetReturnData` across ALL Agave modes:
    1. Empty return data → returns `0` without writing `dataOut` or `progOut`.
    2. Size probe (`maxLen = 0`, even with NULL `(0, 0, 0)` or non-null pointers!) on 16-byte
       return data → returns `16` without writing `dataOut` OR `progOut`.
    3. Truncated copy (`maxLen = 5` on 16-byte return data) → returns FULL `16`, copies exact
       first 5 bytes (`[5..16)` still sentinel `0xBB`), and writes exact 32-byte `testProgId`.
    4. Full copy (`maxLen = 32` on 16-byte return data) → returns `16`, copies all 16 bytes,
       and writes exact 32-byte `testProgId`.
    5. Null pointer with `copyLen > 0` → traps with `.err Err.invalidInstructionData`. -/
theorem return_data_all_modes_kernel_verified :
    let payloadPtr : UInt64 := 0x200000000
    let progOut    : UInt64 := 0x200000040
    let dataOut    : UInt64 := 0x200000080
    let payload : List UInt8 :=
      [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
       0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x0E, 0x0F, 0x10]
    let sEmpty : SvmState :=
      { ((SvmState.empty.writeBytes payloadPtr payload).writeBytes progOut (List.replicate 32 0xBB)).writeBytes
          dataOut (List.replicate 32 0xBB) with
        callerProgramId := testProgId }
    -- 1. Empty return data returns 0 without touching memory
    sysGetReturnData dataOut 32 progOut sEmpty = .ok 0 sEmpty ∧
    -- 2..5. After setting 16-byte return data:
    (∃ sSet, sysSetReturnData payloadPtr 16 sEmpty = .ok () sSet ∧
      -- 2a. Size probe `maxLen = 0` with non-null pointers returns 16 without writing anything
      sysGetReturnData dataOut 0 progOut sSet = .ok 16 sSet ∧
      -- 2b. Size probe `maxLen = 0` with NULL pointers `(0, 0, 0)` succeeds and returns 16
      sysGetReturnData 0 0 0 sSet = .ok 16 sSet ∧
      -- 3. Truncated copy `maxLen = 5` returns full 16, copies 5 bytes, preserves [5] = 0xBB, writes progId
      (∃ sTrunc, sysGetReturnData dataOut 5 progOut sSet = .ok 16 sTrunc ∧
        sTrunc.readBytes dataOut 5 = payload.take 5 ∧
        sTrunc.readU8 (dataOut + 5) = 0xBB ∧
        sTrunc.readBytes progOut 32 = testProgId) ∧
      -- 4. Full copy `maxLen = 32` returns 16, copies all 16 bytes, preserves [16] = 0xBB, writes progId
      (∃ sFull, sysGetReturnData dataOut 32 progOut sSet = .ok 16 sFull ∧
        sFull.readBytes dataOut 16 = payload ∧
        sFull.readU8 (dataOut + 16) = 0xBB ∧
        sFull.readBytes progOut 32 = testProgId) ∧
      -- 5. Null output pointer when copyLen > 0 traps
      sysGetReturnData 0 5 progOut sSet = .err Err.invalidInstructionData sSet ∧
      sysGetReturnData dataOut 5 0 sSet = .err Err.invalidInstructionData sSet) := by
  intro payloadPtr progOut dataOut payload sEmpty
  have hPay : sEmpty.readBytes payloadPtr (16 : UInt64).toNat = payload := by decide
  have hBB5 : sEmpty.readU8 (dataOut + 5) = 0xBB := by decide
  have hBB16 : sEmpty.readU8 (dataOut + 16) = 0xBB := by decide
  constructor
  · exact (sysGetReturnData_spec dataOut 32 progOut sEmpty).1 rfl
  · rcases (sysSetReturnData_spec payloadPtr 16 sEmpty).2 (by decide) (Or.inr (by decide)) with
      ⟨sSet, hSetOk, hRetData, hRetProg, hMemEq⟩
    have hRetPay : sSet.returnData = payload := by rw [hRetData, hPay]
    have hRetLen : sSet.returnData.length = 16 := by rw [hRetPay]; rfl
    have hProgLen : sSet.returnDataProgramId = testProgId := hRetProg
    refine ⟨sSet, hSetOk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := (sysGetReturnData_spec dataOut 0 progOut sSet).2.1 rfl
      rwa [hRetLen] at h
    · have h := (sysGetReturnData_spec 0 0 0 sSet).2.1 rfl
      rwa [hRetLen] at h
    · have hSpec := (sysGetReturnData_spec dataOut 5 progOut sSet).2.2.2
        (by rw [hRetLen]; decide) (by decide) (by decide)
        (Or.inr (by decide)) (by rw [hRetLen]; decide) (by decide)
      rcases hSpec with ⟨sTrunc, hOk, hData, hProg, hFrame⟩
      have hMin5 : min (5 : UInt64).toNat sSet.returnData.length = 5 := by rw [hRetLen]; decide
      refine ⟨sTrunc, ?_, ?_, ?_, ?_⟩
      · rwa [hRetLen] at hOk
      · rw [hMin5, hRetPay] at hData; exact hData
      · change sTrunc.mem (dataOut + 5) = 0xBB
        rw [hFrame (dataOut + 5) (Or.inr (by rw [hMin5]; decide)) (Or.inr (by decide)), hMemEq]
        exact hBB5
      · rw [hProg, hProgLen]; exact pad32_eq_self rfl
    · have hSpec := (sysGetReturnData_spec dataOut 32 progOut sSet).2.2.2
        (by rw [hRetLen]; decide) (by decide) (by decide)
        (Or.inr (by decide)) (by rw [hRetLen]; decide) (by decide)
      rcases hSpec with ⟨sFull, hOk, hData, hProg, hFrame⟩
      have hMin16 : min (32 : UInt64).toNat sSet.returnData.length = 16 := by rw [hRetLen]; decide
      refine ⟨sFull, ?_, ?_, ?_, ?_⟩
      · rwa [hRetLen] at hOk
      · rw [hMin16, hRetPay] at hData; exact hData
      · change sFull.mem (dataOut + 16) = 0xBB
        rw [hFrame (dataOut + 16) (Or.inr (by rw [hMin16]; decide)) (Or.inr (by decide)), hMemEq]
        exact hBB16
      · rw [hProg, hProgLen]; exact pad32_eq_self rfl
    · exact (sysGetReturnData_spec 0 5 progOut sSet).2.2.1 (by rw [hRetLen]; decide) (Or.inl rfl)
    · exact (sysGetReturnData_spec dataOut 5 0 sSet).2.2.1 (by rw [hRetLen]; decide) (Or.inr rfl)

end Proofs

end Examples.PdaReturnData

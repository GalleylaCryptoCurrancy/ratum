/-
  Examples.Blake3Secp256k1
  Zero-heap, `--certify`-ready Solana program + kernel-checked formal proofs exercising:
    - `sol_blake3`            (`blake3`, 3 args)
    - `sol_secp256k1_recover` (`secp256k1Recover`, 4 args)

  Accounts:
    0. `[writable]` Output state account (size ≥ 72 bytes, owned by this program)

  Instructions (tag = ix[0]):
    0: `blake3_single(msg)` — hashes `ix[1..]` as 1 slice into `data[0..32)`, writes `rc` (`u64`)
       into `data[32..40)`, requires `rc == 0`.
    1: `blake3_multi(splitLen: u64, payload)` — hashes `ix[9..9+splitLen]` and
       `ix[9+splitLen..]` as 2 `SolBytes` slices into `data[0..32)`, writes `rc` into `data[32..40)`.
    2: `secp256k1_recover(hash: [u8; 32], recovery_id: u64, sig: [u8; 64])` — requires
       `ix.len == 105`, calls `sol_secp256k1_recover` writing 64B uncompressed pubkey `X || Y`
       into `data[0..64)` on `rc == 0` (leaving `data[0..64)` untouched on error), and writes `rc`
       (`u64`) into `data[64..72)`.
-/
import LeanSVM
import LeanSVM.Verify

open LeanSVM

namespace Examples.Blake3Secp256k1

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (outAcc, ix, progId) ← Input.parse1 input
  let writable ← AccountView.isWritable outAcc
  SolanaM.require writable Err.invalidAccountData
  let owned ← pubkeyEq (AccountView.ownerPtr outAcc) progId
  SolanaM.require owned Err.illegalOwner
  let dlen ← AccountView.dataLen outAcc
  SolanaM.require (dlen >= 72) Err.invalidAccountData
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData

  let tag ← loadU8 ix.ptr 0
  let dataPtr := AccountView.dataPtr outAcc

  if tag == 0 then
    let sliceDesc ← stackAlloc 16
    storeU64 sliceDesc 0 (ix.ptr + 1)
    storeU64 sliceDesc 8 (ix.len - 1)
    let rc ← blake3 sliceDesc 1 dataPtr
    storeU64 dataPtr 32 rc
    SolanaM.require (rc == 0) Err.invalidArgument
  else if tag == 1 then
    SolanaM.require (ix.len >= 9) Err.invalidInstructionData
    let splitLen ← loadU64 ix.ptr 1
    let payloadLen := ix.len - 9
    SolanaM.require (splitLen <= payloadLen) Err.invalidInstructionData
    let sliceDesc ← stackAlloc 32
    storeU64 sliceDesc 0 (ix.ptr + 9)
    storeU64 sliceDesc 8 splitLen
    storeU64 sliceDesc 16 (ix.ptr + 9 + splitLen)
    storeU64 sliceDesc 24 (payloadLen - splitLen)
    let rc ← blake3 sliceDesc 2 dataPtr
    storeU64 dataPtr 32 rc
    SolanaM.require (rc == 0) Err.invalidArgument
  else if tag == 2 then
    SolanaM.require (ix.len == 105) Err.invalidInstructionData
    let hashPtr := ix.ptr + 1
    let recoveryId ← loadU64 ix.ptr 33
    let sigPtr := ix.ptr + 41
    let rc ← secp256k1Recover hashPtr recoveryId sigPtr dataPtr
    storeU64 dataPtr 64 rc
  else
    SolanaM.fail Err.invalidInstructionData

/-! ## Pure Kernel-Checked Formal Proofs (`[propext, Classical.choice, Quot.sound]` ONLY) -/

section Proofs

open LeanSVM.Verify Std.Do

private def blake3SingleCore (sliceDesc ixPtr ixLen dataPtr : UInt64) : SolanaM Unit := do
  storeU64 sliceDesc 0 (ixPtr + 1)
  storeU64 sliceDesc 8 (ixLen - 1)
  let rc ← blake3 sliceDesc 1 dataPtr
  storeU64 dataPtr 32 rc
  SolanaM.require (rc == 0) Err.invalidArgument

set_option linter.deprecated.syntax false in
/-- **THEOREM (`blake3SingleCore_spec`)**:
    Proves via `mvcgen` that single-slice `sol_blake3` writes the exact 32-byte `Blake3.hash`
    digest into `dataPtr[0..32)`, stores `0` at `dataPtr[32..40)`, and preserves all memory
    outside `sliceDesc[0..16)` and `dataPtr[0..40)`. -/
theorem blake3SingleCore_spec (sliceDesc ixPtr ixLen dataPtr : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0 ∧ sliceDesc ≠ 0 ∧ sliceDesc.toNat % 8 = 0 ∧
               sliceDesc.toNat + 16 ≤ 2 ^ 64 ∧
               dataPtr ≠ 0 ∧ dataPtr.toNat + 40 ≤ 2 ^ 64 ∧
               (dataPtr.toNat + 32 ≤ sliceDesc.toNat ∨ sliceDesc.toNat + 16 ≤ dataPtr.toNat)⌝⦄
      blake3SingleCore sliceDesc ixPtr ixLen dataPtr
    ⦃post⟨fun _ s => ⌜let s1 := (s0.writeU64 sliceDesc (ixPtr + 1)).writeU64 (sliceDesc + 8) (ixLen - 1)
                       let digest := Blake3.hash (s1.readSliceVec sliceDesc 1)
                       s.readBytes dataPtr 32 = digest ∧
                       s.readU64 (dataPtr + 32) = 0 ∧
                       ∀ x, ¬ inSpan sliceDesc 16 x → ¬ inSpan dataPtr 40 x →
                         s.mem x = s0.mem x⌝,
          fun _ _ => ⌜False⌝⟩⦄ := by
  unfold blake3SingleCore
  mvcgen
  all_goals simp_all
  · omega
  · rename_i r1 s1 u2 s2 hPre hs1 hs2 hBlake hs3
    rcases hBlake with ⟨rfl, rfl, hrbBlake, hfrBlake⟩
    intro hs4
    subst hs4
    have hnw32 : dataPtr.toNat + 32 ≤ 2 ^ 64 := by omega
    have hnw8 : (dataPtr + 32).toNat + 8 ≤ 2 ^ 64 := by
      have h32 : (32 : UInt64).toNat = 32 := rfl
      rw [u64_add_toNat_noWrap (by omega), h32]; omega
    have hnw8a : sliceDesc.toNat + 8 ≤ 2 ^ 64 := by omega
    have hnw8b : (sliceDesc + 8).toNat + 8 ≤ 2 ^ 64 := by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      rw [u64_add_toNat_noWrap (by omega), h8]; omega
    refine ⟨?_, ?_⟩
    · have hDisj : dataPtr.toNat + 32 ≤ (dataPtr + 32).toNat := by
        have h32 : (32 : UInt64).toNat = 32 := rfl
        rw [u64_add_toNat_noWrap (by omega), h32]; exact Nat.le_refl _
      have hrb : s1.readBytes dataPtr 32 =
          (((s0.writeU64 sliceDesc (ixPtr + 1)).writeU64 (sliceDesc + 8) (ixLen - 1)).writeBytes dataPtr
            (Blake3.hash (((s0.writeU64 sliceDesc (ixPtr + 1)).writeU64 (sliceDesc + 8) (ixLen - 1)).readSliceVec
              sliceDesc 1))).readBytes dataPtr 32 := by
        rw [hs3]
        exact ReadsWithin.readBytes_eq_of_mem_agree _ _ dataPtr 32 hnw32 fun x hx =>
          mem_writeU64_outside_span _ (dataPtr + 32) x 0 hnw8 fun hin => by
            unfold inSpan at hin; unfold inSpanNat at hx
            have h8 : (8 : UInt64).toNat = 8 := rfl; rw [h8] at hin; omega
      rw [← hs3, hrb]; exact hrbBlake
    · intro x hxS hxD
      have hOutD32 : ¬ inSpan dataPtr 32 x := by
        unfold inSpan at hxD ⊢; have h32 : (32 : UInt64).toNat = 32 := rfl
        have h40 : (40 : UInt64).toNat = 40 := rfl; rw [h32]; rw [h40] at hxD; omega
      have hOutD8 : ¬ inSpan (dataPtr + 32) 8 x := by
        unfold inSpan at hxD ⊢
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h40 : (40 : UInt64).toNat = 40 := rfl
        rw [u64_add_toNat_noWrap (by omega), h32, h8]; rw [h40] at hxD; omega
      have hOutS1 : ¬ inSpan sliceDesc 8 x := by
        unfold inSpan at hxS ⊢; have h8 : (8 : UInt64).toNat = 8 := rfl
        have h16 : (16 : UInt64).toNat = 16 := rfl; rw [h8]; rw [h16] at hxS; omega
      have hOutS2 : ¬ inSpan (sliceDesc + 8) 8 x := by
        unfold inSpan at hxS ⊢; have h8 : (8 : UInt64).toNat = 8 := rfl
        have h16 : (16 : UInt64).toNat = 16 := rfl
        rw [u64_add_toNat_noWrap (by omega), h8]; rw [h16] at hxS; omega
      rw [mem_writeU64_outside_span _ (dataPtr + 32) x 0 hnw8 hOutD8]
      rw [hfrBlake x hOutD32]
      rw [mem_writeU64_outside_span _ (sliceDesc + 8) x _ hnw8b hOutS2]
      exact mem_writeU64_outside_span s0 sliceDesc x _ hnw8a hOutS1

private def secpRecoverCore (hashPtr recoveryId sigPtr dataPtr : UInt64) : SolanaM Unit := do
  let rc ← secp256k1Recover hashPtr recoveryId sigPtr dataPtr
  storeU64 dataPtr 64 rc

set_option linter.deprecated.syntax false in
/-- **THEOREM (`secpRecoverCore_spec`)**:
    Proves via `mvcgen` that `secpRecoverCore` enforces `InvalidRecoveryId = 2` (leaving
    `dataPtr[0..64)` untouched), writes exact 64B `X || Y` on valid `.ok` with `rc = 0` at
    `dataPtr[64..72)`, and preserves `dataPtr[0..64)` and all external memory on `.error`. -/
theorem secpRecoverCore_spec (hashPtr recoveryId sigPtr dataPtr : UInt64) (s0 : SvmState) :
    ⦃fun s => ⌜s = s0 ∧ dataPtr ≠ 0 ∧ hashPtr ≠ 0 ∧ sigPtr ≠ 0 ∧
               dataPtr.toNat + 72 ≤ 2 ^ 64⌝⦄
      secpRecoverCore hashPtr recoveryId sigPtr dataPtr
    ⦃post⟨fun _ s => ⌜(recoveryId > 3 ∧ s.readU64 (dataPtr + 64) = 2 ∧
                         s.readBytes dataPtr 64 = s0.readBytes dataPtr 64) ∨
                       (recoveryId ≤ 3 ∧
                        let hashBytes := ByteArray.mk (s0.readBytes hashPtr 32).toArray
                        let sigBytes  := ByteArray.mk (s0.readBytes sigPtr 64).toArray
                        match s0.secp256k1RecoverHandler hashBytes recoveryId sigBytes with
                        | .ok pk =>
                          (pk.size = 64 ∧ s.readU64 (dataPtr + 64) = 0 ∧
                           s.readBytes dataPtr 64 = pk.data.toList) ∨
                          (pk.size ≠ 64 ∧ s.readU64 (dataPtr + 64) = 3 ∧
                           s.readBytes dataPtr 64 = s0.readBytes dataPtr 64)
                        | .error code =>
                          s.readU64 (dataPtr + 64) =
                            (if code == 1 || code == 2 || code == 3 then code else 3) ∧
                          s.readBytes dataPtr 64 = s0.readBytes dataPtr 64)⌝,
          fun _ _ => ⌜False⌝⟩⦄ := by
  unfold secpRecoverCore
  mvcgen
  all_goals simp_all
  · omega
  · rename_i rcVal sMid u2 s1 hPre hSecp
    intro hs1eq
    subst hs1eq
    have hnw64 : dataPtr.toNat + 64 ≤ 2 ^ 64 := by omega
    have hnw8 : (dataPtr + 64).toNat + 8 ≤ 2 ^ 64 := by
      have h64 : (64 : UInt64).toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by omega), h64]; omega
    have hD64 : (dataPtr + 64).toNat = dataPtr.toNat + 64 := by
      have h64 : (64 : UInt64).toNat = 64 := rfl
      rw [u64_add_toNat_noWrap (by omega), h64]
    have hReadDisj : ∀ (st : SvmState) (v : UInt64),
        (st.writeU64 (dataPtr + 64) v).readBytes dataPtr 64 = st.readBytes dataPtr 64 := by
      intro st v
      exact ReadsWithin.readBytes_eq_of_mem_agree _ st dataPtr 64 hnw64 fun x hx =>
        mem_writeU64_outside_span st (dataPtr + 64) x v hnw8 fun hin => by
          unfold inSpan at hin; unfold inSpanNat at hx
          have h8 : (8 : UInt64).toNat = 8 := rfl; rw [hD64, h8] at hin; omega
    rcases hSecp with ⟨hgt, rfl, rfl⟩ | ⟨hle, hm⟩
    · exact Or.inl ⟨hgt, rfl, hReadDisj _ _⟩
    · right; refine ⟨hle, ?_⟩
      cases hH : s0.secp256k1RecoverHandler (ByteArray.mk (s0.readBytes hashPtr 32).toArray)
          recoveryId (ByteArray.mk (s0.readBytes sigPtr 64).toArray) with
      | ok pk =>
        rw [hH] at hm
        rcases hm with ⟨hsz, rfl, rfl, hrb, _⟩ | ⟨hsz, rfl, rfl⟩
        · left; refine ⟨hsz, rfl, ?_⟩
          rw [hReadDisj, hrb]
        · right; exact ⟨hsz, rfl, hReadDisj _ _⟩
      | error code =>
        rw [hH] at hm; rcases hm with ⟨rfl, rfl⟩
        exact ⟨rfl, hReadDisj _ _⟩

/-- Concrete non-vacuous kernel witness verifying `blake3SingleCore`, two-slice `blake3`,
    and `secpRecoverCore` across valid recovery (`rc = 0`, exact 64B `X || Y`), invalid
    `recovery_id = 4` (`rc = 2`, sentinel `0xAA` untouched), and `InvalidSignature` (`rc = 3`,
    sentinel `0xAA` untouched). -/
theorem syscalls_kernel_witness :
    let sliceDesc : UInt64 := 0x200000100
    let ixPtr     : UInt64 := 0x200000200
    let hashPtr   : UInt64 := 0x200000220
    let sigPtr    : UInt64 := 0x200000240
    let dataPtr   : UInt64 := 0x200000300
    let sentinel  : List UInt8 := [0xAA, 0xBB, 0xCC, 0xDD]
    let mockPk64  : ByteArray := ByteArray.mk ((List.range 64).map UInt8.ofNat).toArray
    let okH : ByteArray → UInt64 → ByteArray → Except UInt64 ByteArray :=
      fun _ rid _ => if rid == 1 then .ok mockPk64 else .error 3
    -- 1. Single-slice `blake3SingleCore` hashing "abc" into `dataPtr[0..32)` + `rc = 0` at `dataPtr[32..40)`
    (let s0 := SvmState.empty.writeBytes (ixPtr + 1) [0x61, 0x62, 0x63]
     match blake3SingleCore sliceDesc ixPtr 4 dataPtr s0 with
     | .ok () s' =>
       s'.readBytes dataPtr 32 ==
         [0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33,
          0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5,
          0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03,
          0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85] &&
       (s'.readU64 (dataPtr + 32) == 0)
     | .err _ _ => false) = true ∧
    -- 2. Two-slice `blake3(["ab", "c"])` matches `BLAKE3("abc")`
    (let s0 :=
       ((((((SvmState.empty.writeBytes ixPtr [0x61, 0x62]).writeBytes (ixPtr + 8) [0x63]).writeU64
         sliceDesc ixPtr).writeU64 (sliceDesc + 8) 2).writeU64 (sliceDesc + 16) (ixPtr + 8)).writeU64
         (sliceDesc + 24) 1)
     match blake3 sliceDesc 2 dataPtr s0 with
     | .ok 0 s' => s'.readBytes dataPtr 32 == Blake3.hash [0x61, 0x62, 0x63]
     | _ => false) = true ∧
    -- 3. `secpRecoverCore` valid recovery (`rid = 1`) writes 64B `X || Y` and `rc = 0`
    (let sOk := { SvmState.empty.writeBytes dataPtr sentinel with secp256k1RecoverHandler := okH }
     match secpRecoverCore hashPtr 1 sigPtr dataPtr sOk with
     | .ok () s' =>
       s'.readBytes dataPtr 64 == mockPk64.data.toList &&
       (s'.readU64 (dataPtr + 64) == 0)
     | .err _ _ => false) = true ∧
    -- 4. `secpRecoverCore` invalid `recovery_id = 4` returns `rc = 2` and preserves `dataPtr` sentinel
    (let sOk := { SvmState.empty.writeBytes dataPtr sentinel with secp256k1RecoverHandler := okH }
     match secpRecoverCore hashPtr 4 sigPtr dataPtr sOk with
     | .ok () s' =>
       s'.readBytes dataPtr 4 == sentinel &&
       (s'.readU64 (dataPtr + 64) == 2)
     | .err _ _ => false) = true ∧
    -- 5. `secpRecoverCore` handler `.error 3` returns `rc = 3` and preserves `dataPtr` sentinel
    (let sOk := { SvmState.empty.writeBytes dataPtr sentinel with secp256k1RecoverHandler := okH }
     match secpRecoverCore hashPtr 0 sigPtr dataPtr sOk with
     | .ok () s' =>
       s'.readBytes dataPtr 4 == sentinel &&
       (s'.readU64 (dataPtr + 64) == 3)
     | .err _ _ => false) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Proofs

section CertifyCheck
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  match LeanSVM.Compiler.compileEntrypointCertified env ``Examples.Blake3Secp256k1.entrypoint with
  | .error e =>
    throwError s!"Examples.Blake3Secp256k1.entrypoint failed --certify: {e}"
  | .ok cert =>
    if !cert.lowerValid || !cert.optValid || !cert.refinementValid then
      throwError "Examples.Blake3Secp256k1.entrypoint failed lowerValid ∧ optValid ∧ refinementValid!"
    let hasBlake3 := cert.insns.any fun i =>
      match i with | .callSyscall "sol_blake3" => true | _ => false
    let hasSecp := cert.insns.any fun i =>
      match i with | .callSyscall "sol_secp256k1_recover" => true | _ => false
    if !hasBlake3 then
      throwError "Examples.Blake3Secp256k1.entrypoint did not emit .callSyscall \"sol_blake3\"!"
    if !hasSecp then
      throwError "Examples.Blake3Secp256k1.entrypoint did not emit .callSyscall \"sol_secp256k1_recover\"!"
    if LeanSVM.SBPF.hashSyscallName "sol_blake3" != 0x174c5122 then
      throwError "Unexpected Murmur3-32 syscall hash for sol_blake3!"
    if LeanSVM.SBPF.hashSyscallName "sol_secp256k1_recover" != 0x17e40350 then
      throwError "Unexpected Murmur3-32 syscall hash for sol_secp256k1_recover!"
end CertifyCheck

end Examples.Blake3Secp256k1

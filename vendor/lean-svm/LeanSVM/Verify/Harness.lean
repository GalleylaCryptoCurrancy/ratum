/-
  LeanSVM.Verify.Harness
  Executable `SvmState` builder and witness/counterexample harness for `LeanSVM` programs.
  Provides declarative `HarnessAcc` / `HarnessTx` builders, `serializeTxWithCpi`-backed
  execution (`build`, `run`, `succeeds`, `errCode?`), post-state account inspection
  (`accPtrAt`, `readAcc*`), and pure kernel-checked `decide`/`rfl` smoke tests.

  Pure Lean 4 kernel: 0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import LeanSVM.Verify.ChainExt

namespace LeanSVM.Verify.Harness

open LeanSVM
open LeanSVM.Verify

/-! ### 1. Declarative Builders & Byte / Pubkey Helpers -/

/-- Declarative specification of a single transaction account for executable testing. -/
structure HarnessAcc where
  key        : Pubkey
  owner      : Pubkey := Pubkey.zero
  lamports   : UInt64 := 0
  data       : ByteArray := ByteArray.empty
  isSigner   : Bool := false
  isWritable : Bool := false
  executable : Bool := false
  deriving Inhabited

/-- Declarative specification of a Solana transaction for executable `SvmState` testing. -/
structure HarnessTx where
  programId     : Pubkey
  accounts      : List HarnessAcc := []
  ixData        : ByteArray := ByteArray.empty
  slot          : UInt64 := 0
  epoch         : UInt64 := 0
  unixTimestamp : UInt64 := 0
  rent          : RentSysvar := {}
  cpiHandler    : VerifyCpiHandler := defaultCpiHandler

/-- Construct a `ByteArray` from a `List UInt8`. -/
def bytesOfList (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

/-- Encode a `UInt32` in little-endian byte order. -/
def u32LeBytes (v : UInt32) : List UInt8 :=
  [ v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8 ]

/-- Encode a `UInt64` in little-endian byte order. -/
def u64LeBytes (v : UInt64) : List UInt8 :=
  [ v.toUInt8,
    (v >>> 8).toUInt8,
    (v >>> 16).toUInt8,
    (v >>> 24).toUInt8,
    (v >>> 32).toUInt8,
    (v >>> 40).toUInt8,
    (v >>> 48).toUInt8,
    (v >>> 56).toUInt8 ]

/-- Construct a deterministic, non-zero test `Pubkey` tagged by `tag`. -/
def testPubkey (tag : UInt8) : Pubkey :=
  ⟨tag.toUInt64, 0, 0, 1⟩

/-! ### 2. Conversion & Execution Helpers -/

private def toChainAcct (a : HarnessAcc) : ChainAcct :=
  { key        := a.key
    owner      := a.owner
    lamports   := a.lamports
    data       := a.data
    executable := a.executable }

private def lookupAcct (accs : List HarnessAcc) (k : Pubkey) : Option ChainAcct :=
  (accs.find? (fun a => a.key == k)).map toChainAcct

/-- Convert `HarnessTx` into a `Chain` state with an automatically discharged `keysConsistent` proof. -/
def HarnessTx.toChain (tx : HarnessTx) : Chain :=
  { accts         := lookupAcct tx.accounts
    slot          := tx.slot
    epoch         := tx.epoch
    unixTimestamp := tx.unixTimestamp
    rent          := tx.rent
    keysConsistent := by
      intro k ca h
      unfold lookupAcct at h
      cases hf : tx.accounts.find? (fun a => a.key == k) with
      | none => simp [hf] at h
      | some a =>
        have hEq := List.find?_some hf
        simp only [hf, Option.map_some, Option.some.injEq] at h
        rw [← h]
        exact beq_iff_eq.mp hEq }

/-- Extract the transaction's `TxAccMeta` list from `tx.accounts`. -/
def HarnessTx.toMetas (tx : HarnessTx) : List TxAccMeta :=
  tx.accounts.map fun a => { key := a.key, isWritable := a.isWritable }

/-- Extract the transaction's verified signer pubkeys from `tx.accounts`. -/
def HarnessTx.toSigners (tx : HarnessTx) : List Pubkey :=
  (tx.accounts.filter fun a => a.isSigner).map fun a => a.key

/-- Build the serialized `(SvmState, ACC_MEM_LO)` pair via `serializeTxWithCpi`. -/
def HarnessTx.build (tx : HarnessTx) : SvmState × Ptr :=
  (serializeTxWithCpi tx.toChain tx.toMetas tx.toSigners tx.ixData tx.programId tx.cpiHandler, ACC_MEM_LO)

/-- Execute `handler` against the serialized initial state of `tx`. -/
def HarnessTx.run (tx : HarnessTx) (handler : Ptr → SolanaM Unit) : SvmStep Unit :=
  let (s, input) := tx.build
  handler input s

/-- Return `true` iff executing `handler` on `tx` terminates with `.ok () _`. -/
def HarnessTx.succeeds (tx : HarnessTx) (handler : Ptr → SolanaM Unit) : Bool :=
  match tx.run handler with
  | .ok () _ => true
  | .err _ _ => false

/-- Return `none` on `.ok () _`, or `some code` on `.err code _`. -/
def HarnessTx.errCode? (tx : HarnessTx) (handler : Ptr → SolanaM Unit) : Option UInt64 :=
  match tx.run handler with
  | .ok () _ => none
  | .err c _ => some c

/-! ### 3. Post-State Account Inspection Helpers -/

/-- Exact serialized pointer to account `idx` in `tx`, matching `serializeTx`. -/
def accPtrAt (tx : HarnessTx) (idx : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs tx.toChain tx.toMetas tx.toSigners) idx

/-- Read the lamport balance of serialized account `acc`. -/
def readAccLamports (s : SvmState) (acc : Ptr) : UInt64 :=
  s.readU64 (acc + ABI.accLamportsOffset)

/-- Read the 32-byte owner `Pubkey` of serialized account `acc`. -/
def readAccOwner (s : SvmState) (acc : Ptr) : Pubkey :=
  accOwner s acc

/-- Read the data byte length of serialized account `acc`. -/
def readAccDataLen (s : SvmState) (acc : Ptr) : UInt64 :=
  s.readU64 (acc + ABI.accDataLenOffset)

/-- Read one byte at offset `off` inside serialized account `acc`'s data. -/
def readAccDataU8 (s : SvmState) (acc : Ptr) (off : UInt64 := 0) : UInt8 :=
  s.readU8 (AccountView.dataPtr acc + off)

/-- Read a little-endian `UInt64` at offset `off` inside serialized account `acc`'s data. -/
def readAccDataU64 (s : SvmState) (acc : Ptr) (off : UInt64 := 0) : UInt64 :=
  s.readU64 (AccountView.dataPtr acc + off)

/-- Read all data bytes of serialized account `acc` as a `ByteArray`. -/
def readAccDataBytes (s : SvmState) (acc : Ptr) : ByteArray :=
  readByteArray s (AccountView.dataPtr acc) (readAccDataLen s acc).toNat

/-! ### 4. Kernel-Checked Witness & Counterexample Smoke Tests -/

private def sampleHandler (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let acc := Input.firstAccount input
  AccountView.requireNonDup acc
  let auth ← AccountView.nextCursor acc
  AccountView.requireNonDup auth
  let after ← AccountView.nextCursor auth
  let ix ← Input.instructionDataAt after
  let progIdPtr ← Input.programIdAt after
  requireWritable acc
  requireKeyEq (AccountView.ownerPtr acc) progIdPtr Err.incorrectProgramId
  requireSigner auth
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  let cur ← AccountView.readDataU64 acc 0
  let delta ← rawLoadU64 ix.ptr
  let nxt ← checkedAdd64 cur delta
  AccountView.writeDataU64 acc 0 nxt

private def demoProgId : Pubkey := testPubkey 10
private def demoDataKey : Pubkey := testPubkey 1
private def demoAuthKey : Pubkey := testPubkey 2

private def baseWitnessTx : HarnessTx :=
  { programId := demoProgId
    accounts :=
      [ { key := demoDataKey
          owner := demoProgId
          lamports := 1000
          data := bytesOfList (u64LeBytes 10)
          isWritable := true },
        { key := demoAuthKey
          lamports := 500
          isSigner := true } ]
    ixData := bytesOfList (u64LeBytes 32) }

theorem witness_succeeds : baseWitnessTx.succeeds sampleHandler = true := by
  decide

theorem witness_errCode_none : baseWitnessTx.errCode? sampleHandler = none := by
  decide

theorem witness_post_state :
    (match baseWitnessTx.run sampleHandler with
     | .ok () s =>
         let p0 := accPtrAt baseWitnessTx 0
         let p1 := accPtrAt baseWitnessTx 1
         readAccDataU64 s p0 0 == 42 &&
         readAccDataU8 s p0 0 == 42 &&
         readAccDataLen s p0 == 8 &&
         readAccLamports s p0 == 1000 &&
         readAccOwner s p0 == demoProgId &&
         readAccLamports s p1 == 500 &&
         (readAccDataBytes s p0).data.toList == u64LeBytes 42
     | .err _ _ => false) = true := by
  decide

private def readOnlyCounterTx : HarnessTx :=
  { baseWitnessTx with
    accounts :=
      [ { key := demoDataKey, owner := demoProgId, lamports := 1000,
          data := bytesOfList (u64LeBytes 10), isWritable := false },
        { key := demoAuthKey, lamports := 500, isSigner := true } ] }

private def wrongOwnerCounterTx : HarnessTx :=
  { baseWitnessTx with
    accounts :=
      [ { key := demoDataKey, owner := testPubkey 99, lamports := 1000,
          data := bytesOfList (u64LeBytes 10), isWritable := true },
        { key := demoAuthKey, lamports := 500, isSigner := true } ] }

private def missingSignerCounterTx : HarnessTx :=
  { baseWitnessTx with
    accounts :=
      [ { key := demoDataKey, owner := demoProgId, lamports := 1000,
          data := bytesOfList (u64LeBytes 10), isWritable := true },
        { key := demoAuthKey, lamports := 500, isSigner := false } ] }

theorem counterexample_readonly_rejected :
    readOnlyCounterTx.errCode? sampleHandler = some Err.invalidAccountData := by
  decide

theorem counterexample_wrong_owner_rejected :
    wrongOwnerCounterTx.errCode? sampleHandler = some Err.incorrectProgramId := by
  decide

theorem counterexample_missing_signer_rejected :
    missingSignerCounterTx.errCode? sampleHandler = some Err.missingRequiredSignature := by
  decide

end LeanSVM.Verify.Harness

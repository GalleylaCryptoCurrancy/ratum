/-
  LeanSVM.Verify.UpgradeAuth
  Generic Agave `BPFUpgradeableLoader` (`BPFLoaderUpgradeab1e11111111111111111111111`)
  `ProgramData` account parser and immutability theorem (`bpfUpgradeable_frozen_irreversible`):
  once `upgradeAuthorityOption = 0` (`None`), NO `Upgrade` or `SetAuthority` instruction can
  ever succeed, so deployed program ELF bytes are permanently frozen.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.World

namespace LeanSVM.Verify

/-- Canonical `BPFLoaderUpgradeab1e11111111111111111111111` program ID
    (`02a8f6914e88a1b0e210153ef763ae2b00c2b93d16c124d2c0537a1004800000` in LE 4×`UInt64`). -/
def bpfUpgradeableLoaderProgId : Pubkey :=
  ⟨0xb0a1884e91f6a802, 0x2bae63f73e1510e2, 0xd224c1163db9c200, 0x00008004107a53c0⟩

/-- Kernel-decided byte verification that `bpfUpgradeableLoaderProgId` encodes the exact 32-byte
    Solana `BPFLoaderUpgradeab1e11111111111111111111111` Base58-decoded public key
    `02a8f6914e88a1b0e210153ef763ae2b00c2b93d16c124d2c0537a1004800000`. -/
theorem bpfUpgradeableLoaderProgId_bytes :
    (List.range 32).map (pubkeyByte bpfUpgradeableLoaderProgId) =
      [ 0x02, 0xa8, 0xf6, 0x91, 0x4e, 0x88, 0xa1, 0xb0,
        0xe2, 0x10, 0x15, 0x3e, 0xf7, 0x63, 0xae, 0x2b,
        0x00, 0xc2, 0xb9, 0x3d, 0x16, 0xc1, 0x24, 0xd2,
        0xc0, 0x53, 0x7a, 0x10, 0x04, 0x80, 0x00, 0x00 ] := by
  decide

/-- Byte offset of the 4-byte `UpgradeableLoaderState` enum tag (`3 = ProgramData`). -/
def PROGRAM_DATA_TAG_OFF : Nat := 0
/-- Byte offset of the 8-byte `slot` field in `ProgramData`. -/
def PROGRAM_DATA_SLOT_OFF : Nat := 4
/-- Byte offset of the 1-byte `Option<Pubkey>` discriminant for `upgrade_authority_address`. -/
def PROGRAM_DATA_AUTH_OPT_OFF : Nat := 12
/-- Byte offset of the 32-byte `upgrade_authority_address` (when `authOpt = 1`). -/
def PROGRAM_DATA_AUTH_KEY_OFF : Nat := 13
/-- Header size of `UpgradeableLoaderState::ProgramData` (ELF bytes begin at offset 45). -/
def PROGRAM_DATA_HEADER_SIZE : Nat := 45

/-- Predicate: `a` is a valid `BPFUpgradeableLoader` `ProgramData` account. -/
def ChainAcct.isProgramData (a : ChainAcct) : Prop :=
  a.owner = bpfUpgradeableLoaderProgId ∧
  PROGRAM_DATA_HEADER_SIZE ≤ a.data.size ∧
  byteArrayReadU32 a.data PROGRAM_DATA_TAG_OFF = 3

/-- Predicate: `a` is a permanently frozen `ProgramData` account (`upgrade_authority = None`,
    i.e., `data[12] = 0`). -/
def ChainAcct.isFrozenProgramData (a : ChainAcct) : Prop :=
  a.isProgramData ∧ byteArrayRead a.data PROGRAM_DATA_AUTH_OPT_OFF = 0

/-- Extract the optional upgrade authority pubkey from a `ProgramData` account. -/
def ChainAcct.upgradeAuthority (a : ChainAcct) : Option Pubkey :=
  if byteArrayRead a.data PROGRAM_DATA_AUTH_OPT_OFF = 1 then
    some (byteArrayReadPubkey a.data PROGRAM_DATA_AUTH_KEY_OFF)
  else
    none

theorem ChainAcct.isFrozenProgramData_auth_none {a : ChainAcct}
    (h : a.isFrozenProgramData) : a.upgradeAuthority = none := by
  unfold ChainAcct.upgradeAuthority
  rw [h.2]
  rfl

/-- Exact Agave `BPFUpgradeableLoader` transition relation for a `ProgramData` account:
    - `upgrade`: requires `upgrade_authority = some auth` AND `auth ∈ signers`; may replace
      ELF bytes `[45..)` and `slot`.
    - `setAuthority`: requires `upgrade_authority = some auth` AND `auth ∈ signers`; may
      update `upgrade_authority` to `none` (burn) or `some newAuth` (leaves ELF bytes intact).
    - `noop`: any non-upgrade / external transaction (leaves `ProgramData` bytes untouched). -/
inductive BpfLoaderStep (pdKey : Pubkey) : Chain → Chain → Prop where
  | upgrade {c c' : Chain} {a a' : ChainAcct} {auth : Pubkey} (signers : List Pubkey)
      (hGet : c.accts pdKey = some a)
      (hPd  : a.isProgramData)
      (hAuth : a.upgradeAuthority = some auth)
      (hSig : auth ∈ signers)
      (hNew : c'.accts pdKey = some a')
      (hNewPd : a'.isProgramData)
      (hSameAuth : a'.upgradeAuthority = some auth) :
      BpfLoaderStep pdKey c c'
  | setAuthority {c c' : Chain} {a a' : ChainAcct} {auth : Pubkey} (signers : List Pubkey)
      (hGet : c.accts pdKey = some a)
      (hPd  : a.isProgramData)
      (hAuth : a.upgradeAuthority = some auth)
      (hSig : auth ∈ signers)
      (hNew : c'.accts pdKey = some a')
      (hNewPd : a'.isProgramData)
      (hElfSame : a'.data.size = a.data.size ∧
        ∀ i, PROGRAM_DATA_HEADER_SIZE ≤ i → i < a.data.size →
          byteArrayRead a'.data i = byteArrayRead a.data i) :
      BpfLoaderStep pdKey c c'
  | noop {c c' : Chain}
      (hSame : c'.accts pdKey = c.accts pdKey) :
      BpfLoaderStep pdKey c c'

/-- Multi-step trace of `BPFUpgradeableLoader` transitions. -/
inductive BpfLoaderTrace (pdKey : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : BpfLoaderTrace pdKey c c
  | step {c0 c1 c2 : Chain}
      (hTr : BpfLoaderTrace pdKey c0 c1)
      (hS  : BpfLoaderStep pdKey c1 c2) :
      BpfLoaderTrace pdKey c0 c2

/-- **THEOREM (`bpfUpgradeable_frozen_irreversible`, Z3 Generic Immutability)**:
    Once a `BPFUpgradeableLoader` `ProgramData` account has `upgrade_authority = None`
    (`isFrozenProgramData`), NO `Upgrade` or `SetAuthority` instruction can EVER succeed:
    the `ProgramData` account (and hence its deployed ELF bytes) is permanently identical
    across every reachable future `Chain` state! -/
theorem bpfUpgradeable_frozen_irreversible {pdKey : Pubkey} {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : BpfLoaderTrace pdKey c0 cN)
    (hInit : c0.accts pdKey = some a0)
    (hFrozen : a0.isFrozenProgramData) :
    cN.accts pdKey = some a0 ∧ a0.isFrozenProgramData := by
  induction hTr with
  | refl => exact ⟨hInit, hFrozen⟩
  | step _ hStep ih =>
    rcases ih with ⟨hCur, hFrz⟩
    cases hStep with
    | upgrade _ hGet _ hAuth =>
      rw [hCur] at hGet; cases hGet
      rw [ChainAcct.isFrozenProgramData_auth_none hFrz] at hAuth; cases hAuth
    | setAuthority _ hGet _ hAuth =>
      rw [hCur] at hGet; cases hGet
      rw [ChainAcct.isFrozenProgramData_auth_none hFrz] at hAuth; cases hAuth
    | noop hSame =>
      exact ⟨hSame.trans hCur, hFrz⟩

end LeanSVM.Verify

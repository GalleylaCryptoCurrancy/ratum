/-
  Ratum.Layout — Minimal 81-byte `Vault` layout, discriminators, PDA seeds,
  pure validation predicates, and on-chain getters/writers (SPEC.md v0.2).
-/
import LeanSVM
import Ratum.Core

open LeanSVM
open Ratum.Core

namespace Ratum

/-! ### Instruction discriminators & payload lengths -/

namespace Disc
  /-- `b"VLTINIT2"` (LE u64) -/
  abbrev DISC_INIT     : UInt64 := 0x3254494e49544c56
  /-- `b"WITHDRW2"` (LE u64) -/
  abbrev DISC_WITHDRAW : UInt64 := 0x3257524448544957

  abbrev INIT_DATA_LEN     : UInt64 := 16
  abbrev WITHDRAW_DATA_LEN : UInt64 := 16
end Disc

/-! ### PDA seed constants -/

namespace VaultSeeds
  /-- Literal `"vault"` (5 bytes) packed as little-endian u64. -/
  abbrev PREFIX_LEN  : UInt64 := 5
  abbrev PREFIX_WORD : UInt64 := 0x000000746c756176
  /-- Number of non-bump seeds: `["vault", authority, token_account]`. -/
  abbrev COUNT : UInt64 := 3

  /-- Populate `s` with the 3 non-bump seeds `["vault", authorityKey, tokenAccountKey]`. -/
  @[inline] def fill (s : Seeds) (authorityKey tokenAccountKey : Ptr) : SolanaM Unit := do
    Seeds.lit8 s 0 PREFIX_LEN PREFIX_WORD
    Seeds.key  s 1 authorityKey
    Seeds.key  s 2 tokenAccountKey
end VaultSeeds

/-! ### `Vault` (81-byte account layout) -/

namespace Vault
  /-- `b"RATUM002"` (LE u64) -/
  abbrev VAULT_DISC : UInt64 := 0x3230304d55544152
  abbrev SIZE       : UInt64 := 81

  abbrev OFF_DISC          : UInt64 := 0
  abbrev OFF_AUTHORITY     : UInt64 := 8
  abbrev OFF_TOKEN_ACCOUNT : UInt64 := 40
  abbrev OFF_UNLOCK_SLOT   : UInt64 := 72
  abbrev OFF_BUMP          : UInt64 := 80

  /-! #### Pure validation predicates (shared between on-chain code and formal proofs) -/

  /-- An account is uninitialized iff `dataLen == 0`, `lamports == 0`, and System-owned. -/
  @[inline] def isUninitialized (dataLen lamports : UInt64) (isSystemOwned : Bool) : Bool :=
    dataLen == 0 && lamports == 0 && isSystemOwned

  /-- `Vault` header check: owned by this program, exact 81-byte length, `RATUM002` disc. -/
  @[inline] def isValidVaultHeader (ownerMatches : Bool) (dataLen disc : UInt64) : Bool :=
    ownerMatches && dataLen == SIZE && disc == VAULT_DISC

  /-- SPL Token Account validation for `Init`: owned by SPL Token, 165 bytes,
      `owner == vault_pda`, initialized (`state == 1`), no delegate (`delegate_option == 0`),
      and no close authority (`close_authority_option == 0`). -/
  @[inline] def isValidTokenAccount
      (isTokenOwned : Bool) (dataLen : UInt64) (ownerMatches : Bool)
      (delegateTag : UInt32) (state : UInt8) (closeAuthTag : UInt32) : Bool :=
    isTokenOwned &&
    dataLen == Token.TokenAccount.LEN &&
    ownerMatches &&
    delegateTag == 0 &&
    state == Token.TokenAccount.STATE_INITIALIZED &&
    closeAuthTag == 0

  /-- Withdrawal timelock check: unlocked when `unlockSlot == 0` or `currentSlot >= unlockSlot`. -/
  @[inline] def isUnlocked (currentSlot unlockSlot : UInt64) : Bool :=
    unlockSlot == 0 || currentSlot >= unlockSlot

  /-- Pure withdrawal authorization, timelock, and balance guard. -/
  @[inline] def canWithdraw
      (isAuthoritySigner authorityMatches : Bool)
      (currentSlot unlockSlot balance amount : UInt64)
      (destDistinct : Bool) : Bool :=
    amount > 0 &&
    isAuthoritySigner &&
    authorityMatches &&
    isUnlocked currentSlot unlockSlot &&
    balance >= amount &&
    destDistinct

  /-! #### On-chain getters -/

  @[inline] def discriminator (acc : AccountView) : SolanaM UInt64 :=
    loadU64 (Account.data acc) OFF_DISC

  @[inline] def authorityPtr (acc : AccountView) : Ptr :=
    Account.data acc + OFF_AUTHORITY

  @[inline] def tokenAccountPtr (acc : AccountView) : Ptr :=
    Account.data acc + OFF_TOKEN_ACCOUNT

  @[inline] def unlockSlot (acc : AccountView) : SolanaM UInt64 :=
    loadU64 (Account.data acc) OFF_UNLOCK_SLOT

  @[inline] def bump (acc : AccountView) : SolanaM UInt8 :=
    loadU8 (Account.data acc) OFF_BUMP

  /-! #### On-chain writer & validator -/

  /-- Write all 81 bytes of `Vault` into `acc`. -/
  @[noinline] def write (acc : AccountView)
      (authorityKey tokenAccountKey : Ptr)
      (unlockSlotVal : UInt64) (bumpVal : UInt8) : SolanaM Unit := do
    let d := Account.data acc
    storeU64 d OFF_DISC VAULT_DISC
    pubkeyCopy (d + OFF_AUTHORITY) authorityKey
    pubkeyCopy (d + OFF_TOKEN_ACCOUNT) tokenAccountKey
    storeU64 d OFF_UNLOCK_SLOT unlockSlotVal
    storeU8  d OFF_BUMP bumpVal

  /-- Validate that `acc` is a valid `Vault` owned by `programId` (len == 81,
      discriminator == `RATUM002`), else throw `BadVault` (6003). -/
  @[noinline] def requireValid (acc : AccountView) (programId : Ptr) : SolanaM Unit := do
    let ownerOk ← pubkeyEq (Account.owner acc) programId
    let len ← Account.dataLen acc
    if !(ownerOk && len == SIZE) then
      VaultErr.throw VaultErr.badVault
    let disc ← discriminator acc
    VaultErr.require (isValidVaultHeader ownerOk len disc) VaultErr.badVault

end Vault

end Ratum

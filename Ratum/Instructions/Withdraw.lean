/-
  Ratum.Instructions.Withdraw — Withdraw SPL tokens from a Ratum vault (SPEC.md §3.2).
-/
import LeanSVM
import Ratum.Core
import Ratum.Layout

open LeanSVM
open Ratum.Core

namespace Ratum.Instructions

/-- `Withdraw` instruction handler (SPEC.md §3.2). -/
@[noinline] def handleWithdraw (ctx : Ctx) : SolanaM Unit := do
  -- 1. Check data len == 16, amount > 0, token_program == SPL_TOKEN
  Args.requireExactLen ctx Disc.WITHDRAW_DATA_LEN
  let amount ← Args.u64 ctx 0
  VaultErr.require (amount > 0) VaultErr.badData

  -- Accounts (5)
  let authority        ← Ctx.acc ctx 0
  let vaultPda         ← Ctx.acc ctx 1
  let tokenAccount     ← Ctx.acc ctx 2
  let destTokenAccount ← Ctx.acc ctx 3
  let tokenProgram     ← Ctx.acc ctx 4

  Account.requireTokenProgram tokenProgram

  -- 2. Validate vault_pda (owner == programId, len == 81, disc == RATUM002)
  let programId ← Ctx.programId ctx
  Vault.requireValid vaultPda programId

  -- 3. Require authority is signer AND authority.key == vault.authority
  Account.requireSigner authority
  let authOk ← pubkeyEq (Account.key authority) (Vault.authorityPtr vaultPda)
  VaultErr.require authOk VaultErr.unauthorized

  -- 4. If unlock_slot > 0, read Clock sysvar and require clock.slot >= unlock_slot
  let unlockSlot ← Vault.unlockSlot vaultPda
  if unlockSlot > 0 then
    let currentSlot ← Clock.slot
    VaultErr.require (Vault.isUnlocked currentSlot unlockSlot) VaultErr.locked

  -- 5. Validate token_account key, owner, len, balance >= amount, and dest != src
  let taKeyOk ← pubkeyEq (Account.key tokenAccount) (Vault.tokenAccountPtr vaultPda)
  let taOwned ← Account.isTokenOwned tokenAccount
  let taLen ← Account.dataLen tokenAccount
  if !(taKeyOk && taOwned && taLen == Token.TokenAccount.LEN) then
    VaultErr.throw VaultErr.badToken
  let bal ← Token.TokenAccount.amount tokenAccount
  VaultErr.require (bal >= amount) VaultErr.badToken
  let sameAcc ← Account.sameKey destTokenAccount tokenAccount
  VaultErr.require (!sameAcc) VaultErr.badToken

  -- 6. Verify vault_pda.key matches create_program_address(["vault", authority, token_account, bump])
  let seeds ← Seeds.newSigner
  let bump ← Vault.bump vaultPda
  VaultSeeds.fill seeds (Vault.authorityPtr vaultPda) (Vault.tokenAccountPtr vaultPda)
  Pda.check vaultPda seeds VaultSeeds.COUNT bump programId

  -- 7. CPI SPL Token Transfer (token_account -> dest_token_account) signed by vault_pda
  let signerPtr ← Seeds.signer seeds VaultSeeds.COUNT bump
  Token.transfer tokenProgram tokenAccount destTokenAccount vaultPda amount signerPtr 1

end Ratum.Instructions

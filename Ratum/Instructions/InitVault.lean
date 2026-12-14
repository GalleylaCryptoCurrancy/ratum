/-
  Ratum.Instructions.InitVault — Initialize an 81-byte `Vault` PDA (SPEC.md §3.1).
-/
import LeanSVM
import Ratum.Core
import Ratum.Layout

open LeanSVM
open Ratum.Core

namespace Ratum.Instructions

/-- Validate `token_account` for `Init`: owned by SPL Token, 165 bytes,
    `owner == vault_pda.key`, `delegate == None`, `state == Initialized`,
    and `close_authority == None`. -/
@[noinline] def requireValidTokenAccount
    (tokenAccount vaultPda : AccountView) : SolanaM Unit := do
  let owned ← Account.isTokenOwned tokenAccount
  let len ← Account.dataLen tokenAccount
  if !(owned && len == Token.TokenAccount.LEN) then
    VaultErr.throw VaultErr.badToken
  let ownerOk ← pubkeyEq (Token.TokenAccount.owner tokenAccount) (Account.key vaultPda)
  let delTag ← Token.TokenAccount.delegateTag tokenAccount
  let st ← Token.TokenAccount.state tokenAccount
  let closeTag ← Token.TokenAccount.closeAuthorityTag tokenAccount
  VaultErr.require
    (Vault.isValidTokenAccount owned len ownerOk delTag st closeTag)
    VaultErr.badToken

/-- `Init` instruction handler (SPEC.md §3.1). -/
@[noinline] def handleInit (ctx : Ctx) : SolanaM Unit := do
  -- 1. Check data len == 16
  Args.requireExactLen ctx Disc.INIT_DATA_LEN
  let unlockSlot ← Args.u64 ctx 0

  -- Accounts (5)
  let authority     ← Ctx.acc ctx 0
  let vaultPda      ← Ctx.acc ctx 1
  let tokenAccount  ← Ctx.acc ctx 2
  let tokenProgram  ← Ctx.acc ctx 3
  let systemProgram ← Ctx.acc ctx 4

  Account.requireSigner authority
  Account.requireTokenProgram tokenProgram
  Account.requireSystemProgram systemProgram

  -- 2. Derive canonical PDA ["vault", authority, token_account] and check vault_pda.key
  let programId ← Ctx.programId ctx
  let seeds ← Seeds.newSigner
  VaultSeeds.fill seeds (Account.key authority) (Account.key tokenAccount)
  let bump ← Pda.checkFind vaultPda seeds VaultSeeds.COUNT programId

  -- 3. Require vault_pda is uninitialized
  let pdaLen ← Account.dataLen vaultPda
  let pdaLamports ← Account.lamports vaultPda
  let pdaSysOwned ← Account.isSystemOwned vaultPda
  VaultErr.require
    (Vault.isUninitialized pdaLen pdaLamports pdaSysOwned)
    VaultErr.alreadyInit

  -- 4. Validate token_account
  requireValidTokenAccount tokenAccount vaultPda

  -- 5. Rent-exempt minimum for 81 bytes, SystemProgram::CreateAccount CPI, and write Vault
  let rentLamports ← Rent.minimumBalance Vault.SIZE
  let signerPtr ← Seeds.signer seeds VaultSeeds.COUNT bump
  System.createAccount
    systemProgram authority vaultPda rentLamports Vault.SIZE programId signerPtr 1

  Vault.write vaultPda (Account.key authority) (Account.key tokenAccount) unlockSlot bump

end Ratum.Instructions

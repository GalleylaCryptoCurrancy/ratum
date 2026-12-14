---
name: ratum
description: Create, verify, inspect, deposit into, and withdraw from formally verified Ratum SPL Token vaults on Solana (Lean 4 -> certified sBPF v3) using @ratum/cli.
---

# Ratum Agent Skill

> **Audits are opinions. Proofs are physics.**

Use this skill whenever an agent needs provably safe SPL Token custody, time-locked treasuries, or verifiable on-chain honeypots on Solana via **Ratum** (`9,880 B` certified Lean 4 -> sBPF v3 program, `7/7` irreducible proofs, `0 sorry`).

Compatible with **pay.sh**, **robotic.sh**, **Antigravity**, **Claude Code**, and **OpenClaw**.

## Defaults & Verification Anchor

- **CLI:** `npx @ratum/cli` (or local `node packages/cli/bin/ratum.mjs`)
- **Runtime dependency:** `@solana/web3.js` only (zero third-party CLI frameworks, no `solana` binary needed)
- **Default Mainnet Program ID (Immutable):** `raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe`
- **Devnet Program ID:** `A4Upp78sJ5fncc2iAst677aw1Ct7dvMxHq3hNTHczbGA`
- **Default RPC:** `https://api.mainnet-beta.solana.com` (override with `--rpc <URL>` or `RATUM_RPC_URL`)
- **Canonical sBPF v3 SHA-256 (`9,880 B`):** `52063ab9e9f1ffcdba172453d20193ca8aa9329f1ac941c3a1529a2f75f08b81`

## Safety Rules for Autonomous Agents

1. **Verify before depositing:** Always run `ratum verify --json` against the target `--rpc` and `--program` before moving funds. Require `"verified": true` and exact SHA-256 match. For production mainnet treasuries, also check `"immutable": true`.
2. **Respect timelocks & honeypots:**
   - `--unlock-slot 0` (default): Standard Vault — withdraw anytime.
   - `--unlock-slot <N>` (`N > 0`): Timed Vault — on-chain `Withdraw` rejects with `6005 (Locked)` until `clock.slot >= N`.
   - `--unlock-slot max` (`18446744073709551615`): **Permanent Honeypot** — mathematically proven unwithdrawable (`honeypot_unwithdrawable`). Never use `max` for recoverable treasury funds.
3. **Keypair hygiene:** Pass `--keypair <PATH>` (or `SOLANA_KEYPAIR`, default `~/.config/solana/id.json`). Never print or log private key bytes.
4. **Always use `--json`:** Every command emits deterministic JSON on stdout (and structured `{ "ok": false, "error": "..." }` on stderr with exit code `1` on failure).

## Commands

### 1. Ingest Full Protocol Spec & Proof Summary
```bash
npx @ratum/cli digest --json
```
Returns the complete protocol specification, binary SHA-256, 7 Lean 4 theorems, account layout, instruction discriminators, error codes `6000`–`6007`, and mainnet SOL costs in one call.

### 2. Verify Live On-Chain Bytecode (Pure RPC)
```bash
npx @ratum/cli verify --rpc https://api.mainnet-beta.solana.com --program raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe --json
```
Fetches the Upgradeable Loader Program + ProgramData accounts over RPC, slices `[45 .. 45 + 9880]`, computes SHA-256 locally with Node `crypto`, checks trailing padding bytes, and reports whether upgrade authority is burned (`immutable`). Exits `0` only if `verified: true`.

### 3. List Vaults & Live Balances
```bash
npx @ratum/cli list --authority <PUBKEY> --json
```
Queries `getProgramAccounts` (`dataSize: 81`, `RATUM002` discriminator, authority filter), batch-fetches live SPL Token balances and mints, and reports current `slot`, `mode` (`standard` | `timed` | `honeypot`), and `locked` status. If `--authority` is omitted, uses the public key from `--keypair`.

### 4. Create a Vault Atomically (1 Transaction)
```bash
npx @ratum/cli init --mint <MINT_PUBKEY> [--unlock-slot <U64|max>] --keypair <PATH> --json
```
Executes 3 atomic instructions in a single transaction (preventing init front-running):
1. `SystemProgram.createAccount` (`165 B`, SPL Token Program)
2. SPL Token `InitializeAccount3` (`owner = vaultPda`, zero delegate / close authority)
3. `Ratum::Init(unlockSlot)` (creates `81 B` `Vault` PDA)

### 5. Deposit SPL Tokens
```bash
npx @ratum/cli deposit --vault <VAULT_PDA> --amount <RAW_U64> [--from <SOURCE_ATA>] --keypair <PATH> --json
```
Sends a native SPL Token `Transfer` directly into `vault.token_account`. Automatically derives the signer's Associated Token Account (ATA) for the vault's mint if `--from` is omitted.

### 6. Withdraw SPL Tokens
```bash
npx @ratum/cli withdraw --vault <VAULT_PDA> --amount <RAW_U64> [--dest <DEST_ATA>] --keypair <PATH> --json
```
Executes authority-signed `Ratum::Withdraw`. If `--dest` is omitted, automatically derives the authority's ATA and prepends `CreateAssociatedTokenAccountIdempotent` in the same transaction.

## Error Codes (`6000`–`6007`)

| Code | Hex | Name | Meaning |
|---:|---|---|---|
| `6000` | `0x1770` | `BadData` | Wrong instruction length, unknown discriminator, or `amount == 0` |
| `6001` | `0x1771` | `BadPda` | PDA does not match canonical `["vault", authority, token_account]` |
| `6002` | `0x1772` | `AlreadyInit` | `vault_pda` is already initialized |
| `6003` | `0x1773` | `BadVault` | Wrong owner, length != 81, or bad `RATUM002` discriminator |
| `6004` | `0x1774` | `Unauthorized` | Missing signer or `authority != vault.authority` |
| `6005` | `0x1775` | `Locked` | `clock.slot < vault.unlock_slot` |
| `6006` | `0x1776` | `BadToken` | Token account mismatch, delegate/close_authority present, `dest == src`, or insufficient balance |
| `6007` | `0x1777` | `BadProgram` | Wrong SPL Token or System program ID |

## Programmatic TypeScript Usage (`@ratum/sdk`)

```ts
import { Connection, PublicKey } from "@solana/web3.js";
import { fetchVaultsByAuthority, buildCreateVaultInstructions } from "@ratum/sdk";

const connection = new Connection("https://api.mainnet-beta.solana.com", "confirmed");
const programId = new PublicKey("raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe");
const vaults = await fetchVaultsByAuthority(connection, authorityPubkey, programId);
```

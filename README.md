<p align="left">
  <img src="assets/ratum-logo.jpg" width="72" height="72" alt="Ratum" />
</p>

# Ratum (`ratum.xyz`)

**Audits are opinions. Proofs are physics.**

*Ratum* (Latin: ratified, proven, fixed) — a Percolator-minimal, formally verified SPL Token vault written in **Lean 4** and compiled directly to certified **Solana sBPF v3** (`9,880 B`) via `lean-svm`, paired with an overlapping Obsidian Dark Platinum Mac desktop UI and a dual canary-honeypot / proof-bounty verification architecture.

## Thesis

Every major on-chain exploit starts the same way: a bloated contract, a trusted human audit, and an edge case nobody read.

**The next era of on-chain storage will not be audited — it will be proven.** When custody is reduced to its irreducible core (two instructions, one 81-byte account, zero heap, zero writable globals) and written in Lean 4, security stops being a social consensus and becomes a mathematical invariant. Compiled directly to an immutable `9,880 B` Solana sBPF v3 binary via `lean-svm`, Ratum's safety does not depend on who reviewed it, who holds an upgrade key, or which signature scheme signs tomorrow — whether human, multisig, autonomous AI agent, or post-quantum key.

**Audits are opinions. Proofs are physics.**

## Protocol Architecture (v0.2)

- **2 instructions:** `Init`, `Withdraw` (deposits use native SPL Token `Transfer` — zero redundant program surface).
- **1 account (`Vault`, 81 bytes):** `disc (8) | authority (32) | token_account (32) | unlock_slot (8) | bump (1)`.
  - `unlock_slot = 0`: Standard Vault (withdraw anytime)
  - `unlock_slot > 0`: Timed Vault / Honeypot (unlocks on-chain at `clock.slot >= unlock_slot`)
  - `unlock_slot = u64::MAX`: Permanent Honeypot (unwithdrawable)
- **8 error codes:** `6000`–`6007`.
- **Signature-scheme agnostic (Agent-ready & Quantum-ready):** Zero hardcoded Ed25519 cryptography — delegates purely to Solana's native signer check (`Account.isSigner = true`). Works today with Ledger & Squads v4 multisigs, and automatically inherits post-quantum security when Solana adopts native PQ signers.
- **Live Mainnet Program ID (Immutable):** `raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe`
- **Live Devnet Program ID:** `A4Upp78sJ5fncc2iAst677aw1Ct7dvMxHq3hNTHczbGA`

---

## Verification & Reproducibility Scorecard

Every claim below is independently reproducible from this repository:

| Check | Result | Artifact / Command |
|---|---|---|
| **Certified sBPF v3 Build** | **3/3 `CERTIFIED`** (`9,880 B`, `1,143` insns, `0` heap alloc, `0` unverified peephole rewrites) | `./scripts/build.sh` |
| **Canonical Binary SHA-256** | `52063ab9e9f1ffcdba172453d20193ca8aa9329f1ac941c3a1529a2f75f08b81` | `shasum -a 256 build/ratum.so` |
| **Clean-Room Reproducible Build** | **Exact bit-for-bit SHA-256 match** (zero `.lake`/`build` cache, rebuilt from scratch) | [`Dockerfile.repro`](Dockerfile.repro) · [`.github/workflows/verify.yml`](.github/workflows/verify.yml) |
| **Lean 4 Formal Proofs** | **7/7 irreducible public theorems** (`0 sorry`, `0 admit`, `0 unsafe/partial/extern/axiom`) | [`Ratum/Proofs.lean`](Ratum/Proofs.lean) · `./scripts/check-proofs.sh` |
| **Hygiene & Axiom Audit** | **`LeanSVM.Verify.Hygiene` PASSED** (`0` unconstrained existentials, strictly `[propext, Classical.choice, Quot.sound]`) | `./scripts/check-proofs.sh` |
| **Proofslop Forensics Audit** | **PASSED** (`for-all-dev/forensics`: `147` decls, `0` statement smells, `0` undischarged premises / axioms in disguise, `0` escape hatches, `0` suppressions) | [`docs/FORENSICS_AUDIT.md`](docs/FORENSICS_AUDIT.md) |
| **Fresh Kernel Replay** | **PASSED** (`leanchecker --fresh Ratum.Proofs`: full `255`-module transitive replay from scratch, exit `0`) | [`docs/INDEPENDENT_VERIFIERS.md`](docs/INDEPENDENT_VERIFIERS.md) |
| **Independent Rust Kernel** | **PASSED** (`lean4export` + `ammkrn/nanoda_lib`: all `7/7` public theorems re-checked in clean-room Rust kernel, `1.29s`, strictly standard axioms) | [`docs/INDEPENDENT_VERIFIERS.md`](docs/INDEPENDENT_VERIFIERS.md) |
| **Independent Lean-in-Lean Kernel** | **PASSED** (`digama0/lean4lean`: all `107` declarations of `Ratum.Proofs` re-checked in Mario Carneiro's self-hosted kernel, `1.66s`) | [`docs/INDEPENDENT_VERIFIERS.md`](docs/INDEPENDENT_VERIFIERS.md) |
| **sBPF v3 ELF & Syscall Audit** | **PASSED** — `0` writable `.data`/`.bss` segments (stateless), strictly **6 allowed syscalls** (`15` call sites) | `python3 scripts/audit-binary.py` · [`docs/BINARY_AUDIT.md`](docs/BINARY_AUDIT.md) |
| **Stateful & Adversarial Fuzzing** | **10,000 / 10,000 PASSED** (`3,000` malformed payloads, `5,000` multi-vault steps w/ `1,826` attacks blocked & `0` stolen, `2,000` `Init` permutations) | `cargo test --release --test fuzz_ratum` |
| **Red-Team Penetration Suite** | **7 / 7 PASSED** (`2^63`/`u64::MAX` unsigned branches, published `authority` key honeypot, fake Clock sysvar, non-canonical PDA, >128 accounts, freeze/thaw recovery, CPI escalation) | `cargo test --release --test redteam_penetration` |
| **Supply-Chain & CSP Audit** | **PASSED** (strict minimal deps: `@ratum/sdk` = `@solana/web3.js` only; CSP meta policy; program keypairs gitignored) | `./scripts/audit-supply-chain.sh` |
| **LiteSVM Security & Edge-Case Suite** | **26 / 26 PASSED** (functional, adversarial, aliasing, dust-before-init, frozen/uninit accounts, honeypot sandbox) | `./scripts/test.sh` |
| **Live Solana Devnet E2E** | **12 / 12 PASSED** (`solana program dump` SHA-256 parity, 1-tx atomic create, auto-discovery, deposit, partial/full withdraw, timed lock `6005` → unlock, wrong signer `6004`) | `node scripts/e2e-devnet.mjs` |
| **TypeScript SDK (`@ratum/sdk`)** | **18 / 18 PASSED** (zero extra runtime deps beyond `@solana/web3.js`) | `pnpm --filter @ratum/sdk test` |

### The 7 Irreducible Public Theorems ([`Ratum/Proofs.lean`](Ratum/Proofs.lean))

1. `entrypoint_only_init_or_withdraw` — Entrypoint *only* reaches `handleInit` or `handleWithdraw`; all other discriminators fail.
2. `withdraw_end_to_end` — Memory continuity across validation checks, authority signer & pubkey match, timelock satisfied, `0 < amount ≤ bal` + exact conservation, `dest ≠ src`, `SPL_TOKEN_PROGRAM_ID` pinned, canonical `Pda.check`, and final `Token.transfer` CPI.
3. `honeypot_unwithdrawable` — `unlock_slot = u64::MAX` rejects for every `currentSlot < u64::MAX`.
4. `init_end_to_end` — Authority signed, SPL Token & System program IDs pinned, `vaultPda` strictly uninitialized (no re-init), zero delegate & zero close-authority backdoors, canonical `Pda.checkFind`, 81 B `System.createAccount`, and final `Vault.write`.
5. `vault_write_exact_readback` — Byte-exact readback of all 5 fields at offsets `0, 8, 40, 72, 80` + exact memory frame isolation outside `[d, d + 81)`.
6. `token_transfer_wire_exact` — Exact 9-byte SPL Token `Transfer` CPI wire payload (`tag = 3` at `+0`, LE `amount` at `+1`).
7. `pda_seeds_injective` — `["vault", authority (32B), token_account (32B)]` cannot collide across distinct vaults.

### Audited Syscall Allowlist (`build/ratum.so`)

Strictly **6 Solana syscalls** across the entire 9,880-byte binary (`0` writable globals, `0` heap allocations):
- `sol_create_program_address` (`1` call site)
- `sol_try_find_program_address` (`1` call site)
- `sol_get_clock_sysvar` (`1` call site)
- `sol_get_rent_sysvar` (`1` call site)
- `sol_invoke_signed_c` (`1` call site)
- `sol_log_` (`10` call sites)

---

## Developer & Agent Quickstart

Ratum is permissionless and immutable on Solana Mainnet-Beta (`raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe`). Anyone — humans, protocols, or autonomous AI agents — can integrate directly via the CLI, TypeScript SDK, or canonical on-chain IDL.

### 1. One-Line CLI Install (`ratum`)

Install the CLI in one command (Node.js ≥ 18, single runtime dependency `@solana/web3.js`, pure-RPC verification, deterministic `--json` output on every command):

```bash
curl -fsSL https://ratum.xyz/install.sh | sh
# or directly from GitHub:
curl -fsSL https://raw.githubusercontent.com/JoeStrangeQ/ratum/main/scripts/install.sh | sh
```

Then run directly:

```bash
# 1. Cryptographically verify live on-chain bytecode SHA-256 & immutability
ratum verify --json

# 2. Ingest full protocol spec, discriminators, errors, and proofs
ratum digest --json

# 3. Discover all vaults owned by an authority with live SPL balances
ratum list --authority <PUBKEY> --json

# 4. Atomically create a vault in 1 tx (0 = standard, >0 = timed, max = permanent honeypot)
ratum init --mint <MINT> [--unlock-slot <U64>] --json

# 5. Deposit SPL tokens (native SPL Token Transfer, auto-derives sender ATA)
ratum deposit --vault <PDA> --amount <RAW_U64> --json

# 6. Withdraw SPL tokens (authority-signed, idempotently creates dest ATA if omitted)
ratum withdraw --vault <PDA> --amount <RAW_U64> --json
```

Override network or program with `--rpc <URL>` / `--program <ID>` (or `RATUM_RPC_URL` / `RATUM_PROGRAM_ID`).

### 2. TypeScript SDK (`@ratum/sdk`)

Zero runtime dependencies beyond `@solana/web3.js` ([`packages/sdk/`](packages/sdk/)):

```ts
import { Connection, Keypair, PublicKey } from "@solana/web3.js";
import {
  RATUM_PROGRAM_ID,
  deriveVaultPda,
  createInitInstruction,
  createWithdrawInstruction,
  fetchVault,
} from "@ratum/sdk";

const connection = new Connection("https://api.mainnet-beta.solana.com");
const authority = new PublicKey("<YOUR_AUTHORITY_PUBKEY>");
const tokenAccount = Keypair.generate().publicKey;

// 1. Derive canonical Vault PDA: ["vault", authority, token_account]
const [vaultPda] = deriveVaultPda(authority, tokenAccount, RATUM_PROGRAM_ID);

// 2. Build Init instruction (unlockSlot = 0n for standard, >0n for timed, U64_MAX for honeypot)
const initIx = createInitInstruction({
  authority,
  tokenAccount,
  unlockSlot: 0n,
});

// 3. Read live vault state & SPL balance
const vault = await fetchVault(connection, vaultPda);

// 4. Build Withdraw instruction
const withdrawIx = createWithdrawInstruction({
  authority,
  vaultPda,
  tokenAccount,
  destTokenAccount: new PublicKey("<DEST_SPL_TOKEN_ACCOUNT>"),
  amount: 1_000_000n,
});
```

### 3. AI Agent Discovery, x402 API & On-Chain Metadata

- **Stateless x402 API (`pay.sh`):** [`https://api.ratum.xyz`](https://api.ratum.xyz) ([`openapi.json`](https://api.ratum.xyz/openapi.json) · free `GET /v1/verify`, x402 Solana Mainnet USDC `$0.01`/call for `GET /v1/vaults/{authority}`, `POST /v1/tx/init`, `POST /v1/tx/withdraw` — zero custody, unsigned base64 txs; submitted to [`solana-foundation/pay-skills#402`](https://github.com/solana-foundation/pay-skills/pull/402))
- **LLM / Agent Index:** [`llms.txt`](llms.txt) · [`https://ratum.xyz/llms.txt`](https://ratum.xyz/llms.txt)
- **Drop-in Agent Skill:** [`SKILL.md`](SKILL.md) · [`https://ratum.xyz/SKILL.md`](https://ratum.xyz/SKILL.md) (compatible with Antigravity, Claude Code, OpenClaw, `pay.sh`, `robotic.sh`)
- **Wire Spec & IDL:** [`SPEC.md`](SPEC.md) · [`idl/ratum.json`](idl/ratum.json)
- **On-Chain Program Metadata Program (Canonical & Immutable):**
  - **IDL PDA:** `HzzmXjnN2xU3DdYqt2u8W4aw4i7VTKJ1LxxBMSbbn3QB` (`npx @solana-program/program-metadata fetch idl raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe`)
  - **`security.txt` PDA:** `DR4eJWimENXDsP7Z9vnY2Xy9FP2u92xzp9Jo27NTsG2s` (`npx @solana-program/program-metadata fetch security raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe`)

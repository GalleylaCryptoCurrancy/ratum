# Ratum Agent Distribution & Registry Guide

This document describes how to publish, list, and integrate **Ratum** (`@ratum/cli`, `SKILL.md`, `llms.txt`, and `Ratum/Proofs.lean`) across npm and AI-agent / formal-verification ecosystems: **`npx @ratum/cli`**, **`pay.sh`**, **`robotic.sh`**, and **`lean.directory`**.

---

## 1. Publishing `@ratum/cli` to npm (`npx @ratum/cli`)

`packages/cli` is designed for zero-friction agent execution with a single runtime dependency (`@solana/web3.js`) and no build step required.

### Pre-Publish Verification
```bash
# 1. Link workspace dependencies
pnpm install

# 2. Verify live Mainnet bytecode parity & CLI commands
node packages/cli/bin/ratum.mjs digest --json
node packages/cli/bin/ratum.mjs verify --json
node packages/cli/bin/ratum.mjs list --authority 9C2yPNeUYNnKGCgPboChtkwxMKPo3RPhyrP64oFxDtc7 --json

# 3. Inspect tarball contents (should only include bin/ratum.mjs + package.json)
npm pack --dry-run --workspace packages/cli
```

### Publish Command
```bash
cd packages/cli
npm publish --access public
```

Once published, any agent or user can run without cloning the repo:
```bash
npx @ratum/cli digest --json
npx @ratum/cli verify --json
```

---

## 2. Listing & Integrating on `pay.sh`

`pay.sh` enables AI agents to hold, pay, and escrow funds programmatically. Ratum serves as a **formally verified SPL Token treasury / timelock custody rail** for Solana agents on `pay.sh`.

### Agent Integration Pattern
1. **Skill Discovery:** Point `pay.sh` agent workspaces to the canonical `SKILL.md` URL:
   ```text
   https://raw.githubusercontent.com/JoeStrangeQ/ratum/main/SKILL.md
   ```
2. **Pre-Flight Trust Check (Mandatory):** Before routing agent revenue or escrow funds into a Ratum vault, the agent executes:
   ```bash
   npx @ratum/cli verify --rpc "$SOLANA_RPC_URL" --program "$RATUM_PROGRAM_ID" --json
   ```
   and asserts `verified === true` and `sha256 === "52063ab9e9f1ffcdba172453d20193ca8aa9329f1ac941c3a1529a2f75f08b81"`.
3. **Treasury Sweep & Timelock Escrow:**
   - **Operating Vault (`--unlock-slot 0`):** Agent parks idle USDC/SPL balances in a Ratum PDA with zero delegate/close-authority attack surface.
   - **Time-Locked Payout / Escrow (`--unlock-slot <TARGET_SLOT>`):** Agent locks funds until a deterministic Solana slot; on-chain `Withdraw` enforces `clock.slot >= unlock_slot` (error `6005` otherwise).
   - **Deposit Hook:** Any `pay.sh` payer can deposit directly via standard SPL Token `Transfer` (no Ratum CPI required), or via `npx @ratum/cli deposit --vault <PDA> --amount <RAW_U64> --json`.

### Listing Metadata for `pay.sh`
- **Name:** Ratum
- **Category:** Custody / Escrow / Formally Verified Vaults (Solana SPL)
- **Pitch:** *"Audits are opinions. Proofs are physics. 9,880 B Lean 4 -> sBPF v3 SPL Token vault with 7/7 irreducible proofs, 0 sorry, and pure-RPC SHA-256 verification."*
- **CLI Entrypoint:** `npx @ratum/cli`
- **Skill Manifest:** `https://raw.githubusercontent.com/JoeStrangeQ/ratum/main/SKILL.md`
- **LLM Manifest:** `https://raw.githubusercontent.com/JoeStrangeQ/ratum/main/llms.txt`

---

## 3. Listing & Integrating on `robotic.sh`

`robotic.sh` catalogs autonomous agent tools, CLIs, and drop-in skills with deterministic JSON I/O.

### Why Ratum Fits `robotic.sh`
- **100% `--json` Native:** Every subcommand (`digest`, `verify`, `list`, `init`, `deposit`, `withdraw`) emits stable JSON on stdout and structured `{ "ok": false, "error": "..." }` on stderr with non-zero exit codes.
- **Zero External Binaries:** `ratum verify` checks live on-chain sBPF bytecode via pure RPC + Node `crypto` — works inside minimal container sandboxes without installing the Solana CLI.
- **Single-Call Context Ingestion:** `npx @ratum/cli digest --json` gives an agent the entire protocol spec, discriminators, PDA seeds, error codes `6000`–`6007`, and proof hashes in one tool call.

### Submission / Manifest Fields for `robotic.sh`
```json
{
  "name": "ratum",
  "title": "Ratum — Formally Verified Solana SPL Token Vault",
  "tagline": "Audits are opinions. Proofs are physics.",
  "install": "npx @ratum/cli",
  "skillUrl": "https://raw.githubusercontent.com/JoeStrangeQ/ratum/main/SKILL.md",
  "llmsTxtUrl": "https://raw.githubusercontent.com/JoeStrangeQ/ratum/main/llms.txt",
  "repository": "https://github.com/JoeStrangeQ/ratum",
  "runtimeDependencies": ["@solana/web3.js"],
  "commands": ["digest", "verify", "list", "init", "deposit", "withdraw"],
  "jsonFlag": "--json"
}
```

### Installing `SKILL.md` in Local Agent Harnesses
- **Antigravity / Claude Code / OpenClaw:** Copy `SKILL.md` into your skills directory (e.g. `.agents/skills/ratum/SKILL.md` or `~/.claude/skills/ratum/SKILL.md`):
  ```bash
  mkdir -p ~/.agents/skills/ratum
  curl -fsSL https://raw.githubusercontent.com/JoeStrangeQ/ratum/main/SKILL.md \
    -o ~/.agents/skills/ratum/SKILL.md
  ```

---

## 4. Listing on `lean.directory`

`lean.directory` indexes formally verified Lean 4 projects, proof artifacts, and verifiable security bounties.

### Verification Artifacts to Submit
Every claim in Ratum's `lean.directory` entry is reproducible from scratch in CI and Docker:

| Field | Value |
|---|---|
| **Project Name** | Ratum |
| **Repository** | `https://github.com/JoeStrangeQ/ratum` |
| **Language / Compiler** | Lean 4 -> Solana sBPF v3 via `lean-svm` |
| **Proof Entrypoint** | `Ratum/Proofs.lean` (`7/7` irreducible public theorems, `0 sorry`, `0 admit`, `0 unsafe/partial/extern/axiom`) |
| **Hygiene Gate** | `LeanSVM.Verify.Hygiene` PASSED (strictly `[propext, Classical.choice, Quot.sound]`) |
| **Reproducible Build** | `Dockerfile.repro` + `.github/workflows/verify.yml` |
| **Certified Artifact** | `build/ratum.so` (`9,880 B`, `3/3 CERTIFIED`, `1,143` insns, `0` heap, `6` syscalls) |
| **Canonical SHA-256** | `52063ab9e9f1ffcdba172453d20193ca8aa9329f1ac941c3a1529a2f75f08b81` |
| **Live Mainnet Program (Immutable)** | `raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe` (independently verifiable via `npx @ratum/cli verify --json`) |
| **Bounty Verification** | `bash scripts/verify-bounty.sh --all` (`bounties/`) |

### One-Command Reproducibility Check for Reviewers
```bash
git clone https://github.com/JoeStrangeQ/ratum.git
cd ratum
docker build -f Dockerfile.repro -t ratum-repro .
./scripts/check-proofs.sh
python3 scripts/audit-binary.py
npx @ratum/cli verify --json
```

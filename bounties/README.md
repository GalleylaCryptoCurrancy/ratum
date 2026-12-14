# Ratum Bounty Program

Ratum combines two complementary security mechanisms:

1. **On-Chain Honeypot Bounties (`BountyHoneypot` vaults)** — Live SPL Token vaults deployed on Solana with `mode = 1` (`BountyHoneypot`) and a future or permanent (`unlock_slot = u64::MAX`) timelock. Anyone who can break the vault's invariants and drain the funds keeps them immediately, no permission or disclosure process required.
2. **Lean 4 Formal Proof & Refutation Bounties** — Lean Directory-style theorem challenges in this directory. Researchers can claim rewards either by:
   - **Proving** the target security theorem with `0 sorry`, `0 admit`, and only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), OR
   - **Refuting** it by exhibiting a machine-checked counterexample (proving the negation of the claimed invariant).

---

## Directory Layout

```text
bounties/
├── README.md                              # This guide
├── schema.json                            # JSON Schema for bounty.json
├── registry.json                          # Live honeypot vaults + proof bounties
├── 001-withdraw-auth-soundness/
│   ├── bounty.json                        # Metadata, reward, status, target theorem
│   ├── Challenge.lean                     # Formal Lean 4 theorem statement
│   └── PAYOUT.txt.example                 # Payout address template for claimants
└── 002-honeypot-timelock-invariant/
    ├── bounty.json
    ├── Challenge.lean
    └── PAYOUT.txt.example
```

---

## How to Claim a Lean 4 Proof / Refutation Bounty

1. **Pick an `open` bounty** from `registry.json` or `bounties/<id>/bounty.json`.
2. **Write your proof or refutation** in `bounties/<id>/Solution.lean` (importing `Challenge.lean` and proving the exact statement without modifying `Challenge.lean`!).
3. **Add `bounties/<id>/PAYOUT.txt`** (copied from `PAYOUT.txt.example`) containing your Solana base58 wallet address and optional contact handle.
4. **Verify locally** with:
   ```bash
   bash scripts/verify-bounty.sh bounties/<id>
   ```
   A valid submission MUST satisfy:
   - `bounty.json` conforms to `bounties/schema.json`
   - `0 sorry` and `0 admit` in `Solution.lean`
   - Zero custom `axiom` declarations, no `unsafe`, no `@[implemented_by]` or `@[extern]` cheats
   - Clean `lake build` with only standard Lean axioms
5. **Open a Pull Request** against this repository. First valid PR merged claims the payout.

---

## How On-Chain Honeypot Bounties Work

A honeypot sponsor creates a Ratum vault via `InitVault` with:
- `mode = 1` (`VaultMode.BountyHoneypot`)
- `unlock_slot = 18446744073709551615` (`u64::MAX`, permanent honeypot) or a distant future Solana slot.

Because the program enforces `clock.slot >= vault.unlock_slot` AND `authority.is_signer && authority.key == vault.authority` on every `Withdraw` instruction (and verifies the vault token account has no delegate or close authority at `InitVault`), any successful unauthorized or premature drain directly proves an exploit in either the Lean specification, the `lean-svm` sBPF compiler, or the Solana runtime integration.

Live honeypot addresses are indexed in [`registry.json`](./registry.json).

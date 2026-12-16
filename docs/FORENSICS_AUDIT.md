# Proofslop Forensics Audit (`for-all-dev/forensics`)

Independent static analysis of the entire `Ratum` Lean 4 codebase (`--roots Ratum`, `leanprover/lean4:v4.36.0`) using [`for-all-dev/forensics`](https://github.com/for-all-dev/forensics) — an external proof-auditing tool built to detect vacuous statements, hidden axioms, `native_decide` escapes, and AI-generated "proof slop."

## Summary (`147` Declarations Across `18` Files)

| Forensics Check | Result |
|---|---|
| **Total Declarations Analyzed** | `147` (`7` public headline theorems in `Ratum.Proofs`) |
| **Statement Smells** (`trivialConclusion`, `conclusionUnfoldsToTrue`, `falseHypothesis`, `contradictoryHypotheses`, `reflexiveConclusion`, `unusedHypothesis`, `unusedVariable`, `trivialPredicate`, `emptyPredicate`) | **`0`** |
| **Undischarged Premises ("Axioms in Disguise")** | **`0`** |
| **Escape-Hatch Flags** (`partial`, `unsafe`, `opaque`, `implementedBy`, `extern`) | **`0`** (`2` standard Lean compiler `generated` decls; `0` on all 7 public theorems) |
| **Linter Suppressions** | **`0`** |
| **Transitive Axioms** | Strictly **`[propext, Classical.choice, Quot.sound]`** (`0` `sorryAx`, `0` `native_decide`/`bv_decide`, `0` non-standard axioms) |

## Per-Theorem Verification (`Ratum/Proofs.lean`)

| Public Theorem | Axioms | Flags | Smells | Undischarged Premises |
|---|---|---|---|---|
| `Ratum.Proofs.entrypoint_only_init_or_withdraw` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `[]` |
| `Ratum.Proofs.withdraw_end_to_end` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `[]` |
| `Ratum.Proofs.honeypot_unwithdrawable` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `[]` |
| `Ratum.Proofs.init_end_to_end` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `[]` |
| `Ratum.Proofs.vault_write_exact_readback` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `[]` |
| `Ratum.Proofs.token_transfer_wire_exact` | `propext, Classical.choice, Quot.sound` | `[]` | `[]` | `[]` |
| `Ratum.Proofs.pda_seeds_injective` | `propext, Quot.sound` | `[]` | `[]` | `[]` |

## Reproduce Locally

```bash
git clone https://github.com/for-all-dev/forensics.git /tmp/forensics
cd /tmp/forensics/app && bun install
bun server.ts /path/to/ratum --roots Ratum --dump ratum-forensics.json
```

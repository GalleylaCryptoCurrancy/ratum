# Independent Multi-Kernel Verification (`Ratum.Proofs`)

To eliminate single-kernel trust assumptions (C++ compiler/kernel bugs, `.olean` tampering, or metaprogramming exploits), Ratum's 7 public theorems in [`Ratum/Proofs.lean`](../Ratum/Proofs.lean) were independently verified across **three separate kernel implementations** plus full fresh environment replay (`leanprover/lean4:v4.36.0`).

> For static proof-slop / vacuity analysis (`for-all-dev/forensics`), see [`docs/FORENSICS_AUDIT.md`](FORENSICS_AUDIT.md).

## Verification Matrix (Zero Duplicate Checks)

| Independent Verifier | What It Proves | Scope & Timing | Result |
|---|---|---|---|
| **[`leanchecker --fresh`](https://github.com/leanprover/lean4)** (Lean Core Replay Kernel) | Replays every compiled `.olean` from scratch through a fresh kernel instance; rules out `.olean` / metaprogramming tampering | Full `255`-module transitive closure of `Ratum.Proofs` (`3m03s`) | **PASSED (exit `0`)** |
| **[`nanoda`](https://github.com/ammkrn/nanoda_lib)** + [`lean4export`](https://github.com/leanprover/lean4export) (Clean-Room **Rust** Kernel) | Exports all 7 public theorems (`17 MB` wire export) and re-type-checks every proof in an independent kernel written from scratch in **Rust** (`unpermitted_axiom_hard_error: true`, strictly `[propext, Classical.choice, Quot.sound]`) | All `7/7` public theorems in `Ratum.Proofs` (`2.30s` export + `1.29s` Rust check) | **PASSED (exit `0`)** |
| **[`lean4lean`](https://github.com/digama0/lean4lean)** (Self-Hosted **Lean-in-Lean** Kernel by Mario Carneiro) | Independently type-checks every declaration in a third kernel written entirely in Lean 4 | All `107` declarations in `Ratum.Proofs` (`1.66s`) | **PASSED (exit `0`)** |

## Reproduce Locally

```bash
# 1. Fresh full-environment kernel replay (Lean core)
lake env leanchecker --fresh Ratum.Proofs

# 2. Clean-room Rust kernel (lean4export + ammkrn/nanoda_lib)
lake env lean4export Ratum.Proofs -- \
  Ratum.Proofs.entrypoint_only_init_or_withdraw \
  Ratum.Proofs.withdraw_end_to_end \
  Ratum.Proofs.honeypot_unwithdrawable \
  Ratum.Proofs.init_end_to_end \
  Ratum.Proofs.vault_write_exact_readback \
  Ratum.Proofs.token_transfer_wire_exact \
  Ratum.Proofs.pda_seeds_injective > ratum-proofs.export
nanoda_bin nanoda-config.json

# 3. Independent Lean-in-Lean kernel (digama0/lean4lean)
lake env lean4lean Ratum.Proofs
```

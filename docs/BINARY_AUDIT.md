# Ratum sBPF v3 Binary, Disassembly & Fuzz Audit

Independent binary-level verification and adversarial LiteSVM fuzzing of the shipped Ratum program artifact (`build/ratum.so`).

---

## 1. Binary Identity & ELF64 Header

Verified by [`scripts/audit-binary.py`](../scripts/audit-binary.py) (zero external dependencies, direct ELF64 + sBPF v3 `.text` decoder):

| Property | Value |
|---|---|
| Artifact | `build/ratum.so` |
| File Size | **9,880 bytes** |
| SHA-256 | `52063ab9e9f1ffcdba172453d20193ca8aa9329f1ac941c3a1529a2f75f08b81` |
| ELF Format | ELF64, Little-Endian, `ET_DYN` (`e_type = 3`) |
| Architecture | `EM_BPF` (`e_machine = 247`), `e_flags = 0x3` (**sBPF v3**) |
| Entrypoint | `0x100000000` (`Ratum.entrypoint`) |
| Instruction Count | **1,143** sBPF v3 instruction slots (`9,144` bytes `.text`, 22 helpers, 64 internal calls, 55 `LDDW`) |
| Heap Allocation | **0 bytes** (zero-allocation; no `sol_alloc_free_` syscall) |
| Stack Frame | **656 bytes** (`32` spills) |

---

## 2. ELF Program Headers & Sections (Stateless Verification)

### Program Headers (`PT_LOAD`)

| Index | Type | Flags | Offset | VirtAddr | FileSz | MemSz |
|---:|---|---|---|---|---:|---:|
| 0 | `LOAD` | `R--` | `0x00b0` | `0x000000000` | 280 | 280 |
| 1 | `LOAD` | `--X` | `0x01c8` | `0x100000000` | 9,144 | 9,144 |

### Section Headers

| Index | Name | Type | Flags | Addr | Offset | Size (B) |
|---:|---|---|---|---|---|---:|
| 0 | *(null)* | `NULL` | `-` | `0x000000000` | `0x0000` | 0 |
| 1 | `.rodata` | `PROGBITS` | `A` | `0x000000000` | `0x00b0` | 280 |
| 2 | `.text` | `PROGBITS` | `AX` | `0x100000000` | `0x01c8` | 9,144 |
| 3 | `.shstrtab` | `STRTAB` | `-` | `0x000000000` | `0x2580` | 25 |

**Stateless Assertion:** **PASSED** — `0` writable `PT_LOAD` segments (`PF_W`) and `0` writable ELF sections (`SHF_WRITE`, `.data`, `.bss`, `.data.rel.ro`). The binary carries no mutable global state.

---

## 3. Solana Syscall Allowlist Audit

Under sBPF v3 (`e_flags = 0x3`), Solana syscalls are encoded statically inside `.text` as `CALL` instructions (`opcode = 0x85`, `src = 0`) whose 32-bit immediate is the `Murmur3_32(name, seed=0)` hash of the syscall symbol (no `.dynsym`/`.dynstr` relocation table is emitted).

`scripts/audit-binary.py` decodes all 1,143 instruction slots in `.text`, resolves every static syscall hash, and enforces a strict allowlist. Cross-checked bit-for-bit against `lake exe lean-svm build ... --dump-asm`:

| Syscall | Murmur3_32 Hash | Call Sites | Purpose | Status |
|---|---|---:|---|---|
| `sol_create_program_address` | `0x9377323c` | 1 | Canonical PDA verification in `Withdraw` | ALLOWED |
| `sol_get_clock_sysvar` | `0xd56b5fe9` | 1 | Slot timelock check (`clock.slot >= unlock_slot`) | ALLOWED |
| `sol_get_rent_sysvar` | `0xbf7188f6` | 1 | Rent-exempt lamport calculation in `Init` | ALLOWED |
| `sol_invoke_signed_c` | `0xa22b9c85` | 1 | Signed CPI (`System::CreateAccount` / `SPL::Transfer`) | ALLOWED |
| `sol_log_` | `0x207559bd` | 10 | Diagnostic instruction & error logging | ALLOWED |
| `sol_try_find_program_address` | `0x48504a38` | 1 | Canonical PDA derivation in `Init` | ALLOWED |

**Totals:** **6 distinct syscalls** across **15 call sites**. Zero unrecognized hashes, zero disallowed syscalls, and zero memory-allocator (`sol_alloc_free_`) or panic/abort syscalls.

Reproduce:
```bash
python3 scripts/audit-binary.py
```

---

## 4. Certified Compiler Report (`lean-svm --certify`)

Running:
```bash
lake exe lean-svm build Ratum.Entry Ratum.entrypoint -o /tmp/ratum_asm_check.so --certify --dump-asm
```

Yields **3/3 CERTIFIED**:

- **ELF Verify:** `PASSED` (sBPF v3 headers, load segments, and `.text` roundtrip)
- **Lower Cert:** `CERTIFIED` (`certifyLoweredProg = true`)
- **Opt Cert:** `CERTIFIED` (`validateOptProgram = true`, 127 verified pass steps)
- **Refinement:** `CERTIFIED` (`validateProgramRefinement = true`, shipped ELF = certified pre-peephole ELF = `9,880 B`, `0` unverified peephole rewrites)

---

## 5. 10,000-Case Stateful & Adversarial LiteSVM Fuzz Suite

Implemented in [`tests/svm/tests/fuzz_ratum.rs`](../tests/svm/tests/fuzz_ratum.rs) using a deterministic SplitMix64 PRNG (zero extra Cargo dependencies, 100% reproducible) executing directly against the shipped `build/ratum.so` sBPF v3 binary in LiteSVM (`mainnet_feature_set` + SIMD-0449):

| Suite | Cases / Steps | Result | Wall Time | Breakdown |
|---|---:|---|---:|---|
| `fuzz_malformed_instruction_bytes` | **3,000** | **PASS** | 143.56 ms | 3,000 cleanly rejected, 0 crashes/panics, 0 balance mutations, 0 Vault byte mutations |
| `fuzz_stateful_multi_vault_invariants` | **5,000** | **PASS** | 211.61 ms | 4 vaults (Standard `0`, Timed `500`, Timed `5000`, Permanent `u64::MAX`), 2 authorities, 2 attackers: 1,248 deposits, 304 authorized withdraws, 906 rejected withdraws, 1,826 attacks blocked, 716 slot warps, **0 tokens stolen** |
| `fuzz_adversarial_init_permutations` | **2,000** | **PASS** | 118.26 ms | 302 valid inits, 1,698 rejected (incl. 312 re-init attempts blocked); exact `Init` iff `SPEC.md` preconditions verified on every case |
| **Total** | **10,000** | **3/3 PASS** | **0.21 s** | Parallel `--release` execution |

Invariants asserted after **every single step** of the 5,000-step stateful simulation:
1. Permanent honeypot (`unlock_slot = u64::MAX`) balance **never decreases** (`balance == total_deposited`).
2. Timed vault balances **never decrease** while `current_slot < unlock_slot`.
3. Attacker token balances **always remain `0`**.
4. Standard & unlocked vault balances **always equal** `total_deposited - total_authorized_withdrawn`.
5. Every 81-byte `Vault` account remains **bit-for-bit identical** to its initial state.

Reproduce:
```bash
cargo test --release --test fuzz_ratum -- --nocapture
```

---

## 6. External Third-Party Bytecode Verification (Certora Solana Prover)

Ratum's Lean 4 theorems (`Ratum/Proofs.lean`) and `lean-svm`'s `3/3 CERTIFIED` lowering/optimization/refinement checks establish formal soundness within the Lean 4 + `lean-svm` trusted computing base. As an independent, third-party check directly on the compiled sBPF ELF bytecode (eliminating shared-toolchain assumptions), **Certora Solana Prover** (`certoraSolanaProver`) can verify CVLR/Rust invariants directly over `build/ratum.so` (or its LLVM/sBPF IR) via SMT solving:

- **Target properties to mirror in Certora:**
  1. `Withdraw` authority signer & pubkey equality (`authority.is_signer && authority.key == vault.authority`).
  2. Monotonic timelock gate (`vault.unlock_slot > 0 => clock.slot >= vault.unlock_slot`) and permanent lock for `unlock_slot == u64::MAX` when `clock.slot < u64::MAX`.
  3. Zero-backdoor `Init` (`delegate == None`, `close_authority == None`, `state == Initialized`, `owner == vault_pda`).
  4. Re-initialization impossibility on initialized 81-byte `Vault` accounts.
- **How to run externally:** Install `certora-cli`, configure a `certora/conf/ratum.conf` pointing at the compiled sBPF artifact and CVLR rule harness, and execute `certoraSolanaProver certora/conf/ratum.conf` with a `CERTORAKEY`. Because `build/ratum.so` is only 1,143 instructions with zero loops and zero heap allocations, SMT verification over the full CFG is expected to terminate in seconds.

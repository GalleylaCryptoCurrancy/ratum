# Changes to vendored lean-svm

Base: github.com/aeyakovenko/lean-svm at commit `2d2d362` (2026-12-10, Apache-2.0).
Every change is marked `[botbot patch]` in the source. The whole diff against
upstream is two files, about 50 added lines:

```bash
git clone https://github.com/aeyakovenko/lean-svm /tmp/lean-svm && git -C /tmp/lean-svm checkout 11988d8
diff -r /tmp/lean-svm vendor/lean-svm -x .git -x .lake -x .github
```

## 1. Extra syscalls

Upstream has `sol_get_rent_sysvar` and `sol_set_return_data` since `8abb4ca`, and
`sol_create_program_address` / `sol_try_find_program_address` since `9e17862`; ours
were dropped in favor of those (same names and arguments). Three remain ours:

| Lean intrinsic (`LeanSVM.*`) | Wrapper | sBPF syscall |
|---|---|---|
| `sysLogData slices n` | `logData` | `sol_log_data` |
| `sysLogPubkey ptr` | `logPubkey` | `sol_log_pubkey` |
| `sysCurveValidatePoint curve point` → rc (result arg passed as 0) | `curveValidatePoint` | `sol_curve_validate_point` (0 = valid) |

Files:

- `LeanSVM/Runtime.lean`: the intrinsics, their pure model and wrappers, at the end
  of the file.
- `LeanSVM/Compiler/Lower.lean`: the arity table (`hardwareIntrinsicRuntimeArity?`,
  which also makes them non-failing), the lowering to static sBPF v3 syscalls, and
  the two name lists (`containsSyscall`, `isNonPointerPropagatingPrim`).

## 2. Error exits already proved non-zero (now upstream)

We used to carry `foldDecidedZeroTests`, which drops the zero-guard on an error exit
that an earlier branch already proved non-zero (215,040 bytes of `bot_fund.so`).
Upstream has its own version with a soundness proof since `2b79e03`, so our patch is
gone. With upstream's, `bot_fund.so` is 466,784 bytes (466,656 with ours).

## 3. Model (`SvmState`)

No fields are added. Upstream's compiler proofs (`CompileProofs.lean`) fix the
field list of `SvmState`, so an extra field breaks them.

- "On curve" uses upstream's `LeanSVM.Ed25519.isOnCurveBytes` (was: a free oracle).
- `sol_log_data` / `sol_log_pubkey` append one line to `logs` holding the raw bytes
  (`bytesLogLine`), not the base64/base58 text the real runtime prints.

Limits of the model (proofs only; on-chain behavior is the real runtime):

- `sol_create_program_address` / `sol_try_find_program_address` abort on-chain
  (`SyscallError::BadSeeds`) for more than 16 seeds or a seed over 32 bytes; the
  model returns 1 instead. Treat these as preconditions.
- Upstream's `sysSetReturnData` fails with `invalidInstructionData` when
  `len > 1024`; on-chain the syscall aborts. `BotBot.Core.ReturnData.set` checks
  the length first.

## 4. What the rebase dropped

Until 2026-12-06 this directory was upstream `0b534f9` plus a large change to
`Lower.lean` for non-scalar values (`Option`, `Except`, structs, tuples through
join points and outlined helpers). Upstream fixed the same problems its own way
(`35b7c3c`, `b76768f` and others), so that change is gone. Checked with
`BotBot/Test/CompilerRegress.lean` on unpatched upstream lowering:

- Cases 0-9 and 11-21 give the results Lean's evaluator gives.
- The two shapes we used to reject now compile to correct code and are cases 22
  (a loop param of type `Option`) and 23 (a struct with a dependent field).
- Case 10 (a tuple through a join point, then projections) is a compile error
  upstream ("cannot safely map to fixed sBPF registers"). Our old change compiled
  it. `scripts/build.sh` checks that it stays an error and never becomes wrong
  code. Program code does not use this shape.

Other upstream changes that affect our builds:

- `Nat.add` and `Nat.mul` trap on 64-bit overflow (`ArithmeticOverflow`) instead of
  wrapping. `UInt64` arithmetic still wraps.
- `stackAlloc` inside an inlined tail-recursive loop, and a `stackAlloc` pointer
  escaping an outlined helper, are compile errors.
- `--certify` builds (translation-validated, no peephole pass). `scripts/build.sh`
  uses it for the two programs that ship and fails unless all three certificates
  are reported.

## 5. Known compiler behavior

1. **Unused intrinsic params get erased.** LCNF arity reduction drops an unused
   param of a `@[noinline]` intrinsic and renames the call (`._redArg`). Upstream
   now reports it as a compile error that names the intrinsic. Keep every
   intrinsic param used in its model, or pass constants in the lowering.
2. **Tuple through a join point** is a compile error (case 10 above). Use a
   structure, or match on the condition twice.

The workarounds in program code (`SwapBot.quoteInto`, scalar-only helpers) are still
in place; they are correct and can be removed later.

If you hit another, add it here with a minimal repro and the workaround.

## 6. Updating to a newer upstream

```bash
git clone https://github.com/aeyakovenko/lean-svm /tmp/lean-svm
cd /tmp/lean-svm && git checkout -b botbot 3a877b9
rsync -a --delete --exclude .git --exclude .lake --exclude .github <repo>/vendor/lean-svm/ ./
git add -A && git commit -m "botbot patches" && git merge origin/main
```

Resolve conflicts (expect them only around the syscall lists), copy the tree back
with the same `rsync`, then run `./scripts/build.sh`, both `./scripts/test.sh`
configurations, `tests/econ-diff` and `pnpm test:e2e`.

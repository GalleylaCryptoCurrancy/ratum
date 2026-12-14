## §30. LoopAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.LoopAuto`. Generic principles for tail-recursive
`go (i n : UInt64) (acc) : SolanaM β` loops that step `i ↦ i + 1` while `i < n`. The measure
`n.toNat - i.toNat` and the no-wrap fact `(i + 1).toNat = i.toNat + 1` are proved once
(`idx_succ_toNat`, `idx_succ_le`, `idx_le_succ`), so loop proofs contain no `UInt64` overflow reasoning.

Every principle takes the two unfolding equations of the loop, `hLt`/`hGe`:

```lean
-- hLt : ∀ i a, i < n → go i a = body i a >>= fun a' => go (i + 1) a'
-- hGe : ∀ i a, ¬ i < n → go i a = fin i a
```

`svm_loop_eqs go` proves both from the definition (`rw` + `simp`, including `bind_assoc`).

| Principle | Use | Conclusion |
|---|---|---|
| `u64_loop_ind` | any `go` incl. early exit | `Post r s'` from `Inv i a s` |
| `u64_loop_inv` | `body`/`fin` shape | `Post r s'`; `hBody` gives `Inv (i+1)` |
| `u64_loop_frame`, `u64_loop_writesWithin` | frame | `MemStackOr s s' W`, `WritesWithin R (go i a)` |
| `u64_loop_check(_zero)`, `u64_loop_check_frame` | validation | `s' = s ∧ ∀ j ∈ [i, n), Check j s` |
| `u64_loop_fold` | read-only accumulator | `r = out (u64Fold next i n a)` and `s' = s` |
| `u64_loop_mut`, `u64_loop_mut_stride` | array mutation | footprint `inSpanNat base (n*stride)` + `∀ j, Elem j s'` |
| `u64_loop_fwd`, `u64_loop_fwd_res`, `u64_loop_fwd_fold` | constructive | `∃ s', go i a s = .ok r s' ∧ Post s'` |

Stride helpers: `u64_stride_addr`, `u64_stride_span`, `u64_stride_disjoint`, `readU64_eq_of_outside`.
`u64Fold next i n a` is the pure fold of `next` over `[i, n)` (`u64Fold_lt`, `u64Fold_ge`).

### Tactics

Step goals are discharged by `svm_loop_step`: `simp` with the one-step `_ok_iff` lemmas for read-only
steps, else `svm_symexec` on the newest `… = .ok …` hypothesis followed by `svm_frame_close` for
writing steps (SymExec v3). `svm_loop_fwd_step` runs `svm_fwd_run` (ConstructiveAuto) on forward steps.

- `svm_loop_frame hLt hGe`: goal `MemStackOr s s' W` with `h : go i a s = .ok r s'`; step goals
  closed by `svm_loop_step`.
- `svm_loop_check hLt hGe Check`: goal `s' = s ∧ ∀ j, j < n → Check j s` for `go 0 () s`.
- `svm_loop_inv hLt hGe Inv Post`: goal `Post r s'`; steps and `Inv i a s` are tried automatically.
- `svm_loop_fwd hLt hGe Inv`: goal `∃ s', go i a s = .ok r0 s' ∧ Post s'` (or `∃ r s'`); `Unit`
  accumulator steps are tried with `svm_fwd_run`; other goals remain.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LoopAuto

#check @u64_loop_ind
#check @u64_loop_inv
#check @u64_loop_frame
#check @u64_loop_writesWithin
#check @u64_loop_check
#check @u64_loop_fold
#check @u64_loop_mut_stride
#check @u64_loop_fwd
#check @u64_loop_fwd_fold
#check @u64Fold_lt
#check @idx_succ_toNat

def checkNZ (p : Ptr) (n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    let v ← loadU64 p (i * 8)
    SolanaM.require (v != 0) 7
    checkNZ p n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem checkNZ_lt (p : Ptr) (n : UInt64) : ∀ i (_ : Unit), i < n →
    checkNZ p n i = (do let v ← loadU64 p (i * 8); SolanaM.require (v != 0) 7) >>=
      fun _ => checkNZ p n (i + 1) := by svm_loop_eqs checkNZ

theorem checkNZ_ge (p : Ptr) (n : UInt64) : ∀ i (_ : Unit), ¬ i < n → checkNZ p n i = pure () := by
  svm_loop_eqs checkNZ

theorem checkNZ_spec (p : Ptr) (n : UInt64) (s s' : SvmState) (h : checkNZ p n 0 s = .ok () s') :
    s' = s ∧ ∀ j, j < n → s.readU64 (p + j * 8) ≠ 0 := by
  svm_loop_check (checkNZ_lt p n) (checkNZ_ge p n) (fun j s => s.readU64 (p + j * 8) ≠ 0)

theorem checkNZ_frame (p : Ptr) (n : UInt64) (s s' : SvmState) (h : checkNZ p n 0 s = .ok () s') :
    MemStackOr s s' (fun _ => False) := by
  svm_loop_frame (checkNZ_lt p n) (checkNZ_ge p n)

def tick (p n i : UInt64) : SolanaM Unit :=
  if h : i < n then do
    storeU64 p 8 i
    tick p n (i + 1)
  else pure ()
termination_by n.toNat - i.toNat
decreasing_by rw [idx_succ_toNat h]; have := UInt64.lt_iff_toNat_lt.mp h; omega

theorem tick_lt (p n : UInt64) : ∀ i (_ : Unit), i < n →
    tick p n i = storeU64 p 8 i >>= fun _ => tick p n (i + 1) := by svm_loop_eqs tick

theorem tick_ge (p n : UInt64) : ∀ i (_ : Unit), ¬ i < n → tick p n i = pure () := by
  svm_loop_eqs tick

-- a writing loop: the step goal is closed by `svm_symexec` + `svm_frame_close`
theorem tick_frame (p n : UInt64) (s s' : SvmState) (hfit : p.toNat + 16 ≤ 2 ^ 64)
    (h : tick p n 0 s = .ok () s') : MemStackOr s s' (inSpan p 16) := by
  svm_loop_frame (tick_lt p n) (tick_ge p n)

theorem tick_inv (p n : UInt64) (s s' : SvmState) (hfit : p.toNat + 16 ≤ 2 ^ 64)
    (h : tick p n 0 s = .ok () s') : MemStackOr s s' (inSpan p 16) := by
  svm_loop_inv (tick_lt p n) (tick_ge p n) (fun _ _ st => MemStackOr s st (inSpan p 16))
    (fun _ st => MemStackOr s st (inSpan p 16))

-- constructive: every step is run by `svm_fwd_run`
theorem tick_run (p n : UInt64) (s : SvmState) (hfit : (p + 8).toNat + 8 ≤ 2 ^ 64) :
    ∃ s', tick p n 0 s = .ok () s' ∧ True := by
  svm_loop_fwd (tick_lt p n) (tick_ge p n) (fun _ _ _ => (p + 8).toNat + 8 ≤ 2 ^ 64)
```

### Folds, early exit, stride mutation, forward runs

`u64_loop_fold` (read-only sum): hypotheses `body i a s0 = .ok a' s' → s' = s0 ∧ a' = next i a ∧ Check i s0`
and `fin n a s0 = .ok r s' → s' = s0 ∧ r = out a`; the sum loop proves
`r = u64Fold (fun j a => a + s.readU64 (p + j * 8)) 0 n 0` with both obligations closed by
`svm_loop_step`. Early-exit loops (`find`) use `u64_loop_ind` with
`Inv i _ st := st = s ∧ ∀ j < i, slot j ≠ key`. Array mutation uses `u64_loop_mut_stride`
(`hBody` gives the element footprint `inSpanNat (base + i*stride) stride` and `Elem i`; `hStable` says an
earlier `Elem j` survives a later element's write). Forward runs use `svm_loop_fwd` with an invariant
over the already-written prefix. The checked benchmarks live in `LeanSVM.Verify.LoopAuto.Bench`:

| Benchmark | Principle | Heartbeats |
|---|---|---|
| `checkNZ_spec` validation over `n` slots | `svm_loop_check` | 366 |
| `sumSlots_spec` `n`-slot sum | `u64_loop_fold` | 277 |
| `findSlot_spec` `n`-slot find | `u64_loop_ind` | 704 |
| `copyWords_spec` `n`-word stride copy | `u64_loop_mut_stride` | 4730 |
| `fillWords_run` constructive fill | `svm_loop_fwd` | 3321 |
| `tick_frame` writing loop, real `W` | `svm_loop_frame` | 1084 |
| `tick_inv` writing loop | `svm_loop_inv` | 809 |
| `tick_run` automatic forward steps | `svm_loop_fwd` | 214 |

Measured with `-DElab.async=false`; units match `maxHeartbeats` (default 200000). Each theorem also
elaborates under `set_option maxHeartbeats 5000`; no override is used in the library.

# §38. Virtual-Offset Share-Pool Math (`SharePoolMath`)

`LeanSVM.Verify.SharePoolMath` provides pure-kernel ERC-4626 virtual-offset share pricing,
checked `UInt64` overflow-free bridges, interleaved pool + external-backing trace invariants,
and delayed-exit cooldown receipt theory. Import `LeanSVM.Verify` (or
`LeanSVM.Verify.SharePoolMath`) and open `LeanSVM.Verify.SharePoolMath`.

## Virtual-offset pricing, safe offsets & directed rounding

`PoolConfig` holds `(vShares, vAssets)` (`PoolConfig.standard` = `⟨1, 1⟩`;
`PoolConfig.unoffset` = `⟨0, 0⟩`):

- `PoolConfig.SafeOffset cfg` requires `0 < cfg.vShares ∧ 0 < cfg.vAssets ∧ cfg.vAssets ≤ cfg.vShares`
  (`PoolConfig.safeOffset_standard` proves `PoolConfig.standard.SafeOffset`).
- **Warning (`vAssets > vShares`):** Never configure `vAssets > vShares` — otherwise an attacker
  who seeds `seed`, donates `don`, and front-runs a zero-share victim deposit can extract up to
  `vAssets - 1` net real assets (`virtual_offset_inflation_no_profit`, e.g. `⟨1, 2⟩`, `seed = 4`,
  `don = 1`, `victim = 2` yields `attOut = 6 > 5`). Under `cfg.SafeOffset`,
  `safeOffset_inflation_no_profit` and `safeOffset_backing_inflation_no_profit` guarantee
  `attOut ≤ seed + don` unconditionally.
- `mintShares cfg a S A` — floored share mint `⌊a * (S + vShares) / (A + vAssets)⌋`.
- `redeemAssets cfg sh S A` — floored asset payout `⌊sh * (A + vAssets) / (S + vShares)⌋`.
- `burnSharesForAssets cfg a S A` — ceiled shares burned `⌈a * (S + vShares) / (A + vAssets)⌉`.
- `assetsForMintCeil cfg sh S A` — ceiled assets to mint `sh`.
- (Pure `Nat` definitions totalize zero denominators to `0`; Section 2 checked `UInt64` ops fail
  closed on zero denominators.)

Every rounding favors the pool: deposit-then-redeem yields `≤ a`
(`roundtrip_deposit_withdraw_le`), deposits and both floor/ceil withdrawals preserve the
virtual-share backing ratio `(A + vA) / (S + vS)`, `burnSharesForAssets_le_iff_le_redeemAssets`
gives the exact Galois equivalence, `safeOffset_inflation_no_profit` rules out net attacker cash
extraction whenever `SafeOffset` holds, and `dead_shares_inflation_bound` proves the dead-share
bound under the quadratic threshold `s * cap ≤ C * (D * D + (D - 1) * s)`.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SharePoolMath

#check @PoolConfig.standard
#check @PoolConfig.SafeOffset
#check @PoolConfig.safeOffset_standard
#check @mintShares
#check @redeemAssets
#check @burnSharesForAssets
#check @roundtrip_deposit_withdraw_le
#check @deposit_preserves_ratio_ge
#check @withdraw_preserves_ratio_ge
#check @ceil_burn_preserves_ratio_ge
#check @burnSharesForAssets_le_iff_le_redeemAssets
#check @first_deposit_donation_bound
#check @virtual_offset_inflation_no_profit
#check @safeOffset_backing_inflation_no_profit
#check @safeOffset_inflation_no_profit
#check @first_deposit_dead_shares_lock
#check @dead_shares_inflation_bound

example (cfg : PoolConfig) (seed don victim : Nat) (hSafe : cfg.SafeOffset) :
    let attSh := mintShares cfg seed 0 0
    let A₁ := seed + don
    let vicSh := mintShares cfg victim attSh A₁
    redeemAssets cfg attSh (attSh + vicSh) (A₁ + victim) ≤ A₁ :=
  (safeOffset_inflation_no_profit cfg seed don victim hSafe).1
```

## `UInt64` checked math bridges

`mintShares64`, `redeemAssets64`, and `burnSharesForAssets64` compose
`TypedMath.checkedAdd64Err` with `TypedMath.mulDivFloor64` and `TypedMath.mulDivCeil64`.
`u64_no_overflow_iff` gives the exact `Nat` refinement and overflow bounds for all three,
while `mulDivFloor64_u64_exact_of_prod_lt` and `mulDivCeil64_u64_exact_of_prod_le` discharge
liveness directly from product bounds.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SharePoolMath

#check @mintShares64
#check @redeemAssets64
#check @burnSharesForAssets64
#check @u64_no_overflow_iff
#check @mintShares64_no_overflow_iff
#check @redeemAssets64_no_overflow_iff
#check @burnSharesForAssets64_no_overflow_iff
#check @mintShares64_succeeds
#check @redeemAssets64_succeeds
#check @burnSharesForAssets64_succeeds
#check @mintShares64_roundtrip_redeemAssets64_le
#check @mulDivFloor64_u64_exact_of_prod_lt
#check @mulDivCeil64_u64_exact_of_prod_le
```

## Interleaved `SharePoolTrace`, cash floors & solvency

`PoolState` tracks `{ totalShares, totalAssets }`. `SharePoolStep cfg Ext` models four
transitions: `.deposit`, `.withdraw` (floor or capped payout), `.externalGain` (`Δ ≥ 0`), and
`.externalCashDelta` (arbitrary `Ext st newAssets` external backing update). `SharePoolTrace`
is its reflexive-transitive closure (with `.single` and `.trans`).

- `trace_ratio_monotone`: any trace with non-decreasing `Ext` preserves `RatioLe`.
- `trace_ratio_floor_preserved`: any trace whose `Ext` respects a `num/den` ratio floor
  preserves that floor across arbitrary deposits and withdrawals.
- `safeOffset_trace_inflation_no_profit`: any non-dilutive trace from genesis under
  `cfg.SafeOffset` ensures pre-existing holders cannot extract net real assets from newcomers.
- `late_depositor_cash_floor` / `late_depositor_cash_floor_with_loss_bound`: proves that a
  depositor entering at `s0` recovers at least their proportional cash floor at any later
  `s2` (within 1 atom when share price `≤ 1`, or exact `minted`-slippage floor).
- `pool_solvent_invariant` / `pool_solvent_after_trace` / `receiptPoolBounded_virtual_solvent`:
  sum of claimable redemptions over shares `≤ totalShares` never exceeds real `totalAssets`
  whenever `BackingGeVirtual cfg st` (`totalShares * vA ≤ totalAssets * vS`).
- `PoolLedgerTrace` + `trace_asset_conservation`: exact asset conservation across traces.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SharePoolMath

#check @PoolState
#check @SharePoolStep
#check @SharePoolTrace
#check @SharePoolTrace.single
#check @SharePoolTrace.trans
#check @trace_ratio_monotone
#check @trace_ratio_floor_preserved
#check @safeOffset_trace_inflation_no_profit
#check @late_depositor_cash_floor
#check @late_depositor_cash_floor_with_loss_bound
#check @pool_solvent_invariant
#check @pool_solvent_after_trace
#check @receiptPoolBounded_virtual_solvent
#check @PoolLedgerTrace
#check @trace_asset_conservation

example {Ext : PoolState → Nat → Prop}
    (hExt : ∀ st newA, Ext st newA → st.totalAssets ≤ newA)
    {s0 s1 : PoolState} (hTr : SharePoolTrace PoolConfig.standard Ext s0 s1) :
    RatioLe PoolConfig.standard s0 s1 :=
  (trace_ratio_monotone hExt (by simp [PoolConfig.standard]) hTr).2
```

## Delayed-exit receipt theory (`ExitReceipt`) & checked `UInt64` cooldown

`ExitReceipt` tracks
`{ shares, startSlot, exitReqSlot, pendingExitShares, exitCapRemaining, minRewardSize }`:

- `onDeposit`: requires `pendingExitShares = 0 ∧ 0 < mintSh`, advances
  `startSlot := max startSlot curSlot`, and updates `minRewardSize` (smallest total `shares`
  held; `activeShares = shares - pendingExitShares` tracks non-queued shares). Rejecting deposits
  while an exit is pending prevents post-request deposits from collapsing `rewardWindow`.
- `onRequestExit reqSh cap curSlot`: requires `pendingExitShares = 0`, `0 < reqSh ≤ shares`, and
  `startSlot ≤ curSlot`; locks `exitReqSlot := curSlot`, `pendingExitShares := reqSh`, and
  `exitCapRemaining := cap` (typically `snapshotExitCap cfg reqSh S A`).
- `onCancelExit curSlot`: when `0 < pendingExitShares`, clears `pendingExitShares`, `exitReqSlot`,
  and `exitCapRemaining` and advances `startSlot := max startSlot curSlot` (no-op when idle).
- `onExecuteExit delay` / `onExecuteExitCapped cfg delay`: requires
  `0 < burnSh ≤ pendingExitShares ≤ shares` and `exitReqSlot + delay ≤ curSlot`; shrinks
  `exitCapRemaining` proportionally by `⌊burnSh * exitCapRemaining / pendingExitShares⌋`
  and clears `exitReqSlot`/`exitCapRemaining` when drained.
- `CappedExitTrace` + `cumulative_partial_exits_le_cap` / `request_snapshot_partial_exits_le_cap`:
  across ANY sequence of partial or full fills (regardless of pool NAV moves in between), total
  payouts satisfy `totPay + rN.exitCapRemaining ≤ snapshotExitCap`.
- `trace_reward_window_capped`: across ANY `ReceiptTrace`, `rN.inv` holds (`pendingExitShares > 0`
  implies `startSlot ≤ exitReqSlot`), `startSlot` is monotone, and pending windows reject deposits.
- `cooldownUnlockSlot64` / `requireCooldownElapsed64` / `cooldown_u64_no_wrap_iff` /
  `requireCooldownElapsed64_rejects_wrap`: checked `UInt64` slot cooldown gate preventing `2^64`
  modular wraparound on `exitReqSlot + delay`.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SharePoolMath

#check @ExitReceipt
#check @ExitReceipt.inv
#check @ExitReceipt.onDeposit
#check @ExitReceipt.onRequestExit
#check @ExitReceipt.onCancelExit
#check @ExitReceipt.onExecuteExit
#check @ExitReceipt.onExecuteExitCapped
#check @ExitReceipt.no_same_slot_sandwich
#check @ExitReceipt.reward_window_capped
#check @ExitReceipt.trace_reward_window_capped
#check @ExitReceipt.ReceiptStep.while_pending_preserves_window
#check @ExitReceipt.exit_burn_le_pending
#check @ExitReceipt.receipt_inv_preserved
#check @ExitReceipt.ReceiptTrace.preserves_inv
#check @snapshotExitCap
#check @cappedExitPayout
#check @cappedExitPayout_loss_absorbed
#check @CappedExitTrace
#check @cumulative_partial_exits_le_cap
#check @request_snapshot_partial_exits_le_cap
#check @cooldownUnlockSlot64
#check @requireCooldownElapsed64
#check @requireCooldownElapsed64_ok_iff
#check @cooldown_u64_no_wrap_iff
#check @requireCooldownElapsed64_rejects_wrap

example (delay : Nat) (r r1 r2 : ExitReceipt) (reqSh cap burnSh slot : Nat)
    (hDelay : 0 < delay)
    (hReq : r.onRequestExit reqSh cap slot = some r1)
    (hExec : r1.onExecuteExit delay burnSh slot = some r2) : False :=
  (ExitReceipt.no_same_slot_sandwich delay r r1 r2 reqSh cap burnSh slot slot
    hDelay hReq hExec).2.2 rfl
```

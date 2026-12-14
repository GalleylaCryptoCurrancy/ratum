/-
  LeanSVM.Verify.SharePool
  Reusable ERC-4626 / Solana LP Share-Pool Verification & `Nodup` Finite-Sum
  Receipt-Bounding Toolkit (for vaults, insurance funds, staking pools, and LP programs).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  zero `sorry`, zero `bv_decide`, zero `native_decide`, zero warnings.
-/
import LeanSVM.Verify.World
import LeanSVM.Verify.ProRata

namespace LeanSVM.Verify.SharePool

open LeanSVM.Verify

/-! ### 1. Pure ERC-4626 / LP Share-Pool Math & NAV Monotonicity -/

/-- Floored LP shares minted on depositing `amount` into `(totShares, nav)`: `⌊amount * totShares / nav⌋`. -/
def sharesOf (amount totShares nav : Nat) : Nat := (amount * totShares) / nav

/-- Floored asset payout on redeeming `shares` from `(totShares, nav)`: `⌊shares * nav / totShares⌋`. -/
def redemptionOf (shares totShares nav : Nat) : Nat := (shares * nav) / totShares

theorem sharesOf_mul_le (amount totShares nav : Nat) :
    sharesOf amount totShares nav * nav ≤ amount * totShares :=
  Nat.div_mul_le_self (amount * totShares) nav

theorem redemptionOf_mul_le (shares totShares nav : Nat) :
    redemptionOf shares totShares nav * totShares ≤ shares * nav :=
  Nat.div_mul_le_self (shares * nav) totShares

theorem sharesOf_mono_amount {a1 a2 totShares nav : Nat} (h : a1 ≤ a2) :
    sharesOf a1 totShares nav ≤ sharesOf a2 totShares nav :=
  Nat.div_le_div_right (Nat.mul_le_mul_right totShares h)

theorem redemptionOf_mono_shares {s1 s2 totShares nav : Nat} (h : s1 ≤ s2) :
    redemptionOf s1 totShares nav ≤ redemptionOf s2 totShares nav :=
  Nat.div_le_div_right (Nat.mul_le_mul_right nav h)

theorem redemptionOf_mono_nav {shares totShares n1 n2 : Nat} (h : n1 ≤ n2) :
    redemptionOf shares totShares n1 ≤ redemptionOf shares totShares n2 :=
  Nat.div_le_div_right (Nat.mul_le_mul_left shares h)

/-- Redeeming `shares ≤ totShares` never pays out more than `nav`. -/
theorem redemptionOf_le_nav (shares totShares nav : Nat)
    (_hTot : 0 < totShares) (hLe : shares ≤ totShares) :
    redemptionOf shares totShares nav ≤ nav :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right nav hLe)

/-- **Zero-Profit Deposit-Then-Redeem Round-Trip (`lp_roundtrip_no_profit`)**:
    Depositing `amt` into `(totSh, nav)` (`0 < totSh`, `0 < nav`) and immediately
    redeeming all newly minted shares never yields more than `amt`. -/
theorem lp_roundtrip_no_profit (amt totSh nav : Nat)
    (_hTot : 0 < totSh) (_hNav : 0 < nav) :
    redemptionOf (sharesOf amt totSh nav) (totSh + sharesOf amt totSh nav) (nav + amt) ≤ amt := by
  unfold redemptionOf
  apply Nat.div_le_of_le_mul
  have h1 : sharesOf amt totSh nav * (nav + amt) ≤ amt * (totSh + sharesOf amt totSh nav) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (sharesOf amt totSh nav) amt]
    exact Nat.add_le_add_right (sharesOf_mul_le amt totSh nav) (amt * sharesOf amt totSh nav)
  rw [Nat.mul_comm (totSh + sharesOf amt totSh nav) amt]
  exact h1

/-- **First-Deposit Donation Lock & Dead-Shares (`first_deposit_locks_donation`)**:
    On an empty pool with pre-existing donation `don` and initial deposit `amt > deadSh`,
    setting `newTotSh = don + amt` ensures zero donated tokens are captured under both
    `mintSh = amt` and `mintSh = amt - deadSh`. -/
theorem first_deposit_locks_donation (don amt deadSh : Nat) (hAmt : deadSh < amt) :
    (amt * (don + amt)) / (don + amt) = amt ∧
    ((amt - deadSh) * (don + amt)) / (don + amt) = amt - deadSh := by
  have hPos : 0 < don + amt := by omega
  exact ⟨Nat.mul_div_cancel amt hPos, Nat.mul_div_cancel (amt - deadSh) hPos⟩

/-- `redemptionOf` form of `first_deposit_locks_donation`. -/
theorem first_deposit_locks_donation_redemption (don amt deadSh : Nat) (hAmt : deadSh < amt) :
    redemptionOf amt (don + amt) (don + amt) = amt ∧
    redemptionOf (amt - deadSh) (don + amt) (don + amt) = amt - deadSh ∧
    redemptionOf (amt - deadSh) (don + amt) (don + amt) ≤ amt := by
  have ⟨h1, h2⟩ := first_deposit_locks_donation don amt deadSh hAmt
  exact ⟨h1, h2, by unfold redemptionOf; rw [h2]; omega⟩

/-- **Donation NAV Monotonicity (`donate_nav_monotone`)**:
    Adding `don` to `nav` with `totSh` unchanged preserves/increases per-share NAV. -/
theorem donate_nav_monotone (nav don totSh : Nat) :
    nav * totSh ≤ (nav + don) * totSh :=
  Nat.mul_le_mul_right totSh (Nat.le_add_right nav don)

/-- **Dead-Shares Anti-Inflation (`dead_shares_anti_inflation`)**:
    With `0 < deadSh ≤ totSh`, any donation `don` preserves/increases per-share NAV and
    any subsequent deposit-then-redeem round-trip never profits from rounding. -/
theorem dead_shares_anti_inflation (deadSh totSh nav don amt : Nat)
    (hDeadPos : 0 < deadSh) (hDeadLe : deadSh ≤ totSh) :
    0 < totSh ∧
    nav * totSh ≤ (nav + don) * totSh ∧
    redemptionOf (sharesOf amt totSh (nav + don))
      (totSh + sharesOf amt totSh (nav + don)) ((nav + don) + amt) ≤ amt := by
  have hTotPos : 0 < totSh := Nat.lt_of_lt_of_le hDeadPos hDeadLe
  refine ⟨hTotPos, donate_nav_monotone nav don totSh, ?_⟩
  rcases Nat.eq_zero_or_pos (nav + don) with hZero | hPos
  · rw [hZero]; simp [sharesOf, redemptionOf]
  · exact lp_roundtrip_no_profit amt totSh (nav + don) hTotPos hPos

/-- **Mint NAV Monotonicity (`mint_nav_monotone`)**:
    Minting `newSh = sharesOf amt totSh nav` (`0 < totSh`, `0 < nav`) preserves/increases
    per-share NAV: `nav * (totSh + newSh) ≤ (nav + amt) * totSh`. -/
theorem mint_nav_monotone (amt totSh nav : Nat)
    (_hTot : 0 < totSh) (_hNav : 0 < nav) :
    nav * (totSh + sharesOf amt totSh nav) ≤ (nav + amt) * totSh := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm nav (sharesOf amt totSh nav)]
  exact Nat.add_le_add_left (sharesOf_mul_le amt totSh nav) (nav * totSh)

/-- **Burn NAV Monotonicity (`burn_nav_monotone`)**:
    Burning `sh ≤ totSh` (`0 < totSh`) paying `payout = redemptionOf sh totSh nav`
    preserves/increases per-share NAV: `nav * (totSh - sh) ≤ (nav - payout) * totSh`. -/
theorem burn_nav_monotone (sh totSh nav : Nat)
    (hShLe : sh ≤ totSh) (hTot : 0 < totSh) :
    nav * (totSh - sh) ≤ (nav - redemptionOf sh totSh nav) * totSh := by
  have hPayLe : redemptionOf sh totSh nav ≤ nav := redemptionOf_le_nav sh totSh nav hTot hShLe
  have hMul : redemptionOf sh totSh nav * totSh ≤ sh * nav := redemptionOf_mul_le sh totSh nav
  have h1 : nav * (totSh - sh) + sh * nav = nav * totSh := by
    rw [Nat.mul_comm sh nav, ← Nat.mul_add, Nat.sub_add_cancel hShLe]
  have h2 : (nav - redemptionOf sh totSh nav) * totSh + redemptionOf sh totSh nav * totSh =
      nav * totSh := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hPayLe]
  omega

/-- **Per-Share NAV Transitivity (`nav_monotone_trans`)**:
    Chains `nav0 * totSh1 ≤ nav1 * totSh0` and `nav1 * totSh2 ≤ nav2 * totSh1` when `0 < totSh1`. -/
theorem nav_monotone_trans {nav0 totSh0 nav1 totSh1 nav2 totSh2 : Nat}
    (h01 : nav0 * totSh1 ≤ nav1 * totSh0)
    (h12 : nav1 * totSh2 ≤ nav2 * totSh1)
    (hTot1 : 0 < totSh1) :
    nav0 * totSh2 ≤ nav2 * totSh0 := by
  have hMul : (nav0 * totSh2) * totSh1 ≤ (nav2 * totSh0) * totSh1 := by
    calc (nav0 * totSh2) * totSh1
        = (nav0 * totSh1) * totSh2 := Nat.mul_right_comm _ _ _
      _ ≤ (nav1 * totSh0) * totSh2 := Nat.mul_le_mul_right totSh2 h01
      _ = (nav1 * totSh2) * totSh0 := Nat.mul_right_comm _ _ _
      _ ≤ (nav2 * totSh1) * totSh0 := Nat.mul_le_mul_right totSh0 h12
      _ = (nav2 * totSh0) * totSh1 := Nat.mul_right_comm _ _ _
  exact Nat.le_of_mul_le_mul_right hMul hTot1

/-- Positive initial NAV + positive final shares + non-decreasing NAV ratio implies positive final NAV. -/
theorem nav_monotone_pos_nav {nav0 totSh0 nav1 totSh1 : Nat}
    (hNav0 : 0 < nav0) (hTot1 : 0 < totSh1)
    (hNav : nav0 * totSh1 ≤ nav1 * totSh0) : 0 < nav1 := by
  have hLt : 0 < nav1 * totSh0 := Nat.lt_of_lt_of_le (Nat.mul_pos hNav0 hTot1) hNav
  rcases Nat.eq_zero_or_pos nav1 with h0 | hp
  · simp [h0] at hLt
  · exact hp

/-- **Redemption Monotonicity (`nav_monotone_implies_redemption_monotone`)**:
    Non-decreasing per-share NAV (`nav0 * totSh1 ≤ nav1 * totSh0`) with `0 < totSh0`, `0 < totSh1`
    implies non-decreasing floored redemption for any fixed share count `sh`. -/
theorem nav_monotone_implies_redemption_monotone {nav0 totSh0 nav1 totSh1 : Nat} (sh : Nat)
    (hTot0 : 0 < totSh0) (hTot1 : 0 < totSh1)
    (hNav : nav0 * totSh1 ≤ nav1 * totSh0) :
    redemptionOf sh totSh0 nav0 ≤ redemptionOf sh totSh1 nav1 := by
  unfold redemptionOf
  apply (Nat.le_div_iff_mul_le hTot1).mpr
  refine Nat.le_of_mul_le_mul_right ?_ hTot0
  calc (sh * nav0 / totSh0) * totSh1 * totSh0
      = (sh * nav0 / totSh0) * totSh0 * totSh1 := Nat.mul_right_comm _ _ _
    _ ≤ (sh * nav0) * totSh1 := Nat.mul_le_mul_right totSh1 (Nat.div_mul_le_self _ _)
    _ = sh * (nav0 * totSh1) := Nat.mul_assoc _ _ _
    _ ≤ sh * (nav1 * totSh0) := Nat.mul_le_mul_left sh hNav
    _ = (sh * nav1) * totSh0 := (Nat.mul_assoc _ _ _).symm

/-- Corollary: burning `sh < totSh` never reduces any remaining LP's floored redemption value. -/
theorem burn_redemption_monotone (sh otherSh totSh nav : Nat) (hLt : sh < totSh) :
    redemptionOf otherSh totSh nav ≤
      redemptionOf otherSh (totSh - sh) (nav - redemptionOf sh totSh nav) :=
  nav_monotone_implies_redemption_monotone otherSh
    (Nat.lt_of_le_of_lt (Nat.zero_le _) hLt) (Nat.sub_pos_of_lt hLt)
    (burn_nav_monotone sh totSh nav (Nat.le_of_lt hLt) (Nat.lt_of_le_of_lt (Nat.zero_le _) hLt))

/-- Ceiled LP shares burned/required for `qty` assets in `(totSh, nav)`: `⌈qty * totSh / nav⌉` (or `0` when `nav = 0`). -/
def sharesCeil (qty totSh nav : Nat) : Nat :=
  if nav = 0 then 0 else (qty * totSh + nav - 1) / nav

/-- Ceiled asset obligation for `sh` shares in `(totSh, nav)`: `⌈sh * nav / totSh⌉` (or `0` when `totSh = 0`). -/
def assetsCeil (sh totSh nav : Nat) : Nat :=
  if totSh = 0 then 0 else (sh * nav + totSh - 1) / totSh

theorem sharesCeil_ge_sharesOf (qty totSh nav : Nat) :
    sharesOf qty totSh nav ≤ sharesCeil qty totSh nav := by
  by_cases h : nav = 0
  · simp [sharesCeil, sharesOf, h]
  · have hle : qty * totSh ≤ qty * totSh + nav - 1 := by omega
    rw [sharesCeil, sharesOf, ite_eq_right h]
    exact Nat.div_le_div_right hle

theorem assetsCeil_ge_redemptionOf (sh totSh nav : Nat) :
    redemptionOf sh totSh nav ≤ assetsCeil sh totSh nav := by
  by_cases h : totSh = 0
  · simp [redemptionOf, assetsCeil, h]
  · have h1 : sh * nav / totSh ≤ (sh * nav + totSh - 1) / totSh :=
      Nat.div_le_div_right (by omega)
    simp [redemptionOf, assetsCeil, h]
    exact h1

/-- Burning ceiled shares `sharesCeil qty totSh nav < totSh` for `qty ≤ nav` assets
    never decreases per-share NAV: `nav * (totSh - sharesCeil qty totSh nav) ≤ (nav - qty) * totSh`. -/
theorem burnCeil_nav_monotone (qty totSh nav : Nat)
    (hNav : 0 < nav) (hQty : qty ≤ nav) (hShLe : sharesCeil qty totSh nav ≤ totSh) :
    nav * (totSh - sharesCeil qty totSh nav) ≤ (nav - qty) * totSh := by
  let _ := hQty
  have hne : nav ≠ 0 := by omega
  have hdef : sharesCeil qty totSh nav = (qty * totSh + nav - 1) / nav := ite_eq_right hne
  have h1 : nav * sharesCeil qty totSh nav + (qty * totSh + nav - 1) % nav
      = qty * totSh + nav - 1 := by
    rw [hdef]
    exact Nat.div_add_mod _ _
  have h2 : (qty * totSh + nav - 1) % nav < nav := Nat.mod_lt _ hNav
  have key : qty * totSh ≤ nav * sharesCeil qty totSh nav := by omega
  have h7 : nav * sharesCeil qty totSh nav ≤ nav * totSh :=
    Nat.mul_le_mul (Nat.le_refl nav) hShLe
  have h5 : nav * (totSh - sharesCeil qty totSh nav)
      = nav * totSh - nav * sharesCeil qty totSh nav := Nat.mul_sub nav totSh _
  have h6 : (nav - qty) * totSh = nav * totSh - qty * totSh := Nat.sub_mul nav qty totSh
  rw [h5, h6]
  omega

/-- Burning ceiled shares `sharesCeil qty totSh nav < totSh` for `qty ≤ nav` assets
    never reduces any remaining LP's floored redemption value. -/
theorem burnCeil_redemption_monotone (qty otherSh totSh nav : Nat)
    (hNav : 0 < nav) (hQty : qty ≤ nav) (hShLt : sharesCeil qty totSh nav < totSh) :
    redemptionOf otherSh totSh nav ≤
      redemptionOf otherSh (totSh - sharesCeil qty totSh nav) (nav - qty) := by
  have hNe : nav ≠ 0 := by
    intro hn
    subst hn
    omega
  have hSc : sharesCeil qty totSh nav = (qty * totSh + nav - 1) / nav := by
    rw [sharesCeil, ite_eq_right hNe]
  have hTotPos : 0 < totSh := Nat.lt_of_le_of_lt (Nat.zero_le (sharesCeil qty totSh nav)) hShLt
  have hScLe : sharesCeil qty totSh nav ≤ totSh := Nat.le_of_lt hShLt
  have hNavSc : nav * sharesCeil qty totSh nav ≥ qty * totSh := by
    have h1 : nav * ((qty * totSh + nav - 1) / nav) + (qty * totSh + nav - 1) % nav = qty * totSh + nav - 1 :=
      Nat.div_add_mod (qty * totSh + nav - 1) nav
    have h2 : (qty * totSh + nav - 1) % nav < nav := Nat.mod_lt _ hNav
    have h3 : (qty * totSh + nav - 1) % nav ≤ nav - 1 := by
      omega
    calc nav * sharesCeil qty totSh nav
        = nav * ((qty * totSh + nav - 1) / nav) := by
          rw [hSc]
      _ = qty * totSh + nav - 1 - (qty * totSh + nav - 1) % nav := by
          have hsub : (qty * totSh + nav - 1) % nav ≤ qty * totSh + nav - 1 := by
            omega
          omega
      _ ≥ qty * totSh + nav - 1 - (nav - 1) := Nat.sub_le_sub_left h3 _
      _ = qty * totSh := by
          have h5 : nav - 1 ≤ qty * totSh + nav - 1 := by
            have h6 : nav - 1 ≤ nav := Nat.sub_le nav 1
            have h7 : nav ≤ qty * totSh + nav := Nat.le_add_left nav (qty * totSh)
            omega
          omega
  have hMain : nav * (totSh - sharesCeil qty totSh nav) ≤ (nav - qty) * totSh := by
    have h1 : nav * (totSh - sharesCeil qty totSh nav) + nav * sharesCeil qty totSh nav = nav * totSh := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hScLe]
    have h3 : nav * (totSh - sharesCeil qty totSh nav) + qty * totSh ≤ (nav - qty) * totSh + qty * totSh := by
      calc nav * (totSh - sharesCeil qty totSh nav) + qty * totSh
          ≤ nav * (totSh - sharesCeil qty totSh nav) + nav * sharesCeil qty totSh nav :=
            Nat.add_le_add_left hNavSc (nav * (totSh - sharesCeil qty totSh nav))
      _ = nav * totSh := h1
      _ ≤ (nav - qty) * totSh + qty * totSh := by
          have h4 : nav ≤ (nav - qty) + qty := by
            have h5 : qty ≤ nav := hQty
            have h6 : nav - qty + qty = nav := Nat.sub_add_cancel h5
            omega
          calc nav * totSh ≤ ((nav - qty) + qty) * totSh := Nat.mul_le_mul_right totSh h4
            _ = (nav - qty) * totSh + qty * totSh := Nat.add_mul (nav - qty) qty totSh
    exact Nat.le_of_add_le_add_right h3
  exact nav_monotone_implies_redemption_monotone otherSh hTotPos
    (Nat.sub_pos_of_lt hShLt) hMain

/-- Liquidating `sh ≤ totSh` shares and deducting `min nav (assetsCeil sh totSh nav)` from `nav`
    preserves `nav ≤ totSh` and the share-pool solvency ratio `(nav - aRem) * totSh ≤ nav * (totSh - sh)`. -/
theorem liqCeil_assets_preserves_ratio (sh totSh nav : Nat)
    (hTot : 0 < totSh) (hShLe : sh ≤ totSh) (hNavLe : nav ≤ totSh) :
    let aRem := min nav (assetsCeil sh totSh nav)
    nav - aRem ≤ totSh - sh ∧ (nav - aRem) * totSh ≤ nav * (totSh - sh) := by
  by_cases hLe : assetsCeil sh totSh nav ≤ nav
  · have hMin : min nav (assetsCeil sh totSh nav) = assetsCeil sh totSh nav := by
      rw [Nat.min_eq_right hLe]
    simp only [hMin]
    have hTotNe : totSh ≠ 0 := Nat.ne_of_gt hTot
    have hCeil : assetsCeil sh totSh nav = (sh * nav + totSh - 1) / totSh := by
      unfold assetsCeil
      simp [hTotNe]
    have hMul : sh * nav ≤ totSh * assetsCeil sh totSh nav := by
      rw [hCeil]
      have h1 : totSh * ((sh * nav + totSh - 1) / totSh) + (sh * nav + totSh - 1) % totSh = sh * nav + totSh - 1 :=
        Nat.div_add_mod _ _
      have h2 : (sh * nav + totSh - 1) % totSh < totSh := Nat.mod_lt _ hTot
      have h3 : sh * nav + totSh - 1 < sh * nav + totSh := by omega
      omega
    have hAeLeNav : assetsCeil sh totSh nav ≤ nav := hLe
    have hShLeTot : sh ≤ totSh := hShLe
    have hEq1 : (nav - assetsCeil sh totSh nav) * totSh + assetsCeil sh totSh nav * totSh = nav * totSh := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hAeLeNav]
    have hEq2 : nav * (totSh - sh) + nav * sh = nav * totSh := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hShLeTot]
    have hMul' : nav * sh ≤ assetsCeil sh totSh nav * totSh := by
      have h1 : nav * sh = sh * nav := Nat.mul_comm nav sh
      have h2 : assetsCeil sh totSh nav * totSh = totSh * assetsCeil sh totSh nav := Nat.mul_comm _ _
      rw [h1, h2]
      exact hMul
    have hGoal2 : (nav - assetsCeil sh totSh nav) * totSh ≤ nav * (totSh - sh) := by
      have h1 : (nav - assetsCeil sh totSh nav) * totSh + assetsCeil sh totSh nav * totSh =
          nav * (totSh - sh) + nav * sh := by
        rw [hEq1, hEq2]
      omega
    have hGoal1 : nav - assetsCeil sh totSh nav ≤ totSh - sh := by
      have h1 : (nav - assetsCeil sh totSh nav) * totSh ≤ nav * (totSh - sh) := hGoal2
      have h2 : nav * (totSh - sh) ≤ totSh * (totSh - sh) := Nat.mul_le_mul_right (totSh - sh) hNavLe
      have h3 : (nav - assetsCeil sh totSh nav) * totSh ≤ totSh * (totSh - sh) := Nat.le_trans h1 h2
      have h4 : (nav - assetsCeil sh totSh nav) * totSh ≤ (totSh - sh) * totSh := by
        rw [Nat.mul_comm (totSh - sh) totSh]
        exact h3
      exact Nat.le_of_mul_le_mul_right h4 hTot
    exact ⟨hGoal1, hGoal2⟩
  · have hMin : min nav (assetsCeil sh totSh nav) = nav := by
      rw [Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_le hLe))]
    simp only [hMin]
    constructor
    · simp
    · simp

/-- Minting floored shares on depositing `qty` and immediately burning ceiled shares to withdraw `qty`
    requires burning at least as many shares as were minted (`sharesOf ≤ sharesCeil`). -/
theorem mint_then_burnCeil_roundtrip_no_profit (qty totSh nav : Nat)
    (hTot : 0 < totSh) (hNav : 0 < nav) :
    sharesOf qty totSh nav ≤ sharesCeil qty (totSh + sharesOf qty totSh nav) (nav + qty) := by
  let _ := hTot
  let newSh := sharesOf qty totSh nav
  have hNewPos : 0 < nav + qty := by omega
  unfold sharesCeil
  have hZero : nav + qty ≠ 0 := Nat.ne_of_gt hNewPos
  rw [ite_eq_right hZero]
  apply (Nat.le_div_iff_mul_le hNewPos).mpr
  have h1 : newSh * (nav + qty) ≤ qty * (totSh + newSh) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm newSh qty]
    exact Nat.add_le_add_right (sharesOf_mul_le qty totSh nav) (qty * newSh)
  have h2 : qty * (totSh + newSh) ≤ qty * (totSh + newSh) + (nav + qty) - 1 := by
    have h3 : 1 ≤ nav + qty := hNewPos
    have h4 : qty * (totSh + newSh) + 1 ≤ qty * (totSh + newSh) + (nav + qty) :=
      Nat.add_le_add_left h3 (qty * (totSh + newSh))
    omega
  calc newSh * (nav + qty)
      ≤ qty * (totSh + newSh) := h1
    _ ≤ qty * (totSh + newSh) + (nav + qty) - 1 := h2

/-! ### 2. `List.sum` & `Nodup` Finite-Sum Helpers -/

theorem listSum_eq_sum (xs : List Nat) : listSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [listSum, ih]

theorem sum_map_le_of_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem sum_map_eq_of_eq {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : (xs.map f).sum = (xs.map g).sum :=
  Nat.le_antisymm
    (sum_map_le_of_le xs f g fun x hx => Nat.le_of_eq (h x hx))
    (sum_map_le_of_le xs g f fun x hx => Nat.le_of_eq (h x hx).symm)

theorem sum_map_eq_zero_of_zero {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), Nat.zero_add]
    exact ih fun y hy => h y (by simp [hy])

theorem not_mem_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α}
    (hNodup : xs.Nodup) : a ∉ xs.erase a := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rcases List.nodup_cons.mp hNodup with ⟨hxNotMem, hRestNodup⟩
    cases hBeq : (x == a) with
    | true =>
      have hEq : x = a := eq_of_beq hBeq
      subst hEq; simpa [List.erase_cons_head] using hxNotMem
    | false =>
      have hNe : x ≠ a := fun h => by subst h; simp at hBeq
      rw [List.erase_cons_tail (by simp [hBeq])]
      intro hMem
      exact (List.mem_cons.mp hMem).elim (fun h => hNe h.symm) (ih hRestNodup)

theorem sum_map_erase_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α) (f : α → Nat)
    (hNodup : xs.Nodup) (hMem : a ∈ xs) :
    (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
  induction xs with
  | nil => cases hMem
  | cons x rest ih =>
    rcases List.nodup_cons.mp hNodup with ⟨_, hRestNodup⟩
    cases hBeq : (x == a) with
    | true =>
      have hEq : x = a := eq_of_beq hBeq
      subst hEq; simp [List.erase_cons_head]
    | false =>
      have hNe : x ≠ a := fun h => by subst h; simp at hBeq
      have hMemR : a ∈ rest := (List.mem_cons.mp hMem).resolve_left (Ne.symm hNe)
      rw [List.erase_cons_tail (by simp [hBeq])]
      simp only [List.map_cons, List.sum_cons]
      have hSub := ih hRestNodup hMemR; omega

theorem sum_map_add_at_nodup {α : Type}
    (xs : List α) (target : α) (delta : Nat) (f g : α → Nat)
    (hNodup : xs.Nodup)
    (hAt : g target ≤ f target + delta)
    (hOther : ∀ x ∈ xs, x ≠ target → g x = f x) :
    (xs.map g).sum ≤ (xs.map f).sum + delta := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rcases List.nodup_cons.mp hNodup with ⟨hxNotMem, hRestNodup⟩
    simp only [List.map_cons, List.sum_cons]
    by_cases hEq : x = target
    · subst hEq
      rw [sum_map_eq_of_eq rest g f fun y hy => hOther y (by simp [hy]) fun h => hxNotMem (h ▸ hy)]
      omega
    · rw [hOther x (by simp) hEq]
      have hRest := ih hRestNodup fun y hy hne => hOther y (by simp [hy]) hne; omega

theorem sum_map_sub_at_nodup {α : Type} [BEq α] [LawfulBEq α]
    (xs : List α) (target : α) (delta : Nat) (f g : α → Nat)
    (hNodup : xs.Nodup) (hMem : target ∈ xs)
    (hAt : g target + delta = f target)
    (hOther : ∀ x ∈ xs, x ≠ target → g x = f x) :
    (xs.map g).sum + delta = (xs.map f).sum := by
  have hNotEr : target ∉ xs.erase target := not_mem_erase_of_nodup hNodup
  have hErEq := sum_map_eq_of_eq (xs.erase target) g f fun y hy =>
    hOther y (List.mem_of_mem_erase hy) fun h => hNotEr (h ▸ hy)
  rw [sum_map_erase_nodup xs target g hNodup hMem, sum_map_erase_nodup xs target f hNodup hMem, hErEq]
  omega

/-- Sum of individual floored redemptions over shares summing to `≤ totSh` never exceeds `nav`. -/
theorem redemptionOf_sum_le_nav (shs : List Nat) (totSh nav : Nat)
    (hTot : 0 < totSh) (hSum : shs.sum ≤ totSh) :
    (shs.map (fun sh => redemptionOf sh totSh nav)).sum ≤ nav := by
  have hL := proRata_sum_le_pool shs nav totSh hTot (by rw [listSum_eq_sum]; exact hSum)
  simpa [listSum_eq_sum, redemptionOf, mulDivNat] using hL

/-! ### 3. Parametric `Chain` `Nodup` Receipt-Pool Bounding Toolkit -/

/-- **Parametric `Nodup` Receipt-Pool Boundedness Invariant (`ReceiptPoolBounded`)**:
    1. Every live receipt for `poolKey` with `0 < receiptShares r` implies `c.accts poolKey = some pAcct`
       satisfying `isPoolOrClosed pAcct` (pass `isPool` when pools cannot be closed).
    2. Whenever `c.accts poolKey = some pAcct` satisfies `isPool pAcct`, for every `Nodup` list
       `rKeys` of live receipts for `poolKey`, `(rKeys.map (fun k => receiptShares (c.acctOrEmpty k))).sum ≤ poolTotalShares pAcct`. -/
def ReceiptPoolBounded
    (isPool : ChainAcct → Prop)
    (isPoolOrClosed : ChainAcct → Prop)
    (poolTotalShares : ChainAcct → Nat)
    (isReceipt : Pubkey → ChainAcct → Prop)
    (receiptShares : ChainAcct → Nat)
    (poolKey : Pubkey) (c : Chain) : Prop :=
  (∀ rKey rAcct,
    c.accts rKey = some rAcct →
    isReceipt poolKey rAcct →
    0 < receiptShares rAcct →
    ∃ pAcct, c.accts poolKey = some pAcct ∧ isPoolOrClosed pAcct) ∧
  (∀ (rKeys : List Pubkey) (pAcct : ChainAcct),
    rKeys.Nodup →
    c.accts poolKey = some pAcct →
    isPool pAcct →
    (∀ rKey ∈ rKeys, ∃ rAcct, c.accts rKey = some rAcct ∧ isReceipt poolKey rAcct) →
    (rKeys.map (fun k => receiptShares (c.acctOrEmpty k))).sum ≤ poolTotalShares pAcct)

/-- Universal `ReceiptPoolBounded` across every `poolKey : Pubkey` on `Chain` `c`. -/
def AllReceiptPoolsBounded
    (isPool isPoolOrClosed : ChainAcct → Prop) (poolTotalShares : ChainAcct → Nat)
    (isReceipt : Pubkey → ChainAcct → Prop) (receiptShares : ChainAcct → Nat) (c : Chain) : Prop :=
  ∀ poolKey : Pubkey,
    ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c

section ReceiptPool

variable {isPool isPoolOrClosed : ChainAcct → Prop}
variable {poolTotalShares : ChainAcct → Nat}
variable {isReceipt : Pubkey → ChainAcct → Prop}
variable {receiptShares : ChainAcct → Nat}

private theorem sum_receipts_eq_of_same {poolKey : Pubkey} {c1 c2 : Chain} {ks : List Pubkey}
    (hAll : ∀ k ∈ ks, ∃ r2, c2.accts k = some r2 ∧ isReceipt poolKey r2)
    (hSame : ∀ k ∈ ks, ∀ r2, c2.accts k = some r2 → isReceipt poolKey r2 → c1.accts k = some r2) :
    (ks.map (fun k => receiptShares (c2.acctOrEmpty k))).sum =
      (ks.map (fun k => receiptShares (c1.acctOrEmpty k))).sum ∧
    (∀ k ∈ ks, ∃ r1, c1.accts k = some r1 ∧ isReceipt poolKey r1) :=
  ⟨sum_map_eq_of_eq ks _ _ fun k hk => by
     obtain ⟨r2, hr2, hRec⟩ := hAll k hk
     simp [Chain.acctOrEmpty, hr2, hSame k hk r2 hr2 hRec],
   fun k hk => by
     obtain ⟨r2, hr2, hRec⟩ := hAll k hk
     exact ⟨r2, hSame k hk r2 hr2 hRec, hRec⟩⟩

/-- Base case: a `Chain` with no live receipts for `poolKey` satisfies `ReceiptPoolBounded`. -/
theorem receiptPoolBounded_of_no_receipts {poolKey : Pubkey} {c : Chain}
    (hNone : ∀ rKey rAcct, c.accts rKey = some rAcct → ¬ isReceipt poolKey rAcct) :
    ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c := by
  refine ⟨fun rKey rAcct hGet hRec _ => absurd hRec (hNone rKey rAcct hGet), ?_⟩
  intro rKeys _ _ _ _ hAll
  cases rKeys with
  | nil => simp
  | cons k _ =>
    obtain ⟨rAcct, hGet, hRec⟩ := hAll k (by simp)
    exact absurd hRec (hNone k rAcct hGet)

/-- **Single-Receipt Corollary (`receiptPoolBounded_implies_single_le_total`)**:
    Any live receipt `rAcct` for live pool `pAcct` satisfies `receiptShares rAcct ≤ poolTotalShares pAcct`,
    and hence `0 < receiptShares rAcct → 0 < poolTotalShares pAcct`. -/
theorem receiptPoolBounded_implies_single_le_total
    {poolKey rKey : Pubkey} {c : Chain} {pAcct rAcct : ChainAcct}
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c)
    (hPool : c.accts poolKey = some pAcct) (hLiveP : isPool pAcct)
    (hRec : c.accts rKey = some rAcct) (hLiveR : isReceipt poolKey rAcct) :
    receiptShares rAcct ≤ poolTotalShares pAcct ∧
    (0 < receiptShares rAcct → 0 < poolTotalShares pAcct) := by
  have hSingle := hBnd.2 [rKey] pAcct (by simp) hPool hLiveP fun k hk => by
    rw [List.mem_singleton.mp hk]; exact ⟨rAcct, hRec, hLiveR⟩
  have hLe : receiptShares rAcct ≤ poolTotalShares pAcct := by
    simpa [Chain.acctOrEmpty, hRec] using hSingle
  exact ⟨hLe, fun hPos => Nat.lt_of_lt_of_le hPos hLe⟩

/-- **1-Call Preservation: Untouched (`receiptPoolBounded_of_untouched`)**:
    Preserved whenever `poolKey` is unchanged and all live receipts in `c2` existed identically in `c1`. -/
theorem receiptPoolBounded_of_untouched {poolKey : Pubkey} {c1 c2 : Chain}
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c1)
    (hPoolSame : c2.accts poolKey = c1.accts poolKey)
    (hRecSame : ∀ rKey r2, c2.accts rKey = some r2 → isReceipt poolKey r2 → c1.accts rKey = some r2) :
    ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c2 := by
  constructor
  · intro rKey r2 hr2 hRec hPos
    obtain ⟨pAcct, hp1, hClosed⟩ := hBnd.1 rKey r2 (hRecSame rKey r2 hr2 hRec) hRec hPos
    exact ⟨pAcct, hPoolSame.trans hp1, hClosed⟩
  · intro rKeys pAcct hNodup hp2 hLiveP hAll
    have ⟨hSumEq, hAll1⟩ := sum_receipts_eq_of_same (receiptShares := receiptShares)
      hAll fun k _ => hRecSame k
    rw [hSumEq]
    exact hBnd.2 rKeys pAcct hNodup (hPoolSame.symm.trans hp2) hLiveP hAll1

/-- **1-Call Preservation: Monotone Pool Shares (`receiptPoolBounded_of_pool_shares_mono`)**:
    Preserved when receipts are unchanged, `isPoolOrClosed` is preserved, and `poolTotalShares`
    is non-decreasing (covers yield/donations, fee updates, dead shares, and pool closing). -/
theorem receiptPoolBounded_of_pool_shares_mono {poolKey : Pubkey} {c1 c2 : Chain}
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c1)
    (hRecSame : ∀ rKey r2, c2.accts rKey = some r2 → isReceipt poolKey r2 → c1.accts rKey = some r2)
    (hPoolMono : ∀ p2, c2.accts poolKey = some p2 → isPool p2 →
      ∃ p1, c1.accts poolKey = some p1 ∧ isPool p1 ∧ poolTotalShares p1 ≤ poolTotalShares p2)
    (hPoolClosedPres : ∀ p1, c1.accts poolKey = some p1 → isPoolOrClosed p1 →
      ∃ p2, c2.accts poolKey = some p2 ∧ isPoolOrClosed p2) :
    ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c2 := by
  constructor
  · intro rKey r2 hr2 hRec hPos
    obtain ⟨p1, hp1, hClosed1⟩ := hBnd.1 rKey r2 (hRecSame rKey r2 hr2 hRec) hRec hPos
    exact hPoolClosedPres p1 hp1 hClosed1
  · intro rKeys p2 hNodup hp2 hLiveP2 hAll
    obtain ⟨p1, hp1, hLiveP1, hTotLe⟩ := hPoolMono p2 hp2 hLiveP2
    have ⟨hSumEq, hAll1⟩ := sum_receipts_eq_of_same (receiptShares := receiptShares)
      hAll fun k _ => hRecSame k
    rw [hSumEq]
    exact Nat.le_trans (hBnd.2 rKeys p1 hNodup hp1 hLiveP1 hAll1) hTotLe

/-- **1-Call Preservation: Mint / Top-Up / Brand-New Receipt Init (`receiptPoolBounded_of_mint`)**:
    Handles BOTH existing receipt top-up (`Or.inl`) and brand-new receipt initialization (`Or.inr`)
    when `poolTotalShares pPre + delta ≤ poolTotalShares pPost` and all other receipts are unchanged. -/
theorem receiptPoolBounded_of_mint
    {poolKey targetKey : Pubkey} {c1 c2 : Chain} {pPre pPost rPost : ChainAcct} {delta : Nat}
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c1)
    (hPoolPre : c1.accts poolKey = some pPre) (hPoolPreLive : isPool pPre)
    (hPoolPost : c2.accts poolKey = some pPost) (hPoolPostClosed : isPoolOrClosed pPost)
    (hPoolDelta : poolTotalShares pPre + delta ≤ poolTotalShares pPost)
    (hRecPost : c2.accts targetKey = some rPost)
    (hTarget :
      (∃ rPre, c1.accts targetKey = some rPre ∧ isReceipt poolKey rPre ∧
        receiptShares rPost ≤ receiptShares rPre + delta) ∨
      receiptShares rPost ≤ delta)
    (hOtherRecSame : ∀ rKey r2, rKey ≠ targetKey →
      c2.accts rKey = some r2 → isReceipt poolKey r2 → c1.accts rKey = some r2) :
    ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c2 := by
  refine ⟨fun _ _ _ _ _ => ⟨pPost, hPoolPost, hPoolPostClosed⟩, ?_⟩
  intro rKeys p2 hNodup hp2 _ hAll
  rw [hPoolPost] at hp2; cases hp2
  by_cases hMem : targetKey ∈ rKeys
  · rcases hTarget with ⟨rPre, hrPre, hLivePre, hTargetLe⟩ | hNewLe
    · have hPreLe := hBnd.2 rKeys pPre hNodup hPoolPre hPoolPreLive fun k hk => by
        by_cases hEq : k = targetKey
        · subst hEq; exact ⟨rPre, hrPre, hLivePre⟩
        · obtain ⟨r2, hr2, hRec⟩ := hAll k hk
          exact ⟨r2, hOtherRecSame k r2 hEq hr2 hRec, hRec⟩
      have hAddLe := sum_map_add_at_nodup rKeys targetKey delta
        (fun k => receiptShares (c1.acctOrEmpty k)) (fun k => receiptShares (c2.acctOrEmpty k))
        hNodup (by simpa [Chain.acctOrEmpty, hRecPost, hrPre] using hTargetLe) fun k hk hNe => by
          obtain ⟨r2, hr2, hRec⟩ := hAll k hk
          simp [Chain.acctOrEmpty, hr2, hOtherRecSame k r2 hNe hr2 hRec]
      omega
    · have hNotEr : targetKey ∉ rKeys.erase targetKey := not_mem_erase_of_nodup hNodup
      have ⟨hErEq, hErAll1⟩ := sum_receipts_eq_of_same (ks := rKeys.erase targetKey)
        (receiptShares := receiptShares)
        (fun k hk => hAll k (List.mem_of_mem_erase hk))
        (fun k hk r2 => hOtherRecSame k r2 (fun h => hNotEr (h ▸ hk)))
      have hPreLe := hBnd.2 (rKeys.erase targetKey) pPre (hNodup.erase targetKey) hPoolPre hPoolPreLive hErAll1
      have hSplit := sum_map_erase_nodup rKeys targetKey (fun k => receiptShares (c2.acctOrEmpty k)) hNodup hMem
      have hAtPost : receiptShares (c2.acctOrEmpty targetKey) = receiptShares rPost := by
        simp [Chain.acctOrEmpty, hRecPost]
      rw [hSplit, hAtPost, hErEq]; omega
  · have ⟨hSumEq, hAll1⟩ := sum_receipts_eq_of_same (receiptShares := receiptShares)
      hAll fun k hk r2 => hOtherRecSame k r2 (fun h => hMem (h ▸ hk))
    have hPreLe := hBnd.2 rKeys pPre hNodup hPoolPre hPoolPreLive hAll1
    rw [hSumEq]; omega

/-- **1-Call Preservation: Burn / Redeem (`receiptPoolBounded_of_burn`)**:
    Handles both partial/full burn (`receiptShares rPost + delta ≤ receiptShares rPre`) and
    burn-and-close when `poolTotalShares pPre - delta ≤ poolTotalShares pPost` and all other
    receipts are unchanged. -/
theorem receiptPoolBounded_of_burn
    {poolKey targetKey : Pubkey} {c1 c2 : Chain} {pPre pPost rPre : ChainAcct} {delta : Nat}
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c1)
    (hPoolPre : c1.accts poolKey = some pPre) (hPoolPreLive : isPool pPre)
    (hPoolPost : c2.accts poolKey = some pPost) (hPoolPostClosed : isPoolOrClosed pPost)
    (hRecPre : c1.accts targetKey = some rPre) (hRecPreLive : isReceipt poolKey rPre)
    (hBurnLe : delta ≤ receiptShares rPre)
    (hPoolPostTot : poolTotalShares pPre - delta ≤ poolTotalShares pPost)
    (hRecPost : ∀ rPost, c2.accts targetKey = some rPost → isReceipt poolKey rPost →
      receiptShares rPost + delta ≤ receiptShares rPre)
    (hOtherRecSame : ∀ rKey r2, rKey ≠ targetKey →
      c2.accts rKey = some r2 → isReceipt poolKey r2 → c1.accts rKey = some r2) :
    ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c2 := by
  refine ⟨fun _ _ _ _ _ => ⟨pPost, hPoolPost, hPoolPostClosed⟩, ?_⟩
  intro rKeys p2 hNodup hp2 _ hAll
  rw [hPoolPost] at hp2; cases hp2
  by_cases hMem : targetKey ∈ rKeys
  · obtain ⟨rPost, hrPost, hLivePost⟩ := hAll targetKey hMem
    have hDec := hRecPost rPost hrPost hLivePost
    have hNotEr : targetKey ∉ rKeys.erase targetKey := not_mem_erase_of_nodup hNodup
    have ⟨hErEq, _⟩ := sum_receipts_eq_of_same (ks := rKeys.erase targetKey)
      (receiptShares := receiptShares)
      (fun k hk => hAll k (List.mem_of_mem_erase hk))
      (fun k hk r2 => hOtherRecSame k r2 (fun h => hNotEr (h ▸ hk)))
    have hPreLe := hBnd.2 rKeys pPre hNodup hPoolPre hPoolPreLive fun k hk => by
      by_cases hEq : k = targetKey
      · subst hEq; exact ⟨rPre, hRecPre, hRecPreLive⟩
      · obtain ⟨r2, hr2, hRec⟩ := hAll k hk
        exact ⟨r2, hOtherRecSame k r2 hEq hr2 hRec, hRec⟩
    have hPreSplit := sum_map_erase_nodup rKeys targetKey (fun k => receiptShares (c1.acctOrEmpty k)) hNodup hMem
    have hPostSplit := sum_map_erase_nodup rKeys targetKey (fun k => receiptShares (c2.acctOrEmpty k)) hNodup hMem
    have hAtPre : receiptShares (c1.acctOrEmpty targetKey) = receiptShares rPre := by simp [Chain.acctOrEmpty, hRecPre]
    have hAtPost : receiptShares (c2.acctOrEmpty targetKey) = receiptShares rPost := by simp [Chain.acctOrEmpty, hrPost]
    rw [hPreSplit, hAtPre] at hPreLe
    rw [hPostSplit, hAtPost, hErEq]; omega
  · have ⟨hSumEq, hAll1⟩ := sum_receipts_eq_of_same (receiptShares := receiptShares)
      hAll fun k hk r2 => hOtherRecSame k r2 (fun h => hMem (h ▸ hk))
    have hPreLe := hBnd.2 (targetKey :: rKeys) pPre (List.nodup_cons.mpr ⟨hMem, hNodup⟩)
      hPoolPre hPoolPreLive fun k hk =>
        (List.mem_cons.mp hk).elim (fun h => h ▸ ⟨rPre, hRecPre, hRecPreLive⟩) (hAll1 k)
    simp only [List.map_cons, List.sum_cons] at hPreLe
    have hAtPre : receiptShares (c1.acctOrEmpty targetKey) = receiptShares rPre := by simp [Chain.acctOrEmpty, hRecPre]
    rw [hAtPre] at hPreLe
    rw [hSumEq]; omega

/-- **1-Call Preservation: Close Zero-Share Receipt (`receiptPoolBounded_of_close_zero_receipt`)**:
    Preserved when a (zero-share) receipt `targetKey` transitions to a closed/non-receipt account
    while `poolKey` and all other receipts are unchanged. -/
theorem receiptPoolBounded_of_close_zero_receipt {poolKey targetKey : Pubkey} {c1 c2 : Chain}
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c1)
    (hPoolSame : c2.accts poolKey = c1.accts poolKey)
    (hNotRecPost : ∀ r2, c2.accts targetKey = some r2 → ¬ isReceipt poolKey r2)
    (hOtherRecSame : ∀ rKey r2, rKey ≠ targetKey →
      c2.accts rKey = some r2 → isReceipt poolKey r2 → c1.accts rKey = some r2) :
    ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c2 :=
  receiptPoolBounded_of_untouched hBnd hPoolSame fun rKey r2 hr2 hRec =>
    hOtherRecSame rKey r2 (fun hEq => hNotRecPost r2 (hEq ▸ hr2) hRec) hr2 hRec

/-- **1-Call Preservation: Brand-New Pool Init (`receiptPoolBounded_of_init_pool`)**:
    When `poolKey` was not `isPoolOrClosed` in `c1` and is initialized in `c2`, Clause 1 forces
    every pre-existing live receipt for `poolKey` to have `0` shares, preserving the bound. -/
theorem receiptPoolBounded_of_init_pool {poolKey : Pubkey} {c1 c2 : Chain} {pPost : ChainAcct}
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c1)
    (hPreNotPool : ∀ p1, c1.accts poolKey = some p1 → ¬ isPoolOrClosed p1)
    (hPoolPost : c2.accts poolKey = some pPost) (hPoolPostClosed : isPoolOrClosed pPost)
    (hRecSame : ∀ rKey r2, c2.accts rKey = some r2 → isReceipt poolKey r2 → c1.accts rKey = some r2) :
    ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c2 := by
  refine ⟨fun _ _ _ _ _ => ⟨pPost, hPoolPost, hPoolPostClosed⟩, ?_⟩
  intro rKeys p2 _ _ _ hAll
  rw [sum_map_eq_zero_of_zero rKeys _ fun k hk => by
    obtain ⟨r2, hr2, hRec⟩ := hAll k hk
    have hZero : receiptShares r2 = 0 := by
      rcases Nat.eq_zero_or_pos (receiptShares r2) with h0 | hPos
      · exact h0
      · obtain ⟨p1, hp1, hCl⟩ := hBnd.1 k r2 (hRecSame k r2 hr2 hRec) hRec hPos
        exact absurd hCl (hPreNotPool p1 hp1)
    simp [Chain.acctOrEmpty, hr2, hZero]]
  exact Nat.zero_le _

/-! ### 4. Global Share-Pool Solvency Bridge -/

/-- **Global Share-Pool Solvency (`receiptPoolBounded_proRata_solvency`)**:
    For any live pool `pAcct` (`0 < poolTotalShares pAcct`) and any `Nodup` list of live receipts,
    the sum of individual floored redemptions NEVER exceeds `nav`. -/
theorem receiptPoolBounded_proRata_solvency
    {poolKey : Pubkey} {c : Chain} {pAcct : ChainAcct}
    (rKeys : List Pubkey) (nav : Nat)
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c)
    (hNodup : rKeys.Nodup)
    (hPool : c.accts poolKey = some pAcct) (hLiveP : isPool pAcct)
    (hTotPos : 0 < poolTotalShares pAcct)
    (hAll : ∀ rKey ∈ rKeys, ∃ rAcct, c.accts rKey = some rAcct ∧ isReceipt poolKey rAcct) :
    (rKeys.map (fun k =>
      redemptionOf (receiptShares (c.acctOrEmpty k)) (poolTotalShares pAcct) nav)).sum ≤ nav := by
  have hRed := redemptionOf_sum_le_nav
    (rKeys.map (fun k => receiptShares (c.acctOrEmpty k)))
    (poolTotalShares pAcct) nav hTotPos (hBnd.2 rKeys pAcct hNodup hPool hLiveP hAll)
  simpa [List.map_map, Function.comp_def] using hRed

/-- Single-receipt solvency corollary: any live receipt's floored redemption is `≤ nav`. -/
theorem receiptPoolBounded_single_redemption_le_nav
    {poolKey rKey : Pubkey} {c : Chain} {pAcct rAcct : ChainAcct} (nav : Nat)
    (hBnd : ReceiptPoolBounded isPool isPoolOrClosed poolTotalShares isReceipt receiptShares poolKey c)
    (hPool : c.accts poolKey = some pAcct) (hLiveP : isPool pAcct)
    (hTotPos : 0 < poolTotalShares pAcct)
    (hRec : c.accts rKey = some rAcct) (hLiveR : isReceipt poolKey rAcct) :
    redemptionOf (receiptShares rAcct) (poolTotalShares pAcct) nav ≤ nav :=
  redemptionOf_le_nav (receiptShares rAcct) (poolTotalShares pAcct) nav hTotPos
    (receiptPoolBounded_implies_single_le_total hBnd hPool hLiveP hRec hLiveR).1

end ReceiptPool

end LeanSVM.Verify.SharePool

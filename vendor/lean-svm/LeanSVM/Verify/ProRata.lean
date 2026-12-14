/-
  LeanSVM.Verify.ProRata
  Generic fixed-point, pro-rata pool distribution, ADL proportionality, share-pool
  anti-inflation, and bounded-step liveness lemmas (reusable across DeFi vaults,
  perpetuals, lending markets, and reward auctions).

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.Memory

namespace LeanSVM.Verify

/-! ### 1. Fixed-Point `mulDiv` / `mulDivCeil` Rounding & Monotonicity -/

/-- Exact floor ratio `⌊a * b / d⌋`. -/
def mulDivNat (a b d : Nat) : Nat := (a * b) / d

/-- Exact ceil ratio `⌈a * b / d⌉` (for `d > 0`). -/
def mulDivCeilNat (a b d : Nat) : Nat := (a * b + (d - 1)) / d

theorem mulDivNat_mul_le (a b d : Nat) :
    mulDivNat a b d * d ≤ a * b :=
  Nat.div_mul_le_self (a * b) d

theorem mulDivNat_le_of_mul_le {a b d k : Nat} (_hd : 0 < d) (h : a * b ≤ k * d) :
    mulDivNat a b d ≤ k := by
  unfold mulDivNat
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm d k]; exact h)

theorem mulDivNat_mono_left {a1 a2 b d : Nat} (h : a1 ≤ a2) :
    mulDivNat a1 b d ≤ mulDivNat a2 b d :=
  Nat.div_le_div_right (Nat.mul_le_mul_right b h)

theorem mulDivNat_mono_right {a b1 b2 d : Nat} (h : b1 ≤ b2) :
    mulDivNat a b1 d ≤ mulDivNat a b2 d :=
  Nat.div_le_div_right (Nat.mul_le_mul_left a h)

theorem mulDivNat_le_ceil (a b d : Nat) :
    mulDivNat a b d ≤ mulDivCeilNat a b d :=
  Nat.div_le_div_right (Nat.le_add_right _ _)

theorem mulDivCeilNat_mul_ge (a b d : Nat) (hd : 0 < d) :
    a * b ≤ mulDivCeilNat a b d * d := by
  unfold mulDivCeilNat
  have hMod : (a * b + (d - 1)) % d < d := Nat.mod_lt _ hd
  have hDiv := Nat.div_add_mod (a * b + (d - 1)) d
  have hComm : d * ((a * b + (d - 1)) / d) = ((a * b + (d - 1)) / d) * d := Nat.mul_comm _ _
  omega

/-- Floor-then-floor round-trip never exceeds original principal:
    `⌊⌊a * b / d⌋ * d / b⌋ ≤ a`. -/
theorem mulDivNat_roundtrip_le (a b d : Nat) (hb : 0 < b) (_hd : 0 < d) :
    mulDivNat (mulDivNat a b d) d b ≤ a := by
  apply mulDivNat_le_of_mul_le hb
  exact mulDivNat_mul_le a b d

/-! ### 2. Pro-Rata Pool Distribution (Order-Independence & Issue #122 Non-Dilution) -/

/-- Exact pro-rata claim `⌊p * R / T⌋` depends solely on `(p, R, T)` (order-independent). -/
theorem proRata_payout_le_pool (p R T : Nat) (hp : p ≤ T) (hT : 0 < T) :
    mulDivNat p R T ≤ R := by
  apply mulDivNat_le_of_mul_le hT
  calc p * R ≤ T * R := Nat.mul_le_mul_right R hp
    _ = R * T := Nat.mul_comm T R

/-- **Non-Dilutive Pro-Rata Step (Issue #122 class)**:
    When a claimant with weight `p ≤ T` withdraws their floored share `q = ⌊p * R / T⌋`,
    the remaining pool `R' = R - q` and remaining total `T' = T - p` preserve (and weakly
    improve!) the per-unit ratio: `R * T' ≤ R' * T`.
    Consequently, early claimers can NEVER dilute later claimers! -/
theorem proRata_non_dilutive_step (p R T : Nat) (hp : p ≤ T) (hT : 0 < T) :
    let q := mulDivNat p R T
    q ≤ R ∧ R * (T - p) ≤ (R - q) * T := by
  have hqLe : mulDivNat p R T ≤ R := proRata_payout_le_pool p R T hp hT
  have hMul : mulDivNat p R T * T ≤ p * R := mulDivNat_mul_le p R T
  refine ⟨hqLe, ?_⟩
  have h1 : R * (T - p) + p * R = R * T := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm p R]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left R hp)
  have h2 : (R - mulDivNat p R T) * T + mulDivNat p R T * T = R * T := by
    rw [Nat.mul_sub_right_distrib]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_right T hqLe)
  omega

/-- **Corollary (Later Claimer Monotonicity)**:
    After an early claimant takes `q = ⌊p * R / T⌋` (`p < T`), any remaining claimant `p2`
    receives at least their original pro-rata share: `⌊p2 * R / T⌋ ≤ ⌊p2 * (R - q) / (T - p)⌋`. -/
theorem proRata_later_claimer_non_decreasing (p p2 R T : Nat) (hp : p < T) :
    let q := mulDivNat p R T
    mulDivNat p2 R T ≤ mulDivNat p2 (R - q) (T - p) := by
  have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  have hT' : 0 < T - p := Nat.sub_pos_of_lt hp
  have ⟨_, hRatio⟩ := proRata_non_dilutive_step p R T (Nat.le_of_lt hp) hT
  unfold mulDivNat
  have hStep1 : (p2 * R / T) * T ≤ p2 * R := Nat.div_mul_le_self (p2 * R) T
  have hCross : (p2 * R / T) * (T - p) * T ≤ p2 * (R - mulDivNat p R T) * T := by
    calc (p2 * R / T) * (T - p) * T
        = ((p2 * R / T) * T) * (T - p) := by rw [Nat.mul_right_comm]
      _ ≤ (p2 * R) * (T - p) := Nat.mul_le_mul_right (T - p) hStep1
      _ = p2 * (R * (T - p)) := Nat.mul_assoc p2 R (T - p)
      _ ≤ p2 * ((R - mulDivNat p R T) * T) := Nat.mul_le_mul_left p2 hRatio
      _ = p2 * (R - mulDivNat p R T) * T := (Nat.mul_assoc p2 _ T).symm
  have hCancel : (p2 * R / T) * (T - p) ≤ p2 * (R - mulDivNat p R T) :=
    Nat.le_of_mul_le_mul_right hCross hT
  exact Nat.le_div_iff_mul_le hT' |>.mpr hCancel

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- **Global Pool Solvency (`proRata_sum_le_pool`)**:
    For ANY list of claimants `ps` with `∑ p_i ≤ T`, the sum of individual floored pro-rata
    payouts `∑ ⌊p_i * R / T⌋` NEVER exceeds the pool `R`! -/
theorem proRata_sum_le_pool (ps : List Nat) (R T : Nat) (hT : 0 < T)
    (hSum : listSum ps ≤ T) :
    listSum (ps.map (fun p => mulDivNat p R T)) ≤ R := by
  suffices h : listSum (ps.map (fun p => mulDivNat p R T)) * T ≤ listSum ps * R by
    have hBound : listSum ps * R ≤ R * T := by
      calc listSum ps * R ≤ T * R := Nat.mul_le_mul_right R hSum
        _ = R * T := Nat.mul_comm T R
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h hBound) hT
  clear hSum
  induction ps with
  | nil => simp [listSum]
  | cons p rest ih =>
    simp only [List.map_cons, listSum, Nat.add_mul]
    exact Nat.add_le_add (mulDivNat_mul_le p R T) ih

/-- **Pro-Rata ADL Sum Bound (`proRata_adl_sum_le_shortfall`)**:
    When a bankruptcy shortfall `shortfall` lowers an ADL index from `adlOld` to `adlNew`
    across opposite-side effective OI `totalOi` (with `(adlOld - adlNew) * totalOi ≤ shortfall * adlOld`),
    every individual opposite-side leg `q_i` loses the exact same proportional fraction
    `(adlOld - adlNew) / adlOld`, and the sum of floored per-leg reductions is `≤ shortfall`! -/
theorem proRata_adl_sum_le_shortfall
    (legQtys : List Nat) (adlOld adlNew shortfall : Nat)
    (hAdlPos : 0 < adlOld) (_hAdlLe : adlNew ≤ adlOld)
    (hGlobal : (adlOld - adlNew) * listSum legQtys ≤ shortfall * adlOld) :
    listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlNew) adlOld)) ≤ shortfall := by
  suffices h : listSum (legQtys.map (fun q => mulDivNat q (adlOld - adlNew) adlOld)) * adlOld ≤
      listSum legQtys * (adlOld - adlNew) by
    have hComm : listSum legQtys * (adlOld - adlNew) = (adlOld - adlNew) * listSum legQtys :=
      Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h (hComm ▸ hGlobal)) hAdlPos
  clear hGlobal
  induction legQtys with
  | nil => simp [listSum]
  | cons q rest ih =>
    simp only [List.map_cons, listSum, Nat.add_mul]
    exact Nat.add_le_add (mulDivNat_mul_le q (adlOld - adlNew) adlOld) ih

theorem foldl_add_sum (l : List Nat) (acc : Nat) :
    l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + a), ih a]
    omega

theorem div_add_div_le (a b den : Nat) (hden : 0 < den) :
    a / den + b / den ≤ (a + b) / den := by
  have h1 : a / den * den ≤ a := Nat.div_mul_le_self a den
  have h2 : b / den * den ≤ b := Nat.div_mul_le_self b den
  have h3 : (a / den + b / den) * den = a / den * den + b / den * den := by
    rw [Nat.add_mul]
  have h4 : (a / den + b / den) * den ≤ a + b := by
    rw [h3]
    exact Nat.add_le_add h1 h2
  apply Nat.le_div_iff_mul_le hden |>.mpr
  exact h4

/-- Sum of `foldl` floored pro-rata claims never exceeds the floored aggregate ratio. -/
theorem proRata_haircut_sum_le_pool (claims : List Nat) (num den : Nat)
    (hDen : 0 < den) :
    (claims.map (fun p => (p * num) / den)).foldl (· + ·) 0 ≤
    ((claims.foldl (· + ·) 0) * num) / den := by
  induction claims with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_sum (ps.map (fun p => (p * num) / den)) (p * num / den)]
    rw [foldl_add_sum ps p]
    have h1 : (ps.map (fun p => (p * num) / den)).foldl (· + ·) 0 ≤
        ((ps.foldl (· + ·) 0) * num) / den := ih
    have h2 : (p * num) / den + ((ps.foldl (· + ·) 0) * num) / den ≤
        ((p + ps.foldl (· + ·) 0) * num) / den := by
      rw [Nat.add_mul]
      exact div_add_div_le (p * num) ((ps.foldl (· + ·) 0) * num) den hDen
    have h3 : (p * num) / den + (ps.map (fun p => (p * num) / den)).foldl (· + ·) 0 ≤
        (p * num) / den + ((ps.foldl (· + ·) 0) * num) / den :=
      Nat.add_le_add_left h1 _
    exact Nat.le_trans h3 h2

/-- When `totalPosPnl ≤ pool`, pro-rata haircut pays out the exact claim `p`. -/
theorem proRata_exact_payout_when_pool_ge_total (p totalPosPnl pool : Nat)
    (hTotPos : 0 < totalPosPnl) (hPoolGe : totalPosPnl ≤ pool) :
    (p * min pool totalPosPnl) / totalPosPnl = p := by
  rw [Nat.min_eq_right hPoolGe]
  exact Nat.mul_div_cancel p hTotPos

private theorem singleLegClose_key_ineq (oi rawLeg rawSide : Nat)
    (hLegPos : 0 < rawLeg) (hLegLe : rawLeg ≤ rawSide)
    (hOiLe : oi ≤ rawSide) (hCase : rawSide < oi + rawLeg) :
    (oi + rawLeg - rawSide) * rawSide ≤ rawLeg * oi := by
  let _ := hLegPos
  let _ := hCase
  have h2 : rawLeg * rawSide = rawLeg * oi + rawLeg * (rawSide - oi) := by
    have e := Nat.mul_add rawLeg oi (rawSide - oi)
    rwa [Nat.add_comm oi (rawSide - oi), Nat.sub_add_cancel hOiLe] at e
  have h3 : rawSide * rawSide = oi * rawSide + (rawSide - oi) * rawSide := by
    have e := Nat.add_mul oi (rawSide - oi) rawSide
    rwa [Nat.add_comm oi (rawSide - oi), Nat.sub_add_cancel hOiLe] at e
  have h4 : rawLeg * (rawSide - oi) ≤ rawSide * (rawSide - oi) :=
    Nat.mul_le_mul_right (rawSide - oi) hLegLe
  have h5 : (oi + rawLeg) * rawSide ≤ rawLeg * oi + rawSide * rawSide := by
    rw [Nat.add_mul, h2, h3, Nat.mul_comm (rawSide - oi) rawSide]
    omega
  have h7 : (oi + rawLeg - rawSide) * rawSide = (oi + rawLeg) * rawSide - rawSide * rawSide := by
    rw [Nat.sub_mul, Nat.mul_comm rawSide rawSide]
  have h8 : (oi + rawLeg) * rawSide - rawSide * rawSide
      ≤ rawLeg * oi + rawSide * rawSide - rawSide * rawSide :=
    Nat.sub_le_sub_right h5 _
  rw [Nat.add_sub_cancel] at h8
  rw [h7]
  exact h8

/-- Single-leg pro-rata OI reduction preserves `oi ≤ rawSide`. -/
theorem singleLegClose_oi_le_raw (oi rawLeg rawSide : Nat)
    (hLegPos : 0 < rawLeg) (hLegLe : rawLeg ≤ rawSide) (hOiLe : oi ≤ rawSide) :
    oi - (rawLeg * oi) / rawSide ≤ rawSide - rawLeg := by
  by_cases hCase : oi + rawLeg ≤ rawSide
  · have hdiv : rawLeg * oi / rawSide ≤ rawLeg := by
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm rawLeg oi]
      exact Nat.mul_le_mul_right rawLeg hOiLe
    have h1 : oi - rawLeg * oi / rawSide ≤ oi := Nat.sub_le _ _
    have h2 : oi ≤ rawSide - rawLeg := by omega
    exact Nat.le_trans h1 h2
  · have hpos : 0 < rawSide := Nat.lt_of_lt_of_le hLegPos hLegLe
    have hkey := singleLegClose_key_ineq oi rawLeg rawSide hLegPos hLegLe hOiLe (Nat.lt_of_not_ge hCase)
    have hdiv : oi + rawLeg - rawSide ≤ rawLeg * oi / rawSide :=
      (Nat.le_div_iff_mul_le hpos).mpr hkey
    have hsub : oi - (rawLeg * oi / rawSide) ≤ oi - (oi + rawLeg - rawSide) :=
      Nat.sub_le_sub_left hdiv oi
    have hgoal : oi - (oi + rawLeg - rawSide) = rawSide - rawLeg := by omega
    rw [hgoal] at hsub
    exact hsub

/-- Single-leg pro-rata close preserves (and weakly increases) the rational ADL ratio `oi / rawSide`. -/
theorem singleLegClose_adl_nondecreasing (oi rawLeg rawSide : Nat)
    (hLegLe : rawLeg ≤ rawSide) (hOiLe : oi ≤ rawSide) :
    oi * (rawSide - rawLeg) ≤ (oi - (rawLeg * oi) / rawSide) * rawSide := by
  let _ := hOiLe
  have h1 : oi * (rawSide - rawLeg) = oi * rawSide - oi * rawLeg := Nat.mul_sub ..
  have h2 : (oi - (rawLeg * oi) / rawSide) * rawSide
      = oi * rawSide - (rawLeg * oi) / rawSide * rawSide := Nat.sub_mul ..
  rw [h1, h2]
  have h3 : (rawLeg * oi) / rawSide * rawSide ≤ rawLeg * oi := Nat.div_mul_le_self ..
  have h4 : rawLeg * oi = oi * rawLeg := Nat.mul_comm ..
  have h5 : oi * rawLeg ≤ oi * rawSide := Nat.mul_le_mul_left _ hLegLe
  omega

/-- Single-leg pro-rata close preserves (and weakly increases) the fixed-point `u64` ADL index `⌊oi * adlOne / rawSide⌋`. -/
theorem singleLegClose_adl_u64_nondecreasing (oi rawLeg rawSide adlOne : Nat)
    (hLegLt : rawLeg < rawSide) (hOiLe : oi ≤ rawSide) :
    (oi * adlOne) / rawSide ≤ ((oi - (rawLeg * oi) / rawSide) * adlOne) / (rawSide - rawLeg) := by
  let _ := hOiLe
  have hR'Pos : 0 < rawSide - rawLeg := Nat.sub_pos_of_lt hLegLt
  have hRawSidePos : 0 < rawSide := Nat.lt_of_le_of_lt (Nat.zero_le rawLeg) hLegLt
  have hStep1 : oi * (rawSide - rawLeg) ≤ (oi - (rawLeg * oi) / rawSide) * rawSide := by
    have h1 : ((rawLeg * oi) / rawSide) * rawSide ≤ rawLeg * oi := Nat.div_mul_le_self (rawLeg * oi) rawSide
    have h2 : rawLeg * oi = oi * rawLeg := Nat.mul_comm rawLeg oi
    have h3 : ((rawLeg * oi) / rawSide) * rawSide ≤ oi * rawLeg := by
      rw [← h2]; exact h1
    have h5 : oi * (rawSide - rawLeg) = oi * rawSide - oi * rawLeg := Nat.mul_sub oi rawSide rawLeg
    have h6 : (oi - (rawLeg * oi) / rawSide) * rawSide = oi * rawSide - ((rawLeg * oi) / rawSide) * rawSide :=
      Nat.sub_mul oi ((rawLeg * oi) / rawSide) rawSide
    rw [h5, h6]
    exact Nat.sub_le_sub_left h3 (oi * rawSide)
  have hStep2 : ((oi * adlOne) / rawSide) * (rawSide - rawLeg) ≤ (oi - (rawLeg * oi) / rawSide) * adlOne := by
    have hDiv : ((oi * adlOne) / rawSide) * rawSide ≤ oi * adlOne := Nat.div_mul_le_self (oi * adlOne) rawSide
    have hA : ((oi * adlOne) / rawSide) * rawSide * (rawSide - rawLeg) ≤ oi * adlOne * (rawSide - rawLeg) :=
      Nat.mul_le_mul_right (rawSide - rawLeg) hDiv
    have hB : oi * (rawSide - rawLeg) * adlOne ≤ (oi - (rawLeg * oi) / rawSide) * rawSide * adlOne :=
      Nat.mul_le_mul_right adlOne hStep1
    have hC : ((oi * adlOne) / rawSide) * (rawSide - rawLeg) * rawSide ≤ (oi - (rawLeg * oi) / rawSide) * adlOne * rawSide := by
      calc ((oi * adlOne) / rawSide) * (rawSide - rawLeg) * rawSide
          = ((oi * adlOne) / rawSide) * rawSide * (rawSide - rawLeg) := by
            rw [Nat.mul_right_comm]
        _ ≤ oi * adlOne * (rawSide - rawLeg) := hA
        _ = oi * (rawSide - rawLeg) * adlOne := by
            rw [Nat.mul_right_comm]
        _ ≤ (oi - (rawLeg * oi) / rawSide) * rawSide * adlOne := hB
        _ = (oi - (rawLeg * oi) / rawSide) * adlOne * rawSide := by
            rw [Nat.mul_right_comm]
    exact Nat.le_of_mul_le_mul_right hC hRawSidePos
  exact (Nat.le_div_iff_mul_le hR'Pos).mpr hStep2

/-- Pro-rata leg OI reduction `⌊rawLeg * oi / rawSide⌋` never exceeds `oi`. -/
theorem singleLegClose_cap_le_oi (oi rawLeg rawSide : Nat)
    (hLegLe : rawLeg ≤ rawSide) :
    (rawLeg * oi) / rawSide ≤ oi := by
  cases rawSide with
  | zero => simp
  | succ rawSide =>
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right oi hLegLe

/-- Closing the final leg (`rawLeg = rawSide > 0`) zeroes both effective `oi` and `rawSide`. -/
theorem singleLegClose_last_leg_zeroes (oi rawSide : Nat)
    (hRawPos : 0 < rawSide) (hOiLe : oi ≤ rawSide) :
    oi - (rawSide * oi) / rawSide = 0 ∧ rawSide - rawSide = 0 := by
  let _ := hOiLe
  constructor
  · rw [Nat.mul_comm, Nat.mul_div_cancel oi hRawPos, Nat.sub_self]
  · exact Nat.sub_self rawSide

/-! ### 3. Share-Pool Anti-Inflation & NAV Monotonicity -/

/-- Minting `sh = ⌊d * S / V⌋` shares on deposit `d` preserves (and weakly improves) NAV:
    `V * (S + sh) ≤ (V + d) * S`. -/
theorem share_deposit_nav_monotone (d V S : Nat) :
    let sh := mulDivNat d S V
    V * (S + sh) ≤ (V + d) * S := by
  have hMul : mulDivNat d S V * V ≤ d * S := mulDivNat_mul_le d S V
  have hComm : V * mulDivNat d S V = mulDivNat d S V * V := Nat.mul_comm _ _
  have hL : V * (S + mulDivNat d S V) = V * S + V * mulDivNat d S V := Nat.mul_add _ _ _
  have hR : (V + d) * S = V * S + d * S := Nat.add_mul _ _ _
  omega

/-- Redeeming `sh ≤ S` shares for `out = ⌊sh * V / S⌋` preserves (and weakly improves) NAV
    for remaining LPs: `V * (S - sh) ≤ (V - out) * S`. -/
theorem share_redeem_nav_monotone (sh V S : Nat) (hSh : sh ≤ S) (hS : 0 < S) :
    let out := mulDivNat sh V S
    out ≤ V ∧ V * (S - sh) ≤ (V - out) * S :=
  proRata_non_dilutive_step sh V S hSh hS

/-- **Zero-Profit Deposit-then-Redeem Round-Trip**:
    Depositing `d` into a live pool `(V, S)` (`V > 0, S > 0`) mints `sh = ⌊d * S / V⌋` shares,
    and immediately redeeming `sh` returns `⌊sh * (V + d) / (S + sh)⌋ ≤ d`. -/
theorem share_mint_redeem_no_profit (d V S : Nat) (_hV : 0 < V) (hS : 0 < S) :
    let sh := mulDivNat d S V
    mulDivNat sh (V + d) (S + sh) ≤ d := by
  have hPos : 0 < S + mulDivNat d S V := by omega
  apply mulDivNat_le_of_mul_le hPos
  have hMul : mulDivNat d S V * V ≤ d * S := mulDivNat_mul_le d S V
  have hL : mulDivNat d S V * (V + d) = mulDivNat d S V * V + mulDivNat d S V * d := Nat.mul_add _ _ _
  have hR : d * (S + mulDivNat d S V) = d * S + d * mulDivNat d S V := Nat.mul_add _ _ _
  have hComm : mulDivNat d S V * d = d * mulDivNat d S V := Nat.mul_comm _ _
  omega

/-- Monotone NAV implies non-decreasing floored redemption value for any fixed share count `sh`. -/
theorem nav_monotone_implies_redemption_monotone (sh I S I' S' : Nat)
    (hS : 0 < S) (hS' : 0 < S') (hNav : I * S' ≤ I' * S) :
    mulDivNat sh I S ≤ mulDivNat sh I' S' := by
  unfold mulDivNat
  have h1 : (sh * I / S) * S ≤ sh * I := Nat.div_mul_le_self (sh * I) S
  have hCross : (sh * I / S) * S' * S ≤ sh * I' * S := by
    calc (sh * I / S) * S' * S
        = ((sh * I / S) * S) * S' := by rw [Nat.mul_right_comm]
      _ ≤ (sh * I) * S' := Nat.mul_le_mul_right S' h1
      _ = sh * (I * S') := Nat.mul_assoc sh I S'
      _ ≤ sh * (I' * S) := Nat.mul_le_mul_left sh hNav
      _ = sh * I' * S := (Nat.mul_assoc sh I' S).symm
  exact (Nat.le_div_iff_mul_le hS').mpr (Nat.le_of_mul_le_mul_right hCross hS)

/-! ### 4. Generic Bounded-Step Permissionless Liveness Combinator -/

/-- Bounded-length reachability in `≤ k` steps under a step relation `Step`. -/
inductive ReachWithin {α : Type} (Step : α → α → Prop) : Nat → α → α → Prop where
  | refl (x : α) (k : Nat) : ReachWithin Step k x x
  | step {k : Nat} {x y z : α} (h : Step x y) (hRest : ReachWithin Step k y z) :
      ReachWithin Step (k + 1) x z

theorem ReachWithin.mono {α : Type} {Step : α → α → Prop} {k1 k2 : Nat} {x y : α}
    (h : ReachWithin Step k1 x y) (hle : k1 ≤ k2) : ReachWithin Step k2 x y := by
  induction h generalizing k2 with
  | refl x _ => exact ReachWithin.refl x k2
  | @step k a b c hs _ ih =>
    cases k2 with
    | zero => omega
    | succ k2' => exact ReachWithin.step hs (ih (by omega))

/-- **Generic Bounded-Step Liveness Combinator (`liveness_bounded_steps`)**:
    Given a potential `measure : α → Nat`, an invariant `Inv : α → Prop`, and a target
    predicate `Goal : α → Prop`, if every `Inv`-state either already satisfies `Goal` (when
    `measure x = 0` or directly) OR admits a single permissionless `Step x y` preserving `Inv`
    and strictly decreasing `measure y < measure x`, then ANY `Inv`-state reaches a `Goal`-state
    within `≤ measure x` steps! -/
theorem liveness_bounded_steps {α : Type} (Step : α → α → Prop)
    (Inv Goal : α → Prop) (measure : α → Nat)
    (hStep : ∀ x, Inv x → ¬ Goal x → ∃ y, Step x y ∧ Inv y ∧ measure y < measure x) :
    ∀ x, Inv x → ∃ y, ReachWithin Step (measure x) x y ∧ Inv y ∧ Goal y := by
  suffices h : ∀ n x, Inv x → measure x ≤ n → ∃ y, ReachWithin Step n x y ∧ Inv y ∧ Goal y by
    intro x hx
    exact h (measure x) x hx (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro x hx hm
    by_cases hg : Goal x
    · exact ⟨x, ReachWithin.refl x 0, hx, hg⟩
    · obtain ⟨y, _, _, hlt⟩ := hStep x hx hg
      omega
  | succ n ih =>
    intro x hx hm
    by_cases hg : Goal x
    · exact ⟨x, ReachWithin.refl x (n + 1), hx, hg⟩
    · obtain ⟨y, hs, hy, hlt⟩ := hStep x hx hg
      obtain ⟨z, hReach, hz, hgz⟩ := ih y hy (by omega)
      exact ⟨z, ReachWithin.step hs hReach, hz, hgz⟩

/-- Transitivity of `ReachWithin` with additive step bound. -/
theorem reachWithin_trans_and_mono {S : Type} (Step : S → S → Prop)
    {k1 k2 : Nat} {a b c : S}
    (h1 : ReachWithin Step k1 a b) (h2 : ReachWithin Step k2 b c) :
    ReachWithin Step (k1 + k2) a c := by
  induction h1 with
  | refl x k =>
    exact ReachWithin.mono h2 (Nat.le_add_left k2 k)
  | @step k x y z hs _ ih =>
    have h : k + k2 + 1 = k + 1 + k2 := Nat.add_right_comm k k2 1
    exact h ▸ ReachWithin.step hs (ih h2)

/-- Bounded-step wind-down termination (`Proof C`): any state with `activeLegs s0` active legs
    reaches `activeLegs sN = 0` in at most `activeLegs s0` steps. -/
theorem activeLegs_winddown_bounded_termination {S : Type}
    (Inv : S → Prop) (activeLegs : S → Nat) (Step : S → S → Prop)
    (hProg : ∀ s, Inv s → 0 < activeLegs s → ∃ s', Step s s' ∧ Inv s' ∧ activeLegs s' < activeLegs s)
    (s0 : S) (hInv0 : Inv s0) :
    ∃ sN, ReachWithin Step (activeLegs s0) s0 sN ∧ Inv sN ∧ activeLegs sN = 0 := by
  obtain ⟨sN, hReach, hInvN, hGoal⟩ :=
    liveness_bounded_steps Step Inv (fun s => activeLegs s = 0) activeLegs
      (fun x hx hnx => hProg x hx (Nat.pos_of_ne_zero hnx)) s0 hInv0
  exact ⟨sN, hReach, hInvN, hGoal⟩

/-! ### 5. Scaled Socialized-Loss / ADL Index Math -/

theorem listSum_eq_sum (xs : List Nat) : listSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, List.sum_cons, ih]

private theorem mulDivNat_exact_sandwich (a b d : Nat) (hd : 0 < d) :
    mulDivNat a b d * d ≤ a * b ∧ a * b < (mulDivNat a b d + 1) * d := by
  unfold mulDivNat
  have hEq := Nat.div_add_mod (a * b) d; have hMod := Nat.mod_lt (a * b) hd
  have hComm : (a * b) / d * d = d * ((a * b) / d) := Nat.mul_comm _ _
  have hSucc : ((a * b) / d + 1) * d = d * ((a * b) / d) + d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

private theorem mulDivCeilNat_exact_sandwich (a b d : Nat) (hd : 0 < d) :
    a * b ≤ mulDivCeilNat a b d * d ∧ mulDivCeilNat a b d * d < a * b + d := by
  unfold mulDivCeilNat
  have hEq := Nat.div_add_mod (a * b + (d - 1)) d; have hMod := Nat.mod_lt (a * b + (d - 1)) hd
  have hComm : (a * b + (d - 1)) / d * d = d * ((a * b + (d - 1)) / d) := Nat.mul_comm _ _
  omega

/-- Exact scale cancellation for `mulDivNat`: `⌊a * (b * k) / (d * k)⌋ = ⌊a * b / d⌋` (`k > 0`). -/
theorem mulDivNat_mul_scale (a b d k : Nat) (hk : 0 < k) :
    mulDivNat a (b * k) (d * k) = mulDivNat a b d := by
  unfold mulDivNat; rw [← Nat.mul_assoc]; exact Nat.mul_div_mul_right (a * b) d hk

/-- Exact scale cancellation for `mulDivCeilNat`: `⌈a * (b * k) / (d * k)⌉ = ⌈a * b / d⌉` (`d > 0, k > 0`). -/
theorem mulDivCeilNat_mul_scale (a b d k : Nat) (hd : 0 < d) (hk : 0 < k) :
    mulDivCeilNat a (b * k) (d * k) = mulDivCeilNat a b d := by
  unfold mulDivCeilNat
  have hab : 1 ≤ a * b + d := Nat.succ_le_of_lt (Nat.add_pos_right _ hd)
  have hdk : 1 ≤ d * k := Nat.mul_pos hd hk
  have hnum : a * (b * k) + (d * k - 1) = (a * b + d - 1) * k + (k - 1) := by
    have h1 : a * (b * k) + d * k = (a * b + d) * k := by rw [← Nat.mul_assoc, Nat.add_mul]
    have h2 : (a * b + d) * k = (a * b + d - 1) * k + k := by
      calc (a * b + d) * k = ((a * b + d - 1) + 1) * k := by rw [Nat.sub_add_cancel hab]
        _ = (a * b + d - 1) * k + k := by rw [Nat.add_mul, Nat.one_mul]
    rw [← Nat.add_sub_assoc hdk, h1, h2]; omega
  have hlt : ((a * b + d - 1) % d) * k + (k - 1) < d * k := by
    have h2 : ((a * b + d - 1) % d + 1) * k ≤ d * k := Nat.mul_le_mul_right k (Nat.succ_le_of_lt (Nat.mod_lt _ hd))
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have hq : d * ((a * b + d - 1) / d) + (a * b + d - 1) % d = a * b + d - 1 := Nat.div_add_mod _ _
  have hnum2 : (a * b + d - 1) * k + (k - 1) =
      d * k * ((a * b + d - 1) / d) + ((a * b + d - 1) % d * k + (k - 1)) := by
    have h1 := congrArg (· * k) hq.symm
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm ((a * b + d - 1) / d) k, ← Nat.mul_assoc] at h1
    rw [h1, Nat.add_assoc]
  rw [hnum, hnum2]
  have hlow : (a * b + d - 1) / d * (d * k) ≤
      d * k * ((a * b + d - 1) / d) + ((a * b + d - 1) % d * k + (k - 1)) := by
    rw [Nat.mul_comm _ (d * k)]; exact Nat.le_add_right _ _
  have hhigh : d * k * ((a * b + d - 1) / d) + ((a * b + d - 1) % d * k + (k - 1)) <
      ((a * b + d - 1) / d + 1) * (d * k) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((a * b + d - 1) / d) (d * k)]; exact Nat.add_lt_add_left hlt _
  rw [show a * b + (d - 1) = a * b + d - 1 by omega]; exact Nat.div_eq_of_lt_le hlow hhigh

theorem sum_mulDivNat_le (xs : List Nat) (c d : Nat) :
    (xs.map (fun b => mulDivNat b c d)).sum * d ≤ xs.sum * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul]; exact Nat.add_le_add (mulDivNat_mul_le x c d) ih

theorem sum_le_mulDivCeilNat (xs : List Nat) (c d : Nat) (hd : 0 < d) :
    xs.sum * c ≤ (xs.map (fun b => mulDivCeilNat b c d)).sum * d := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul]; exact Nat.add_le_add (mulDivCeilNat_mul_ge x c d hd) ih

/-- Scaled winner-side index delta: `⌊⌊oi * adlOne / rawB⌋ * (delta * scale) / adlOne⌋`. -/
def payStepWinDelta (scale adlOne oi rawB delta : Nat) : Nat :=
  mulDivNat (mulDivNat oi adlOne rawB) (delta * scale) adlOne

/-- Scaled loser-side index delta: `⌈oi * (delta * scale) / rawB⌉`. -/
def payStepLoseDelta (scale oi rawB delta : Nat) : Nat :=
  mulDivCeilNat oi (delta * scale) rawB

/-- Scaled winner-side index update `k + payStepWinDelta scale adlOne oi rawB delta`. -/
def payStepWin (scale adlOne oi rawB delta k : Nat) : Nat :=
  k + payStepWinDelta scale adlOne oi rawB delta

/-- Scaled loser-side index update `k - payStepLoseDelta scale oi rawB delta`. -/
def payStepLose (scale adlOne oi rawB delta k : Nat) : Nat :=
  let _ := adlOne; k - payStepLoseDelta scale oi rawB delta

theorem payStepWinDelta_unreduced (scale adlOne rawB delta : Nat) (hAdl : 0 < adlOne) (hRaw : 0 < rawB) :
    payStepWinDelta scale adlOne rawB rawB delta = delta * scale := by
  unfold payStepWinDelta mulDivNat; rw [Nat.mul_div_cancel_left adlOne hRaw, Nat.mul_div_cancel_left (delta * scale) hAdl]

theorem payStepLoseDelta_unreduced (scale rawB delta : Nat) (hRaw : 0 < rawB) :
    payStepLoseDelta scale rawB rawB delta = delta * scale := by
  unfold payStepLoseDelta mulDivCeilNat
  have h1 : (delta * scale) * rawB ≤ rawB * (delta * scale) + (rawB - 1) := by rw [Nat.mul_comm]; omega
  have h2 : rawB * (delta * scale) + (rawB - 1) < (delta * scale + 1) * rawB := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (delta * scale) rawB]; omega
  exact Nat.div_eq_of_lt_le h1 h2

/-- **Unreduced-Side Exact Round-Trip & Payout Invariance (`payStep_unreduced_exact`)**:
    When `oi = rawB > 0`, win/lose index deltas both equal `delta * scale`, the round-trip
    returns `k0` identically, and scaled floor/ceil payouts cancel `scale`. -/
theorem payStep_unreduced_exact (scale adlOne posScale rawB delta k0 : Nat)
    (hScale : 0 < scale) (hAdl : 0 < adlOne) (hPos : 0 < posScale) (hRaw : 0 < rawB) :
    let dkW := payStepWinDelta scale adlOne rawB rawB delta
    let dkL := payStepLoseDelta scale rawB rawB delta
    dkW = delta * scale ∧ dkL = delta * scale ∧
    payStepLose scale adlOne rawB rawB delta (payStepWin scale adlOne rawB rawB delta k0) = k0 ∧
    (dkL ≤ k0 → payStepWin scale adlOne rawB rawB delta (payStepLose scale adlOne rawB rawB delta k0) = k0) ∧
    mulDivNat rawB (delta * scale) (posScale * scale) = mulDivNat rawB delta posScale ∧
    mulDivCeilNat rawB (delta * scale) (posScale * scale) = mulDivCeilNat rawB delta posScale := by
  have hW := payStepWinDelta_unreduced scale adlOne rawB delta hAdl hRaw
  have hL := payStepLoseDelta_unreduced scale rawB delta hRaw
  refine ⟨hW, hL, ?_, ?_, mulDivNat_mul_scale rawB delta posScale scale hScale,
    mulDivCeilNat_mul_scale rawB delta posScale scale hPos hScale⟩
  · unfold payStepLose payStepWin; rw [hW, hL, Nat.add_sub_cancel]
  · intro hLe; rw [hL] at hLe; unfold payStepWin payStepLose; dsimp only; rw [hW, hL, Nat.sub_add_cancel hLe]

/-- **Asymmetric Zero-Sum Solvency (`scaled_asymmetric_zero_sum`)**:
    Across arbitrary winner/loser sides with `adlW * rawW ≤ adlOne * oiW`, `oiW ≤ oiL`, and
    `0 < rawL`, aggregate winner credits never exceed loser debits in raw or scaled units. -/
theorem scaled_asymmetric_zero_sum
    (scale adlOne posScale oiW oiL rawW rawL adlW delta : Nat)
    (hScale : 0 < scale) (hAdl : 0 < adlOne) (hPos : 0 < posScale)
    (hAdlW : adlW * rawW ≤ adlOne * oiW) (hOiLe : oiW ≤ oiL) (hRawL : 0 < rawL) :
    let deltaK := delta * scale; let dkW := mulDivNat adlW deltaK adlOne; let dkL := mulDivCeilNat oiL deltaK rawL
    rawW * dkW ≤ oiW * deltaK ∧ oiL * deltaK ≤ rawL * dkL ∧ rawW * dkW ≤ rawL * dkL ∧
    mulDivNat rawW dkW (posScale * scale) ≤ mulDivCeilNat rawL dkL (posScale * scale) ∧
    ∀ (winLegs loseLegs : List Nat), winLegs.sum ≤ rawW → rawL ≤ loseLegs.sum →
      (winLegs.map (fun b => mulDivNat b dkW (posScale * scale))).sum ≤
      (loseLegs.map (fun b => mulDivCeilNat b dkL (posScale * scale))).sum := by
  intro deltaK dkW dkL; have hDenPos : 0 < posScale * scale := Nat.mul_pos hPos hScale
  have hWin : rawW * dkW ≤ oiW * deltaK := by
    apply Nat.le_of_mul_le_mul_right _ hAdl
    calc rawW * dkW * adlOne = rawW * (dkW * adlOne) := Nat.mul_assoc _ _ _
      _ ≤ rawW * (adlW * deltaK) := Nat.mul_le_mul_left rawW (mulDivNat_mul_le adlW deltaK adlOne)
      _ = (adlW * rawW) * deltaK := by rw [← Nat.mul_assoc, Nat.mul_comm rawW adlW]
      _ ≤ (adlOne * oiW) * deltaK := Nat.mul_le_mul_right deltaK hAdlW
      _ = oiW * deltaK * adlOne := by rw [Nat.mul_assoc, Nat.mul_comm adlOne (oiW * deltaK)]
  have hLose : oiL * deltaK ≤ rawL * dkL := by rw [Nat.mul_comm rawL dkL]; exact mulDivCeilNat_mul_ge oiL deltaK rawL hRawL
  have hZeroSum : rawW * dkW ≤ rawL * dkL := Nat.le_trans hWin (Nat.le_trans (Nat.mul_le_mul_right deltaK hOiLe) hLose)
  have hList : ∀ (winLegs loseLegs : List Nat), winLegs.sum ≤ rawW → rawL ≤ loseLegs.sum →
      (winLegs.map (fun b => mulDivNat b dkW (posScale * scale))).sum ≤
      (loseLegs.map (fun b => mulDivCeilNat b dkL (posScale * scale))).sum := fun winLegs loseLegs hWS hLS => by
    apply Nat.le_of_mul_le_mul_right _ hDenPos
    calc (winLegs.map (fun b => mulDivNat b dkW (posScale * scale))).sum * (posScale * scale)
        ≤ winLegs.sum * dkW := sum_mulDivNat_le winLegs dkW (posScale * scale)
      _ ≤ rawW * dkW := Nat.mul_le_mul_right dkW hWS
      _ ≤ rawL * dkL := hZeroSum
      _ ≤ loseLegs.sum * dkL := Nat.mul_le_mul_right dkL hLS
      _ ≤ (loseLegs.map (fun b => mulDivCeilNat b dkL (posScale * scale))).sum * (posScale * scale) :=
          sum_le_mulDivCeilNat loseLegs dkL (posScale * scale) hDenPos
  exact ⟨hWin, hLose, hZeroSum, by simpa using hList [rawW] [rawL] (by simp) (by simp), hList⟩

/-- **Asymmetric Zero-Sum Solvency for `payStepWinDelta` / `payStepLoseDelta`**. -/
theorem payStep_asymmetric_zero_sum
    (scale adlOne posScale oiW oiL rawW rawL delta : Nat)
    (hScale : 0 < scale) (hAdl : 0 < adlOne) (hPos : 0 < posScale)
    (hOiLe : oiW ≤ oiL) (hRawL : 0 < rawL) :
    let dkW := payStepWinDelta scale adlOne oiW rawW delta
    let dkL := payStepLoseDelta scale oiL rawL delta
    rawW * dkW ≤ rawL * dkL ∧
    mulDivNat rawW dkW (posScale * scale) ≤ mulDivCeilNat rawL dkL (posScale * scale) ∧
    ∀ (winLegs loseLegs : List Nat), winLegs.sum ≤ rawW → rawL ≤ loseLegs.sum →
      (winLegs.map (fun b => mulDivNat b dkW (posScale * scale))).sum ≤
      (loseLegs.map (fun b => mulDivCeilNat b dkL (posScale * scale))).sum := by
  have hAdlW : mulDivNat oiW adlOne rawW * rawW ≤ adlOne * oiW := by rw [Nat.mul_comm adlOne oiW]; exact mulDivNat_mul_le oiW adlOne rawW
  have h := scaled_asymmetric_zero_sum scale adlOne posScale oiW oiL rawW rawL (mulDivNat oiW adlOne rawW) delta hScale hAdl hPos hAdlW hOiLe hRawL
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Reduced-Side Round-Trip Drift Bound (`payStep_reduced_roundtrip_drift_bound`)**:
    For any `0 < rawB` and `0 < adlOne` (including `oi < rawB`), a round-trip satisfies
    `dkW ≤ dkL`, `dkL - dkW ≤ (delta * scale) / adlOne + 2`, and `k0 - k2 ≤ (delta * scale) / adlOne + 2`
    in both orders, with exact `k2 = k0` whenever `oi = rawB`. -/
theorem payStep_reduced_roundtrip_drift_bound
    (scale adlOne oi rawB delta k0 : Nat) (hRaw : 0 < rawB) (hAdl : 0 < adlOne) :
    let deltaK := delta * scale; let dkW := payStepWinDelta scale adlOne oi rawB delta
    let dkL := payStepLoseDelta scale oi rawB delta
    let k2 := payStepLose scale adlOne oi rawB delta (payStepWin scale adlOne oi rawB delta k0)
    dkW ≤ dkL ∧ (dkL - dkW) * adlOne < deltaK + 2 * adlOne ∧ dkL - dkW ≤ deltaK / adlOne + 2 ∧
    k2 ≤ k0 ∧ (k0 - k2) * adlOne < deltaK + 2 * adlOne ∧ k0 - k2 ≤ deltaK / adlOne + 2 ∧
    (dkL ≤ k0 → let k2' := payStepWin scale adlOne oi rawB delta (payStepLose scale adlOne oi rawB delta k0)
      k2' ≤ k0 ∧ (k0 - k2') * adlOne < deltaK + 2 * adlOne ∧ k0 - k2' ≤ deltaK / adlOne + 2) ∧
    (oi = rawB → k2 = k0) := by
  intro deltaK dkW dkL k2; let adl := mulDivNat oi adlOne rawB
  have hAdlLe : adl * rawB ≤ oi * adlOne := mulDivNat_mul_le oi adlOne rawB
  have hAdlLt : oi * adlOne < (adl + 1) * rawB := (mulDivNat_exact_sandwich oi adlOne rawB hRaw).2
  have hDkWSand := mulDivNat_exact_sandwich adl deltaK adlOne hAdl
  have hDkLSand := mulDivCeilNat_exact_sandwich oi deltaK rawB hRaw
  have hLe : dkW ≤ dkL := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hRaw hAdl)
    calc dkW * (rawB * adlOne) = (dkW * adlOne) * rawB := by rw [Nat.mul_comm rawB adlOne, Nat.mul_assoc]
      _ ≤ (adl * deltaK) * rawB := Nat.mul_le_mul_right rawB hDkWSand.1
      _ = (adl * rawB) * deltaK := by rw [Nat.mul_assoc, Nat.mul_comm deltaK rawB, ← Nat.mul_assoc]
      _ ≤ (oi * adlOne) * deltaK := Nat.mul_le_mul_right deltaK hAdlLe
      _ = (oi * deltaK) * adlOne := by rw [Nat.mul_assoc, Nat.mul_comm adlOne deltaK, ← Nat.mul_assoc]
      _ ≤ (dkL * rawB) * adlOne := Nat.mul_le_mul_right adlOne hDkLSand.1
      _ = dkL * (rawB * adlOne) := Nat.mul_assoc _ _ _
  have hStrict : (dkL - dkW) * adlOne < deltaK + 2 * adlOne := by
    have h1 : dkL * rawB * adlOne < (oi * deltaK + rawB) * adlOne := Nat.mul_lt_mul_of_pos_right hDkLSand.2 hAdl
    have h2 : (oi * deltaK) * adlOne = (oi * adlOne) * deltaK := by rw [Nat.mul_assoc, Nat.mul_comm deltaK adlOne, ← Nat.mul_assoc]
    have h3 : (oi * adlOne) * deltaK ≤ ((adl + 1) * rawB) * deltaK := Nat.mul_le_mul_right deltaK (Nat.le_of_lt hAdlLt)
    have h4 : ((adl + 1) * rawB) * deltaK = (adl * deltaK) * rawB + deltaK * rawB := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc adl rawB deltaK, Nat.mul_comm rawB deltaK, ← Nat.mul_assoc]
    have h5 : (adl * deltaK) * rawB ≤ ((dkW + 1) * adlOne) * rawB := Nat.mul_le_mul_right rawB (Nat.le_of_lt hDkWSand.2)
    have hBig : dkL * rawB * adlOne < (dkW * adlOne + deltaK + 2 * adlOne) * rawB := by
      have hLHS : (oi * deltaK + rawB) * adlOne = (oi * deltaK) * adlOne + rawB * adlOne := Nat.add_mul _ _ _
      have hRHS : (dkW * adlOne + deltaK + 2 * adlOne) * rawB = ((dkW + 1) * adlOne) * rawB + deltaK * rawB + rawB * adlOne := by
        have h1a : (dkW + 1) * adlOne = dkW * adlOne + adlOne := by rw [Nat.add_mul, Nat.one_mul]
        have h2a : (dkW * adlOne + deltaK + 2 * adlOne) * rawB = (dkW * adlOne + deltaK) * rawB + (2 * adlOne) * rawB := Nat.add_mul _ _ _
        have h2b : (dkW * adlOne + deltaK) * rawB = (dkW * adlOne) * rawB + deltaK * rawB := Nat.add_mul _ _ _
        have h2c : (2 * adlOne) * rawB = adlOne * rawB + adlOne * rawB := by rw [show 2 * adlOne = adlOne + adlOne by omega, Nat.add_mul]
        have h2d : (dkW * adlOne + adlOne) * rawB = (dkW * adlOne) * rawB + adlOne * rawB := Nat.add_mul _ _ _
        have h2e : adlOne * rawB = rawB * adlOne := Nat.mul_comm adlOne rawB
        rw [h1a, h2a, h2b, h2c, h2d, h2e]; omega
      omega
    have hMul : (dkL - dkW) * adlOne * rawB < (deltaK + 2 * adlOne) * rawB := by
      have hSub : (dkL - dkW) * adlOne * rawB + dkW * adlOne * rawB = dkL * rawB * adlOne := by
        rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hLe, Nat.mul_assoc dkL adlOne rawB, Nat.mul_comm adlOne rawB, ← Nat.mul_assoc]
      have hR : (deltaK + 2 * adlOne) * rawB + dkW * adlOne * rawB = (dkW * adlOne + deltaK + 2 * adlOne) * rawB := by
        rw [← Nat.add_mul, show deltaK + 2 * adlOne + dkW * adlOne = dkW * adlOne + deltaK + 2 * adlOne by omega]
      omega
    exact Nat.lt_of_mul_lt_mul_right hMul
  have hBound : dkL - dkW ≤ deltaK / adlOne + 2 := by
    have hDivMod := Nat.div_add_mod deltaK adlOne; have hModLt := Nat.mod_lt deltaK hAdl
    have hLtMul : (dkL - dkW) * adlOne < (deltaK / adlOne + 3) * adlOne := by
      have : (deltaK / adlOne + 3) * adlOne = adlOne * (deltaK / adlOne) + 3 * adlOne := by rw [Nat.add_mul, Nat.mul_comm _ adlOne]
      omega
    have := Nat.lt_of_mul_lt_mul_right hLtMul; omega
  have hk2Le : k2 ≤ k0 := by dsimp only [k2, payStepLose, payStepWin]; omega
  have hDiffLe : k0 - k2 ≤ dkL - dkW := by dsimp only [k2, payStepLose, payStepWin]; omega
  refine ⟨hLe, hStrict, hBound, hk2Le, Nat.lt_of_le_of_lt (Nat.mul_le_mul_right adlOne hDiffLe) hStrict, Nat.le_trans hDiffLe hBound, ?_, ?_⟩
  · intro hDkLe; dsimp only [payStepWin, payStepLose]
    have h1 : k0 - dkL + dkW ≤ k0 := by omega
    have h2 : k0 - (k0 - dkL + dkW) = dkL - dkW := by omega
    exact ⟨h1, by rw [h2]; exact hStrict, by rw [h2]; exact hBound⟩
  · intro hEq; subst hEq; dsimp only [k2, payStepLose, payStepWin]
    rw [payStepWinDelta_unreduced scale adlOne oi delta hAdl hRaw, payStepLoseDelta_unreduced scale oi delta hRaw, Nat.add_sub_cancel]

end LeanSVM.Verify

/-
  LeanSVM.Verify.WaterfallAlgebra
  Reusable pure-Core DeFi & waterfall verification algebra:
    1. Five-bucket vault conservation & senior waterfall mutex
    2. UInt64 modular ring counter & front/repay invariants
    3. Per-market buffer & fee-pool trace machines
    4. Two-sided pro-rata payout, senior repayment & exact winner payouts
    5. CPAMM constant-product, share-pool, bps rounding & liquidation bounds
    6. Ceiling division, Token-2022 transfer fee, Dutch auction, linear interest & escrow traces
    7. Bonding curves, kinked lending rates, oracle freshness/confidence & matcher fills

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  zero `sorry`, zero `axiom`, zero `bv_decide`, zero `native_decide`, zero warnings.
-/

namespace LeanSVM.Verify.WaterfallAlgebra

/-! ### 1. Five-Bucket Vault Conservation & Senior Waterfall Algebra -/

theorem five_bucket_deposit_buffer (C I R F B V d : Nat)
    (hCons : C + I + R + F + B = V) :
    C + I + R + F + (B + d) = V + d := by
  omega

theorem five_bucket_withdraw_buffer (C I R F B V w : Nat)
    (hCons : C + I + R + F + B = V) (hw : w ≤ B) :
    w ≤ V ∧ C + I + R + F + (B - w) = V - w := by
  omega

theorem five_bucket_orphan_buffer_sweep (C I R F B V : Nat)
    (hCons : C + I + R + F + B = V) :
    C + I + (R + B) + F + 0 = V := by
  omega

theorem five_bucket_insurance_front_step (C I R F B V floor need : Nat)
    (hCons : C + I + R + F + B = V) (hFloor : floor ≤ I) :
    let avail := I - floor
    let front := min need avail
    C + (I - front) + R + (F + front) + B = V ∧
    floor ≤ I - front ∧
    (I - front) + (F + front) = I + F := by
  intro avail front
  have h1 : front ≤ I - floor := Nat.min_le_right need avail
  omega

/-- Five-bucket conservation when `rep` of fronted reserve `F` is returned to insurance `I`
    and `c` of buffer `B` refills reserves `R`. -/
theorem five_bucket_waterfall_conservation_step (C I R F B V c rep : Nat)
    (hCons : C + I + R + F + B = V) (hc : c ≤ B) (hrepF : rep ≤ F) :
    C + (I + rep) + (R + c) + (F - rep) + (B - c) = V := by
  omega

/-- Four-bucket asset conservation (`C + I + R + B = V`) with off-balance senior debt tracker `F`:
    buffer charge `c = min sf B` repays senior debt `rep = min c F` to insurance `I` first and
    routes the remainder `rem = c - rep` to reserves `R`. -/
theorem four_bucket_buffer_charge_waterfall (C I R F B V sf : Nat)
    (hCons : C + I + R + B = V) :
    let c := min sf B
    let rep := min c F
    let rem := c - rep
    C + (I + rep) + (R + rem) + (B - c) = V ∧
    rep ≤ F ∧ c ≤ B ∧ (sf ≥ B → B - c = 0) ∧ (rem > 0 → F - rep = 0) := by
  intro c rep rem
  have hcB : c ≤ B := Nat.min_le_right sf B
  have hrepC : rep ≤ c := Nat.min_le_left c F
  have hrepF : rep ≤ F := Nat.min_le_right c F
  refine ⟨by omega, hrepF, hcB, ?_, ?_⟩
  · intro hge
    have hcEq : c = B := Nat.min_eq_right hge
    omega
  · intro hrem
    by_cases hcf : c ≤ F
    · have hrepEq : rep = c := Nat.min_eq_left hcf
      omega
    · have hrepEq : rep = F := Nat.min_eq_right (Nat.le_of_not_le hcf)
      omega

theorem waterfall_tier4_buffer_exhaustion_iff (sf B : Nat) :
    (B - min sf B = 0 ↔ B ≤ sf) ∧
    (sf - min sf B = 0 ↔ sf ≤ B) ∧
    min sf B + (sf - min sf B) = sf := by
  by_cases h : sf ≤ B
  · rw [Nat.min_eq_left h]; omega
  · rw [Nat.min_eq_right (Nat.le_of_not_le h)]; omega

theorem waterfall_pot_mutex_repay_before_reserves (credit F : Nat) :
    let rep := min credit F
    let rem := credit - rep
    rep + rem = credit ∧ (rem > 0 → F - rep = 0) ∧ (F - rep > 0 → rem = 0) := by
  omega

/-! ### 2. `UInt64` Modular Ring Counter & Front/Repay Invariants -/

theorem u64_add_sub_cancel_ring (a b : UInt64) :
    (a + b) - b = a ∧ (a - b) + b = a := by
  constructor
  · apply UInt64.toBitVec_inj.mp
    exact BitVec.add_sub_cancel a.toBitVec b.toBitVec
  · apply UInt64.toBitVec_inj.mp
    exact BitVec.sub_add_cancel a.toBitVec b.toBitVec

theorem u64_counter_delta_conservation (a b c d : UInt64)
    (h : a + b = c) :
    (a + d) + b = c + d ∧ (a - d) + (b + d) = c := by
  have hbv : a.toBitVec + b.toBitVec = c.toBitVec := by
    have hcb := congrArg UInt64.toBitVec h
    rw [UInt64.toBitVec_add] at hcb
    exact hcb
  refine ⟨?_, ?_⟩
  · apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_add, UInt64.toBitVec_add, UInt64.toBitVec_add]
    rw [BitVec.add_assoc, BitVec.add_comm d.toBitVec b.toBitVec, ← BitVec.add_assoc, hbv]
  · apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_add, UInt64.toBitVec_sub, UInt64.toBitVec_add]
    rw [BitVec.add_comm b.toBitVec d.toBitVec, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    exact hbv

theorem u64_ring_front_inv_front (f rep cf amt : UInt64)
    (hInv : f + rep = cf) :
    (f + amt) + rep = cf + amt :=
  (u64_counter_delta_conservation f rep cf amt hInv).1

theorem u64_ring_front_inv_repay (f rep cf amt : UInt64)
    (hInv : f + rep = cf) :
    (f - amt) + (rep + amt) = cf :=
  (u64_counter_delta_conservation f rep cf amt hInv).2

theorem u64_ring_front_inv_front_and_repay (f rep cf a r : UInt64)
    (hInv : f + rep = cf) :
    ((f + a) - r) + (rep + r) = cf + a :=
  u64_ring_front_inv_repay (f + a) rep (cf + a) r (u64_ring_front_inv_front f rep cf a hInv)

theorem u64_ring_repay_bounded_monotone_nat (f amt : UInt64)
    (hle : amt.toNat ≤ f.toNat) :
    (f - amt).toNat = f.toNat - amt.toNat :=
  UInt64.toNat_sub_of_le f amt (UInt64.le_iff_toNat_le.mpr hle)

/-! ### 3. Abstract Per-Market Buffer & Fee-Pool Trace Machines -/

/-- A single abstract step on a per-market buffer `(B, dead)` where `auth` authorizes withdrawal. -/
inductive BufStep where
  | deposit (amt : Nat)
  | withdraw (amt : Nat) (auth : Bool)
  | charge (sf : Nat)
  deriving Repr, DecidableEq

/-- Transition function for the abstract buffer machine. -/
def stepBuf (st : Nat × Bool) : BufStep → Nat × Bool
  | .deposit amt => (st.1 + amt, st.2)
  | .withdraw amt auth => if auth && decide (amt ≤ st.1) then (st.1 - amt, st.2) else st
  | .charge sf =>
      let c := min sf st.1
      let b' := st.1 - c
      (b', st.2 || (decide (sf > 0) && decide (b' = 0)))

def runBuf : Nat × Bool → List BufStep → Nat × Bool
  | st, [] => st
  | st, s :: ss => runBuf (stepBuf st s) ss

def totalShortfall : List BufStep → Nat
  | [] => 0
  | .charge sf :: ss => sf + totalShortfall ss
  | _ :: ss => totalShortfall ss

def totalAuthWithdraw : List BufStep → Nat
  | [] => 0
  | .withdraw amt true :: ss => amt + totalAuthWithdraw ss
  | _ :: ss => totalAuthWithdraw ss

def totalDeposit : List BufStep → Nat
  | [] => 0
  | .deposit amt :: ss => amt + totalDeposit ss
  | _ :: ss => totalDeposit ss

theorem buf_trace_dead_monotone (b : Nat) (ss : List BufStep) :
    (runBuf (b, true) ss).2 = true := by
  suffices ∀ st : Nat × Bool, st.2 = true → (runBuf st ss).2 = true from this (b, true) rfl
  induction ss with
  | nil => intro st h; exact h
  | cons s ss ih =>
    intro st h
    apply ih
    cases s with
    | deposit _ => exact h
    | withdraw _ _ => simp only [stepBuf]; split <;> exact h
    | charge _ => simp [stepBuf, h]

theorem buf_trace_balance_lower_bound (st : Nat × Bool) (ss : List BufStep) :
    st.1 + totalDeposit ss ≤ (runBuf st ss).1 + totalAuthWithdraw ss + totalShortfall ss := by
  induction ss generalizing st with
  | nil => simp [runBuf, totalDeposit, totalAuthWithdraw, totalShortfall]
  | cons s ss ih =>
    cases s with
    | deposit amt =>
      have h := ih (st.1 + amt, st.2)
      simp [runBuf, stepBuf, totalDeposit, totalAuthWithdraw, totalShortfall] at h ⊢
      omega
    | withdraw amt auth =>
      cases auth with
      | false =>
        have h := ih st
        simp [runBuf, stepBuf, totalAuthWithdraw, totalShortfall, totalDeposit] at h ⊢
        omega
      | true =>
        by_cases hle : amt ≤ st.1
        · have h := ih (st.1 - amt, st.2)
          simp [runBuf, stepBuf, totalAuthWithdraw, totalShortfall, totalDeposit, hle] at h ⊢
          omega
        · have h := ih st
          simp [runBuf, stepBuf, totalAuthWithdraw, totalShortfall, totalDeposit, hle] at h ⊢
          omega
    | charge sf =>
      have h := ih (stepBuf st (.charge sf))
      simp [runBuf, stepBuf, totalAuthWithdraw, totalShortfall, totalDeposit] at h ⊢
      omega

theorem buf_trace_no_deposit_no_auth_decrease_only_by_shortfall (st : Nat × Bool) (ss : List BufStep)
    (hNoDep : totalDeposit ss = 0) (hNoAuth : totalAuthWithdraw ss = 0) :
    (runBuf st ss).1 ≤ st.1 ∧ st.1 - (runBuf st ss).1 ≤ totalShortfall ss := by
  induction ss generalizing st with
  | nil => simp [runBuf, totalShortfall]
  | cons s ss ih =>
    cases s with
    | deposit amt =>
      simp [totalDeposit] at hNoDep
      have hstep : stepBuf st (.deposit amt) = st := by simp [stepBuf, hNoDep.1]
      simpa [runBuf, hstep, totalShortfall] using ih st hNoDep.2 hNoAuth
    | withdraw amt auth =>
      cases auth with
      | true =>
        simp [totalAuthWithdraw] at hNoAuth
        have hstep : stepBuf st (.withdraw amt true) = st := by simp [stepBuf, hNoAuth.1]
        simpa [runBuf, hstep, totalShortfall] using ih st hNoDep hNoAuth.2
      | false =>
        have hstep : stepBuf st (.withdraw amt false) = st := by simp [stepBuf]
        simpa [runBuf, hstep, totalShortfall] using ih st hNoDep hNoAuth
    | charge sf =>
      simp only [totalDeposit] at hNoDep
      simp only [totalAuthWithdraw] at hNoAuth
      obtain ⟨hle, hsub⟩ := ih (stepBuf st (.charge sf)) hNoDep hNoAuth
      simp only [runBuf, totalShortfall]
      have hstepFst : (stepBuf st (.charge sf)).1 = st.1 - min sf st.1 := rfl
      omega

/-- Abstract fee-accruing pool step `(assets, fees)`. -/
inductive PoolStep where
  | deposit (amt : Nat)
  | withdraw (amt : Nat)
  | fee (f : Nat)
  | badDebt (bd : Nat)
  deriving Repr, DecidableEq

def applyPoolStep (assets fees : Nat) : PoolStep → Nat × Nat
  | .deposit amt => (assets + amt, fees)
  | .withdraw amt => if amt ≤ assets then (assets - amt, fees) else (assets, fees)
  | .fee f => if f ≤ assets then (assets - f, fees + f) else (assets, fees)
  | .badDebt bd => (assets - min bd assets, fees)

def runPool : Nat × Nat → List PoolStep → Nat × Nat
  | st, [] => st
  | st, s :: ss => runPool (applyPoolStep st.1 st.2 s) ss

def sumDeposits : List PoolStep → Nat
  | [] => 0
  | .deposit a :: ss => a + sumDeposits ss
  | _ :: ss => sumDeposits ss

def sumWithdraws : List PoolStep → Nat
  | [] => 0
  | .withdraw a :: ss => a + sumWithdraws ss
  | _ :: ss => sumWithdraws ss

def sumBadDebt : List PoolStep → Nat
  | [] => 0
  | .badDebt bd :: ss => bd + sumBadDebt ss
  | _ :: ss => sumBadDebt ss

theorem pool_fees_monotone_trace (st : Nat × Nat) (ss : List PoolStep) :
    st.2 ≤ (runPool st ss).2 := by
  induction ss generalizing st with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    have hstep : st.2 ≤ (applyPoolStep st.1 st.2 s).2 := by
      cases s with
      | deposit _ => exact Nat.le_refl _
      | withdraw _ => simp only [applyPoolStep]; split <;> exact Nat.le_refl _
      | fee _ => simp only [applyPoolStep]; split <;> omega
      | badDebt _ => exact Nat.le_refl _
    exact Nat.le_trans hstep (ih (applyPoolStep st.1 st.2 s))

theorem pool_total_lower_bound_trace (st : Nat × Nat) (ss : List PoolStep) :
    st.1 + st.2 + sumDeposits ss ≤
      (runPool st ss).1 + (runPool st ss).2 + sumWithdraws ss + sumBadDebt ss := by
  induction ss generalizing st with
  | nil => simp [runPool, sumDeposits, sumWithdraws, sumBadDebt]
  | cons s ss ih =>
    cases s with
    | deposit amt =>
      have h := ih (st.1 + amt, st.2)
      simp [runPool, applyPoolStep, sumDeposits, sumWithdraws, sumBadDebt] at h ⊢
      omega
    | withdraw amt =>
      by_cases hle : amt ≤ st.1
      · have h := ih (st.1 - amt, st.2)
        simp [runPool, applyPoolStep, hle, sumDeposits, sumWithdraws, sumBadDebt] at h ⊢
        omega
      · have h := ih (st.1, st.2)
        simp [runPool, applyPoolStep, hle, sumDeposits, sumWithdraws, sumBadDebt] at h ⊢
        omega
    | fee f =>
      by_cases hle : f ≤ st.1
      · have h := ih (st.1 - f, st.2 + f)
        simp [runPool, applyPoolStep, hle, sumDeposits, sumWithdraws, sumBadDebt] at h ⊢
        omega
      · have h := ih (st.1, st.2)
        simp [runPool, applyPoolStep, hle, sumDeposits, sumWithdraws, sumBadDebt] at h ⊢
        omega
    | badDebt bd =>
      have h := ih (st.1 - min bd st.1, st.2)
      simp [runPool, applyPoolStep, sumDeposits, sumWithdraws, sumBadDebt] at h ⊢
      omega

theorem pool_total_upper_bound_trace (st : Nat × Nat) (ss : List PoolStep) :
    (runPool st ss).1 + (runPool st ss).2 ≤ st.1 + st.2 + sumDeposits ss := by
  induction ss generalizing st with
  | nil => simp [runPool, sumDeposits]
  | cons s ss ih =>
    cases s with
    | deposit a =>
      have h := ih (st.1 + a, st.2)
      simp [runPool, applyPoolStep, sumDeposits] at h ⊢
      omega
    | withdraw a =>
      by_cases hle : a ≤ st.1
      · have h := ih (st.1 - a, st.2)
        simp [runPool, applyPoolStep, hle, sumDeposits] at h ⊢
        omega
      · have h := ih (st.1, st.2)
        simp [runPool, applyPoolStep, hle, sumDeposits] at h ⊢
        omega
    | fee f =>
      by_cases hle : f ≤ st.1
      · have h := ih (st.1 - f, st.2 + f)
        simp [runPool, applyPoolStep, hle, sumDeposits] at h ⊢
        omega
      · have h := ih (st.1, st.2)
        simp [runPool, applyPoolStep, hle, sumDeposits] at h ⊢
        omega
    | badDebt bd =>
      have h := ih (st.1 - min bd st.1, st.2)
      simp [runPool, applyPoolStep, sumDeposits] at h ⊢
      omega

/-! ### 4. Pro-Rata Haircut, Senior Repayment & Exact Winner Payouts -/

theorem prorata_twoside_payout_sum_le (a b R : Nat) :
    min a (R * a / (a + b)) + min b (R * b / (a + b)) ≤ R := by
  by_cases hz : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact Nat.zero_le R
  · have hpos : 0 < a + b := Nat.pos_of_ne_zero hz
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc (min a (R * a / (a + b)) + min b (R * b / (a + b))) * (a + b)
        = min a (R * a / (a + b)) * (a + b) + min b (R * b / (a + b)) * (a + b) := Nat.add_mul _ _ _
      _ ≤ (R * a / (a + b)) * (a + b) + (R * b / (a + b)) * (a + b) :=
            Nat.add_le_add
              (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
              (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))
      _ ≤ R * a + R * b :=
            Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
      _ = R * (a + b) := (Nat.mul_add R a b).symm

theorem prorata_haircut_exact_when_solvent (a b R : Nat)
    (hPos : a + b > 0) (hSolv : a + b ≤ R) :
    min a (R * a / (a + b)) = a ∧ min b (R * b / (a + b)) = b := by
  have h1 : a ≤ R * a / (a + b) := by
    rw [Nat.le_div_iff_mul_le hPos]
    calc a * (a + b) = (a + b) * a := Nat.mul_comm a (a + b)
      _ ≤ R * a := Nat.mul_le_mul_right a hSolv
  have h2 : b ≤ R * b / (a + b) := by
    rw [Nat.le_div_iff_mul_le hPos]
    calc b * (a + b) = (a + b) * b := Nat.mul_comm b (a + b)
      _ ≤ R * b := Nat.mul_le_mul_right b hSolv
  exact ⟨Nat.min_eq_left h1, Nat.min_eq_left h2⟩

/-- Exact senior repayment + pot refill: `repay = min pay fronted`, `toPot = pay - repay`. -/
def seniorRepay (pay fronted : Nat) : Nat × Nat :=
  let r := min pay fronted
  (r, pay - r)

theorem seniorRepay_exact_conservation (pay fronted : Nat) :
    let (r, toPot) := seniorRepay pay fronted
    r + toPot = pay ∧ r ≤ fronted ∧ (toPot > 0 → fronted - r = 0) := by
  show min pay fronted + (pay - min pay fronted) = pay ∧
    min pay fronted ≤ fronted ∧
    (pay - min pay fronted > 0 → fronted - min pay fronted = 0)
  omega

/-- Exact winner payout when pot covers claim, else pro-rata share. -/
def exactWinnerPay (posPnl rPool totPnl : Nat) : Nat :=
  if rPool ≥ totPnl ∧ totPnl > 0 then posPnl
  else if totPnl = 0 then 0
  else posPnl * rPool / totPnl

theorem exactWinnerPay_le_posPnl_and_rPool (posPnl rPool totPnl : Nat)
    (hLe : posPnl ≤ totPnl) :
    exactWinnerPay posPnl rPool totPnl ≤ posPnl ∧
    exactWinnerPay posPnl rPool totPnl ≤ rPool := by
  unfold exactWinnerPay
  by_cases h1 : rPool ≥ totPnl ∧ totPnl > 0
  · simp only [h1, and_self, ite_true]
    exact ⟨Nat.le_refl _, Nat.le_trans hLe h1.1⟩
  · simp only [h1, ite_false]
    by_cases h2 : totPnl = 0
    · simp only [h2, ite_true]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · simp only [h2, ite_false]
      have htot : 0 < totPnl := Nat.pos_of_ne_zero h2
      have hlt : rPool < totPnl := Nat.lt_of_not_ge (fun hh => h1 ⟨hh, htot⟩)
      constructor
      · calc posPnl * rPool / totPnl
            ≤ posPnl * totPnl / totPnl :=
              Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt))
          _ = posPnl := Nat.mul_div_cancel _ htot
      · calc posPnl * rPool / totPnl
            ≤ totPnl * rPool / totPnl :=
              Nat.div_le_div_right (Nat.mul_le_mul_right _ hLe)
          _ = rPool := Nat.mul_div_cancel_left rPool htot

theorem exactWinnerPay_paid_in_full_when_covered (posPnl rPool totPnl : Nat)
    (hCov : totPnl ≤ rPool) (hPos : 0 < totPnl) :
    exactWinnerPay posPnl rPool totPnl = posPnl := by
  unfold exactWinnerPay
  rw [ite_eq_left ⟨hCov, hPos⟩]

theorem liq_fee_bounded_by_equity_when_below_mm (notional liqFeeBps eq : Nat) :
    let fee := min eq (notional * liqFeeBps / 10000)
    fee ≤ eq ∧ fee ≤ notional * liqFeeBps / 10000 := by
  intro fee
  exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem oracle_direction_up_credits_long_debits_short (pOld pNew kL kS : Nat)
    (_hUp : pOld ≤ pNew) (hKS : pNew - pOld ≤ kS) :
    let dp := pNew - pOld
    kL + dp ≥ kL ∧ kS - dp ≤ kS ∧ (kL + dp) + (kS - dp) = kL + kS := by
  intro dp
  omega

theorem matcher_fill_within_buy_limit (execPrice markPrice limitPrice qty feeBps : Nat)
    (hLim : execPrice ≤ limitPrice) (hMark : markPrice ≤ execPrice) :
    (execPrice - markPrice) * qty ≤ (limitPrice - markPrice) * qty ∧
    execPrice * qty * feeBps / 10000 ≤ limitPrice * qty * feeBps / 10000 := by
  constructor
  · exact Nat.mul_le_mul_right qty (by omega)
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right feeBps (Nat.mul_le_mul_right qty hLim))

/-! ### 5. CPAMM, Share-Pool, BPS Rounding & Liquidation Bounds -/

theorem mul_div_monotone_right (a b c d : Nat) (hbc : b ≤ c) :
    a * b / d ≤ a * c / d :=
  Nat.div_le_div_right (Nat.mul_le_mul_left a hbc)

theorem bps_floor_complementary_bound (total bps : Nat) (hBps : bps ≤ 10000) :
    total * bps / 10000 + total * (10000 - bps) / 10000 ≤ total := by
  have h1 : total * bps / 10000 * 10000 ≤ total * bps := Nat.div_mul_le_self _ _
  have h2 : total * (10000 - bps) / 10000 * 10000 ≤ total * (10000 - bps) := Nat.div_mul_le_self _ _
  have hle : total * bps ≤ total * 10000 := Nat.mul_le_mul_left _ hBps
  have h3 : total * bps + total * (10000 - bps) = total * 10000 := by
    rw [Nat.mul_sub]; omega
  omega

theorem bps_ceil_plus_floor_ge (total bps : Nat) (hBps : bps ≤ 10000) :
    total ≤ (total * bps + 9999) / 10000 + (total * (10000 - bps) + 9999) / 10000 := by
  have hadd : bps + (10000 - bps) = 10000 := by omega
  have hsum : total * bps + total * (10000 - bps) = total * 10000 := by
    rw [← Nat.mul_add, hadd]
  omega

theorem cpamm_k_nondecreasing_exact_in (x y dx : Nat) (_hPos : x + dx > 0) :
    let dy := y * dx / (x + dx)
    x * y ≤ (x + dx) * (y - dy) := by
  intro dy
  have hB : (x + dx) * dy ≤ y * dx := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (y * dx) (x + dx)
  have hA : (x + dx) * y = x * y + y * dx := by
    rw [Nat.add_mul, Nat.mul_comm dx y]
  rw [Nat.mul_sub]
  omega

theorem cpamm_k_nondecreasing_with_fee_bps (x y dx feeBps : Nat)
    (hFee : feeBps ≤ 10000) (hPos : x + dx * (10000 - feeBps) / 10000 > 0) :
    let dxNet := dx * (10000 - feeBps) / 10000
    let dy := y * dxNet / (x + dxNet)
    x * y ≤ (x + dx) * (y - dy) := by
  intro dxNet dy
  have hdx : dxNet ≤ dx := by
    have h1 : dx * (10000 - feeBps) ≤ dx * 10000 := Nat.mul_le_mul_left dx (by omega)
    have h2 : dx * 10000 / 10000 = dx := Nat.mul_div_cancel dx (by omega)
    have h3 : dx * (10000 - feeBps) / 10000 ≤ dx * 10000 / 10000 := Nat.div_le_div_right h1
    omega
  have hstep1 : x * y ≤ (x + dxNet) * (y - dy) := cpamm_k_nondecreasing_exact_in x y dxNet hPos
  have hstep2 : (x + dxNet) * (y - dy) ≤ (x + dx) * (y - dy) :=
    Nat.mul_le_mul_right (y - dy) (by omega)
  exact Nat.le_trans hstep1 hstep2

theorem share_mint_floor_no_inflation_profit (amt S A : Nat) (_hA : A > 0) :
    (amt * S / A) * A ≤ amt * S :=
  Nat.div_mul_le_self (amt * S) A

theorem share_price_nondecreasing_on_deposit (amt S A : Nat) (_hA : A > 0) :
    let minted := amt * S / A
    A * (S + minted) ≤ (A + amt) * S := by
  intro minted
  have h : A * minted ≤ amt * S := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (amt * S) A
  calc A * (S + minted) = A * S + A * minted := Nat.mul_add A S minted
    _ ≤ A * S + amt * S := Nat.add_le_add_left h _
    _ = (A + amt) * S := (Nat.add_mul A amt S).symm

theorem share_price_nondecreasing_on_redeem (sh S A : Nat) (_hS : S > 0) (_hLe : sh ≤ S) :
    let out := sh * A / S
    A * (S - sh) ≤ (A - out) * S := by
  intro out
  have h1 : out * S ≤ A * sh := by
    rw [Nat.mul_comm A sh]
    exact Nat.div_mul_le_self (sh * A) S
  calc A * (S - sh) = A * S - A * sh := Nat.mul_sub A S sh
    _ ≤ A * S - out * S := Nat.sub_le_sub_left h1 (A * S)
    _ = (A - out) * S := (Nat.sub_mul A out S).symm

theorem share_redeem_roundtrip_le_deposit (amt S A : Nat) (_hS : S > 0) (_hA : A > 0) :
    let minted := amt * S / A
    minted * (A + amt) / (S + minted) ≤ amt := by
  intro minted
  apply Nat.div_le_of_le_mul
  have h1 : minted * A ≤ amt * S := Nat.div_mul_le_self (amt * S) A
  calc minted * (A + amt) = minted * A + minted * amt := Nat.mul_add minted A amt
    _ ≤ amt * S + minted * amt := Nat.add_le_add_right h1 (minted * amt)
    _ = (S + minted) * amt := by rw [Nat.add_mul, Nat.mul_comm amt S]

theorem liquidation_bonus_capped_by_collateral (debt bonusBps coll : Nat) :
    let seize := min coll (debt + debt * bonusBps / 10000)
    seize ≤ coll ∧ (debt + debt * bonusBps / 10000 ≤ coll → debt ≤ seize) := by
  intro seize
  refine ⟨Nat.min_le_left _ _, fun h => ?_⟩
  show debt ≤ min coll (debt + debt * bonusBps / 10000)
  rw [Nat.min_eq_right h]
  exact Nat.le_add_right debt _

/-! ### 6. Ceiling Division, Token-2022 Fee, Dutch Auction, Linear Interest & Escrow -/

/-- Ceiling integer division `⌈a / b⌉` for `Nat` (`0` when `b = 0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

theorem ceilDiv_mul_ge (a b : Nat) (hb : b > 0) :
    a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  rw [ite_eq_right (Nat.ne_of_gt hb)]
  have h := Nat.lt_mul_div_succ (a + b - 1) hb
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [Nat.mul_comm ((a + b - 1) / b) b]
  omega

theorem ceilDiv_exact_mul (k b : Nat) (hb : b > 0) :
    ceilDiv (k * b) b = k := by
  unfold ceilDiv
  rw [ite_eq_right (Nat.ne_of_gt hb)]
  have h1 : k * b ≤ k * b + b - 1 := by omega
  have h2 : k * b + b - 1 < b * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b k]
    omega
  have hlt : (k * b + b - 1) / b < k + 1 := Nat.div_lt_of_lt_mul h2
  have hge : k ≤ (k * b + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr h1
  omega

theorem ceilDiv_le_div_succ (a b : Nat) (hb : b > 0) :
    ceilDiv a b ≤ a / b + 1 := by
  unfold ceilDiv
  rw [ite_eq_right (Nat.ne_of_gt hb), ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb]
  have h := Nat.lt_mul_div_succ a hb
  have h2 : (a / b + 1).succ * b = b * (a / b + 1) + b := by
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b + 1) b]
  omega

theorem ceilDiv_monotone_left (a1 a2 b : Nat) (h : a1 ≤ a2) :
    ceilDiv a1 b ≤ ceilDiv a2 b := by
  unfold ceilDiv
  split
  · exact Nat.le_refl 0
  · exact Nat.div_le_div_right (by omega)

/-- Token-2022 withheld transfer fee: `⌈amt * feeBps / 10000⌉` capped by `maxFee` and `amt`. -/
def token2022Fee (amt feeBps maxFee : Nat) : Nat :=
  min amt (min maxFee (ceilDiv (amt * feeBps) 10000))

theorem token2022_fee_le_maxFee_and_amt (amt feeBps maxFee : Nat) :
    token2022Fee amt feeBps maxFee ≤ amt ∧ token2022Fee amt feeBps maxFee ≤ maxFee :=
  ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)⟩

theorem token2022_net_plus_fee_eq_amt (amt feeBps maxFee : Nat) :
    (amt - token2022Fee amt feeBps maxFee) + token2022Fee amt feeBps maxFee = amt :=
  Nat.sub_add_cancel (Nat.min_le_left _ _)

theorem token2022_fee_zero_when_bps_zero (amt maxFee : Nat) :
    token2022Fee amt 0 maxFee = 0 := by
  have h : ceilDiv (amt * 0) 10000 = 0 := by simp [ceilDiv]
  simp only [token2022Fee, h]
  rw [Nat.min_eq_right (Nat.zero_le maxFee), Nat.min_eq_right (Nat.zero_le amt)]

/-- Linear Dutch auction price decaying from `startPrice` to `endPrice` over `[startSlot, startSlot + dur]`. -/
def dutchPrice (startPrice endPrice startSlot dur slot : Nat) : Nat :=
  if dur = 0 || slot ≥ startSlot + dur then endPrice
  else if slot ≤ startSlot then startPrice
  else startPrice - (startPrice - endPrice) * (slot - startSlot) / dur

theorem dutchPrice_bounds (startPrice endPrice startSlot dur slot : Nat)
    (hOrder : endPrice ≤ startPrice) :
    endPrice ≤ dutchPrice startPrice endPrice startSlot dur slot ∧
    dutchPrice startPrice endPrice startSlot dur slot ≤ startPrice := by
  unfold dutchPrice
  by_cases hdur : dur = 0
  · simp only [hdur, decide_true, Bool.true_or, ite_true]
    exact ⟨Nat.le_refl endPrice, hOrder⟩
  · by_cases hslot : slot ≥ startSlot + dur
    · simp only [hdur, hslot, decide_false, decide_true, Bool.false_or, ite_true]
      exact ⟨Nat.le_refl endPrice, hOrder⟩
    · by_cases hle : slot ≤ startSlot
      · simp only [hdur, hslot, hle, decide_false, Bool.false_or, Bool.false_eq_true, ite_false, ite_true]
        exact ⟨hOrder, Nat.le_refl startPrice⟩
      · simp only [hdur, hslot, hle, decide_false, Bool.false_or, Bool.false_eq_true, ite_false]
        refine ⟨?_, Nat.sub_le _ _⟩
        have h1 : (slot - startSlot) * (startPrice - endPrice) ≤ dur * (startPrice - endPrice) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (startPrice - endPrice) * (slot - startSlot) / dur ≤ startPrice - endPrice := by
          apply Nat.div_le_of_le_mul
          rw [Nat.mul_comm]
          exact h1
        omega

theorem dutchPrice_antitone_in_slot (startPrice endPrice startSlot dur s1 s2 : Nat)
    (hOrder : endPrice ≤ startPrice) (hs : s1 ≤ s2) :
    dutchPrice startPrice endPrice startSlot dur s2 ≤
    dutchPrice startPrice endPrice startSlot dur s1 := by
  by_cases hdur : dur = 0
  · simp [dutchPrice, hdur]
  · by_cases h2hi : s2 ≥ startSlot + dur
    · have h2eq : dutchPrice startPrice endPrice startSlot dur s2 = endPrice := by
        simp [dutchPrice, hdur, h2hi]
      rw [h2eq]
      exact (dutchPrice_bounds startPrice endPrice startSlot dur s1 hOrder).1
    · have h1hi : ¬ (s1 ≥ startSlot + dur) := by omega
      by_cases h1lo : s1 ≤ startSlot
      · have h1eq : dutchPrice startPrice endPrice startSlot dur s1 = startPrice := by
          simp [dutchPrice, hdur, h1hi, h1lo]
        rw [h1eq]
        exact (dutchPrice_bounds startPrice endPrice startSlot dur s2 hOrder).2
      · have h2lo : ¬ (s2 ≤ startSlot) := by omega
        simp only [dutchPrice, hdur, h1hi, h2hi, h1lo, h2lo, decide_false, Bool.false_or, ite_false]
        have hmul : (startPrice - endPrice) * (s1 - startSlot) ≤
            (startPrice - endPrice) * (s2 - startSlot) :=
          Nat.mul_le_mul_left _ (by omega)
        exact Nat.sub_le_sub_left (Nat.div_le_div_right hmul) startPrice

/-- Constant-rate linear interest accrual: `debt + ⌊debt * rateBps * dt / (10000 * yearSec)⌋`. -/
def accrueLinear (debt rateBps dt yearSec : Nat) : Nat :=
  debt + debt * rateBps * dt / (10000 * yearSec)

theorem accrueLinear_ge_principal (debt rateBps dt yearSec : Nat) :
    debt ≤ accrueLinear debt rateBps dt yearSec :=
  Nat.le_add_right debt _

theorem accrueLinear_monotone_dt (debt rateBps dt1 dt2 yearSec : Nat) (hdt : dt1 ≤ dt2) :
    accrueLinear debt rateBps dt1 yearSec ≤ accrueLinear debt rateBps dt2 yearSec :=
  Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hdt)) debt

theorem accrueLinear_subadditive_dt (debt rateBps dt1 dt2 yearSec : Nat) :
    debt + debt * rateBps * dt1 / (10000 * yearSec) + debt * rateBps * dt2 / (10000 * yearSec) ≤
    accrueLinear debt rateBps (dt1 + dt2) yearSec := by
  unfold accrueLinear
  by_cases hz : 10000 * yearSec = 0
  · have hy : yearSec = 0 := by omega
    subst hy
    simp [Nat.div_zero]
  · have hpos : 0 < 10000 * yearSec := Nat.pos_of_ne_zero hz
    have h1 := Nat.div_mul_le_self (debt * rateBps * dt1) (10000 * yearSec)
    have h2 := Nat.div_mul_le_self (debt * rateBps * dt2) (10000 * yearSec)
    have h3 : debt * rateBps * (dt1 + dt2) = debt * rateBps * dt1 + debt * rateBps * dt2 :=
      Nat.mul_add _ _ _
    rw [Nat.add_assoc]
    apply Nat.add_le_add_left
    rw [Nat.le_div_iff_mul_le hpos, h3, Nat.add_mul]
    exact Nat.add_le_add h1 h2

/-- Abstract multi-user escrow ledger step. -/
inductive EscrowStep where
  | fund (amt : Nat)
  | release (amt : Nat)
  | refund (amt : Nat)
  deriving Repr, DecidableEq

def applyEscrow (locked released refunded : Nat) : EscrowStep → Nat × Nat × Nat
  | .fund a => (locked + a, released, refunded)
  | .release a => if a ≤ locked then (locked - a, released + a, refunded) else (locked, released, refunded)
  | .refund a => if a ≤ locked then (locked - a, released, refunded + a) else (locked, released, refunded)

def runEscrow : Nat × Nat × Nat → List EscrowStep → Nat × Nat × Nat
  | st, [] => st
  | st, s :: ss => runEscrow (applyEscrow st.1 st.2.1 st.2.2 s) ss

def totalFunded : List EscrowStep → Nat
  | [] => 0
  | .fund a :: ss => a + totalFunded ss
  | _ :: ss => totalFunded ss

theorem escrow_conservation_trace (st : Nat × Nat × Nat) (ss : List EscrowStep) :
    let r := runEscrow st ss
    r.1 + r.2.1 + r.2.2 = st.1 + st.2.1 + st.2.2 + totalFunded ss := by
  induction ss generalizing st with
  | nil => simp [runEscrow, totalFunded]
  | cons s ss ih =>
    intro r
    change (runEscrow (applyEscrow st.1 st.2.1 st.2.2 s) ss).1 +
      (runEscrow (applyEscrow st.1 st.2.1 st.2.2 s) ss).2.1 +
      (runEscrow (applyEscrow st.1 st.2.1 st.2.2 s) ss).2.2 =
      st.1 + st.2.1 + st.2.2 + totalFunded (s :: ss)
    rw [ih (applyEscrow st.1 st.2.1 st.2.2 s)]
    cases s with
    | fund a => simp only [applyEscrow, totalFunded]; omega
    | release a =>
      simp only [applyEscrow, totalFunded]
      by_cases h : a ≤ st.1 <;> simp [h] <;> omega
    | refund a =>
      simp only [applyEscrow, totalFunded]
      by_cases h : a ≤ st.1 <;> simp [h] <;> omega

theorem escrow_released_refunded_monotone_trace (st : Nat × Nat × Nat) (ss : List EscrowStep) :
    st.2.1 ≤ (runEscrow st ss).2.1 ∧ st.2.2 ≤ (runEscrow st ss).2.2 := by
  induction ss generalizing st with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons s ss ih =>
    have hstep : st.2.1 ≤ (applyEscrow st.1 st.2.1 st.2.2 s).2.1 ∧
        st.2.2 ≤ (applyEscrow st.1 st.2.1 st.2.2 s).2.2 := by
      cases s with
      | fund _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | release a =>
        simp only [applyEscrow]
        by_cases h : a ≤ st.1 <;> simp [h]
      | refund a =>
        simp only [applyEscrow]
        by_cases h : a ≤ st.1 <;> simp [h]
    have hrest := ih (applyEscrow st.1 st.2.1 st.2.2 s)
    exact ⟨Nat.le_trans hstep.1 hrest.1, Nat.le_trans hstep.2 hrest.2⟩

theorem health_factor_preserved_by_repay (collVal debt repay ltvBps : Nat)
    (hHealthy : debt * 10000 ≤ collVal * ltvBps) :
    (debt - repay) * 10000 ≤ collVal * ltvBps :=
  Nat.le_trans (Nat.mul_le_mul_right 10000 (Nat.sub_le debt repay)) hHealthy

/-! ### 7. Bonding Curves, Kinked Lending Rates & Oracle Freshness/Confidence -/

/-- Constant-product bonding curve `(vSol, vTok)` buy: `⌊vTok * dx / (vSol + dx)⌋`. -/
def bondBuyOut (vSol vTok dx : Nat) : Nat :=
  vTok * dx / (vSol + dx)

/-- Constant-product bonding curve sell: `⌊vSol * dy / (vTok + dy)⌋`. -/
def bondSellOut (vSol vTok dy : Nat) : Nat :=
  vSol * dy / (vTok + dy)

theorem bondBuyOut_lt_vTok (vSol vTok dx : Nat) (hSol : vSol > 0) (hTok : vTok > 0) :
    bondBuyOut vSol vTok dx < vTok := by
  unfold bondBuyOut
  have h1 : vTok * dx < vTok * (vSol + dx) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left hSol) hTok
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h1

theorem bondBuyOut_monotone_dx (vSol vTok dx1 dx2 : Nat) (h : dx1 ≤ dx2) :
    bondBuyOut vSol vTok dx1 ≤ bondBuyOut vSol vTok dx2 := by
  unfold bondBuyOut
  by_cases h0 : vSol + dx1 = 0
  · have hdx1 : dx1 = 0 := by omega
    have hvsol : vSol = 0 := by omega
    simp [hdx1, hvsol]
  · have hcross : vTok * dx1 * (vSol + dx2) ≤ vTok * dx2 * (vSol + dx1) := by
      have h4 : vTok * dx1 * vSol ≤ vTok * dx2 * vSol :=
        Nat.mul_le_mul_right vSol (Nat.mul_le_mul_left vTok h)
      have h5 : vTok * dx1 * dx2 = vTok * dx2 * dx1 := Nat.mul_right_comm _ _ _
      rw [Nat.mul_add, Nat.mul_add]
      omega
    have h1 : vTok * dx1 / (vSol + dx1) * (vSol + dx1) ≤ vTok * dx1 := Nat.div_mul_le_self _ _
    have h2 : vTok * dx1 / (vSol + dx1) * (vSol + dx1) * (vSol + dx2)
        ≤ vTok * dx2 * (vSol + dx1) := Nat.le_trans (Nat.mul_le_mul_right _ h1) hcross
    rw [Nat.mul_right_comm] at h2
    have h5 : vTok * dx1 / (vSol + dx1) * (vSol + dx2) ≤ vTok * dx2 :=
      Nat.le_of_mul_le_mul_right h2 (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h5

theorem bondSellOut_lt_vSol (vSol vTok dy : Nat) (hSol : vSol > 0) (hTok : vTok > 0) :
    bondSellOut vSol vTok dy < vSol := by
  unfold bondSellOut
  have h1 : dy < vTok + dy := by omega
  have h2 : vSol * dy < (vTok + dy) * vSol := by
    calc vSol * dy < vSol * (vTok + dy) := Nat.mul_lt_mul_of_pos_left h1 hSol
      _ = (vTok + dy) * vSol := Nat.mul_comm _ _
  exact Nat.div_lt_of_lt_mul h2

theorem bondBuySell_roundtrip_no_profit (vSol vTok dx : Nat) (_hSol : vSol > 0) (_hTok : vTok > 0) :
    let dy := bondBuyOut vSol vTok dx
    bondSellOut (vSol + dx) (vTok - dy) dy ≤ dx := by
  intro dy
  have hdyTok : dy ≤ vTok := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (vSol + dx) vTok]
    exact Nat.mul_le_mul_left vTok (Nat.le_add_left dx vSol)
  have hden : vTok - dy + dy = vTok := Nat.sub_add_cancel hdyTok
  have hkey : dy * (vSol + dx) ≤ vTok * dx := Nat.div_mul_le_self (vTok * dx) (vSol + dx)
  show (vSol + dx) * dy / (vTok - dy + dy) ≤ dx
  rw [hden]
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm (vSol + dx) dy]
  exact hkey

/-- Kinked lending utilization rate (in bps, capped at `10000`). -/
def utilBps (borrows total : Nat) : Nat :=
  if total = 0 then 0 else min 10000 (borrows * 10000 / total)

theorem utilBps_le_10000 (borrows total : Nat) :
    utilBps borrows total ≤ 10000 := by
  unfold utilBps
  split <;> omega

theorem utilBps_monotone_borrows (b1 b2 total : Nat) (h : b1 ≤ b2) :
    utilBps b1 total ≤ utilBps b2 total := by
  unfold utilBps
  by_cases ht : total = 0
  · simp [ht]
  · simp only [ht, ite_false]
    have hxy := Nat.div_le_div_right (c := total) (Nat.mul_le_mul_right 10000 h)
    exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) hxy⟩

theorem utilBps_antitone_total (borrows t1 t2 : Nat) (ht1 : t1 > 0) (h : t1 ≤ t2) :
    utilBps borrows t2 ≤ utilBps borrows t1 := by
  have ht2 : t2 > 0 := Nat.lt_of_lt_of_le ht1 h
  have hdiv : borrows * 10000 / t2 ≤ borrows * 10000 / t1 := by
    rw [Nat.le_div_iff_mul_le ht1]
    calc (borrows * 10000 / t2) * t1
        ≤ (borrows * 10000 / t2) * t2 := Nat.mul_le_mul_left _ h
      _ ≤ borrows * 10000 := Nat.div_mul_le_self _ _
  unfold utilBps
  rw [ite_eq_right (Nat.ne_of_gt ht2), ite_eq_right (Nat.ne_of_gt ht1)]
  omega

/-- Kinked borrow rate (in bps): `base + slope1` up to `kink`, `+ slope2` above `kink`. -/
def kinkBorrowRate (base s1 s2 kink u : Nat) : Nat :=
  if u ≤ kink then base + u * s1 / 10000
  else base + kink * s1 / 10000 + (u - kink) * s2 / 10000

theorem kinkBorrowRate_ge_base (base s1 s2 kink u : Nat) :
    base ≤ kinkBorrowRate base s1 s2 kink u := by
  unfold kinkBorrowRate
  split <;> omega

theorem kinkBorrowRate_monotone_u (base s1 s2 kink u1 u2 : Nat) (hu : u1 ≤ u2) :
    kinkBorrowRate base s1 s2 kink u1 ≤ kinkBorrowRate base s1 s2 kink u2 := by
  unfold kinkBorrowRate
  by_cases h1 : u1 ≤ kink
  · by_cases h2 : u2 ≤ kink
    · simp only [h1, h2, ite_true]
      exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right s1 hu)) _
    · simp only [h1, h2, ite_true, ite_false]
      have h3 := Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_right s1 h1)
      exact Nat.le_trans (Nat.add_le_add_left h3 _) (Nat.le_add_right _ _)
  · have h2 : ¬ u2 ≤ kink := fun hh => h1 (Nat.le_trans hu hh)
    simp only [h1, h2, ite_false]
    have hsub := Nat.mul_le_mul_right s2 (Nat.sub_le_sub_right hu kink)
    exact Nat.add_le_add_left (Nat.div_le_div_right hsub) _

/-- Oracle staleness predicate: published slot is within `maxAge` slots of `nowSlot`. -/
def oracleFresh (nowSlot pubSlot maxAge : Nat) : Prop :=
  pubSlot ≤ nowSlot ∧ nowSlot - pubSlot ≤ maxAge

/-- Oracle confidence-band predicate: positive price and `conf / price ≤ maxConfBps / 10000`. -/
def oracleConfOk (price conf maxConfBps : Nat) : Prop :=
  price > 0 ∧ conf * 10000 ≤ price * maxConfBps

theorem oracleFresh_monotone_maxAge (nowSlot pubSlot a1 a2 : Nat)
    (hf : oracleFresh nowSlot pubSlot a1) (ha : a1 ≤ a2) :
    oracleFresh nowSlot pubSlot a2 :=
  ⟨hf.1, Nat.le_trans hf.2 ha⟩

theorem oracleConfOk_implies_lower_bound_pos (price conf maxConfBps : Nat)
    (hok : oracleConfOk price conf maxConfBps) (hBps : maxConfBps < 10000) :
    conf < price := by
  have h2 : price * maxConfBps < price * 10000 := Nat.mul_lt_mul_of_pos_left hBps hok.1
  have h3 : conf * 10000 < price * 10000 := Nat.lt_of_le_of_lt hok.2 h2
  exact Nat.lt_of_mul_lt_mul_right h3

end LeanSVM.Verify.WaterfallAlgebra

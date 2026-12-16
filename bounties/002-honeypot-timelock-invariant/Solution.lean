/-!
# Bounty 002: Honeypot Timelock Invariant

Specification reference: `SPEC.md` §2 (`Vault.unlock_slot`),
§3.2 (`Withdraw` step 4), and §4 (`Locked = 6005`).

A valid submission in `Solution.lean` must either:
1. Prove `HoneypotTimelockInvariant.Statement` (formal invariant proof), OR
2. Prove `¬ HoneypotTimelockInvariant.Statement` (machine-checked counterexample / refutation),

using `0 sorry`, `0 admit`, and only the standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Ratum.Bounties.HoneypotTimelockInvariant

/-- Permanent honeypot sentinel (`u64::MAX`). -/
def u64Max : UInt64 := 0xffffffffffffffff

/-- Timelock gate executed during `Withdraw` (SPEC.md §3.2 step 4). -/
def timelockAllowsWithdraw (unlockSlot clockSlot : UInt64) : Bool :=
  unlockSlot == 0 || decide (clockSlot ≥ unlockSlot)

/--
Target theorem statement:
1. For any vault with `unlockSlot > 0`, if `clockSlot < unlockSlot`, then
   `timelockAllowsWithdraw` returns `false` (triggering error 6005 `Locked`).
2. In a permanent honeypot (`unlockSlot = u64::MAX`), for every strictly
   smaller slot `clockSlot < u64::MAX`, `timelockAllowsWithdraw` returns `false`.
-/
def Statement : Prop :=
  (∀ (unlockSlot clockSlot : UInt64),
    clockSlot < unlockSlot →
      timelockAllowsWithdraw unlockSlot clockSlot = false) ∧
  (∀ (clockSlot : UInt64),
    clockSlot < u64Max →
      timelockAllowsWithdraw u64Max clockSlot = false)

/-- Claimants instantiate this structure in `Solution.lean` without `sorry`. -/
structure Claim where
  honeypot_locked_before_unlock_slot : Statement

end Ratum.Bounties.HoneypotTimelockInvariant
namespace Ratum.Bounties.HoneypotTimelockInvariant

private theorem locked_of_lt {unlockSlot clockSlot : UInt64}
    (hlt : clockSlot < unlockSlot) :
    timelockAllowsWithdraw unlockSlot clockSlot = false := by
  unfold timelockAllowsWithdraw
  have h1 : ¬ (clockSlot ≥ unlockSlot) := UInt64.not_le.mpr hlt
  have h2 : unlockSlot ≠ 0 := by
    intro hu
    subst hu
    exact UInt64.not_lt.mpr UInt64.zero_le hlt
  simp [h1, h2]

theorem solution : Statement :=
  ⟨fun _ _ hlt => locked_of_lt hlt, fun _ hlt => locked_of_lt hlt⟩

def claim : Claim := ⟨solution⟩

end Ratum.Bounties.HoneypotTimelockInvariant

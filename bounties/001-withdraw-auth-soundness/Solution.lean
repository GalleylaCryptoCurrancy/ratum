/-!
# Bounty 001: Withdraw Authorization Soundness

Specification reference: `SPEC.md` §3.2 (`Withdraw`) and §4 (Error codes 6003, 6004).

A valid submission in `Solution.lean` must either:
1. Prove `WithdrawAuthSoundness.Statement` (formal soundness proof), OR
2. Prove `¬ WithdrawAuthSoundness.Statement` (machine-checked counterexample / refutation),

using `0 sorry`, `0 admit`, and only the standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Ratum.Bounties.WithdrawAuthSoundness

/-- 32-byte Solana public key model (matches `SPEC.md` §2). -/
abbrev Pubkey := ByteArray

/-- Abstract model of a decoded 81-byte `Vault` (SPEC.md §2). -/
structure VaultModel where
  disc         : UInt64
  authority    : Pubkey
  tokenAccount : Pubkey
  unlockSlot   : UInt64
  bump         : UInt8

/-- Inputs inspected by the `Withdraw` authorization gate (SPEC.md §3.2). -/
structure WithdrawAuthInput where
  programId      : Pubkey
  vaultOwner     : Pubkey
  vaultDataLen   : Nat
  vault          : VaultModel
  signerKey      : Pubkey
  signerIsSigner : Bool
  amount         : UInt64

/-- Expected `RATUM002` discriminator (`0x3230304d55544152`). -/
def vaultDiscriminator : UInt64 := 0x3230304d55544152

/-- Pure authorization predicate corresponding to SPEC.md §3.2 steps 1-3. -/
def withdrawAuthChecks (inp : WithdrawAuthInput) : Bool :=
  (inp.amount != 0) &&
  (inp.vaultOwner == inp.programId) &&
  (inp.vaultDataLen == 81) &&
  (inp.vault.disc == vaultDiscriminator) &&
  inp.signerIsSigner &&
  (inp.signerKey == inp.vault.authority)

/--
Target theorem statement:
Whenever `withdrawAuthChecks` accepts an input, the caller MUST be a signer,
their key MUST equal `vault.authority`, the vault account MUST be owned by
`programId` with length 81 and discriminator `RATUM002`, and `amount > 0`.
-/
def Statement : Prop :=
  ∀ (inp : WithdrawAuthInput),
    withdrawAuthChecks inp = true →
      inp.signerIsSigner = true ∧
      inp.signerKey = inp.vault.authority ∧
      inp.vaultOwner = inp.programId ∧
      inp.vaultDataLen = 81 ∧
      inp.vault.disc = vaultDiscriminator ∧
      inp.amount ≠ 0

/-- Claimants instantiate this structure in `Solution.lean` without `sorry`. -/
structure Claim where
  withdraw_requires_authority_signer : Statement

end Ratum.Bounties.WithdrawAuthSoundness
namespace Ratum.Bounties.WithdrawAuthSoundness

private theorem pubkey_eq_of_beq {a b : Pubkey} (h : (a == b) = true) : a = b := by
  have h2 : a.data == b.data := h
  have h3 : a.data = b.data := by
    simp only [beq_iff_eq] at h2
    exact h2
  cases a; cases b; simp at h3 ⊢; exact h3

theorem solution : Statement := by
  intro inp h
  unfold withdrawAuthChecks at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hamt, howner⟩, hlen⟩, hdisc⟩, hsigner⟩, hkey⟩ := h
  exact ⟨hsigner, pubkey_eq_of_beq hkey, pubkey_eq_of_beq howner, hlen, hdisc, hamt⟩

def claim : Claim := ⟨solution⟩

end Ratum.Bounties.WithdrawAuthSoundness

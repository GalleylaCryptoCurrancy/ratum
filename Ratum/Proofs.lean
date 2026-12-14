/-
  Ratum.Proofs — Irreducible 7-Theorem End-to-End Formal Verification Surface
  (1 file, complete proofs, 0 gaps, 0 unconstrained existentials, strictly
  standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`):

    1. `entrypoint_only_init_or_withdraw` — Exhaustive 2-way entrypoint dispatch
    2. `withdraw_end_to_end`              — Full `handleWithdraw` memory continuity,
                                            auth, timelock, conservation, PDA & CPI binding
    3. `honeypot_unwithdrawable`          — Permanent honeypot (`unlock_slot = UInt64.max`)
    4. `init_end_to_end`                  — Full `handleInit` auth, program pinning,
                                            non-reinit, zero-backdoor token check,
                                            canonical PDA, 81-byte allocation & `Vault.write`
    5. `vault_write_exact_readback`       — Exact 81-byte `Vault.write` readback +
                                            complete memory frame isolation
    6. `token_transfer_wire_exact`        — Exact 9-byte SPL Token `Transfer` wire payload
                                            (tag `3` + LE `u64` `amount`) into `Cpi.invoke`
    7. `pda_seeds_injective`              — Zero cross-vault PDA seed concatenation collisions
-/
import LeanSVM.Verify.Specs
import Ratum.Layout
import Ratum.Instructions.InitVault
import Ratum.Instructions.Withdraw
import Ratum.Entry

namespace Ratum.Proofs

open LeanSVM LeanSVM.Verify
open Ratum.Core Ratum.Vault Ratum.Instructions

/-! ### Private Read-Only & Step Helpers -/

private theorem vaultThrow_not_ok {α : Type} (code : UInt64) (s : SvmState) (a : α) (s' : SvmState) :
    (VaultErr.throw code : SolanaM α) s ≠ .ok a s' := by
  intro h
  unfold VaultErr.throw at h
  obtain ⟨_, _, _, h2⟩ := (bind_ok_iff _ _ a s s').mp h
  exact absurd h2 (by simp [SolanaM.fail])

private theorem vaultRequire_ok {cond : Bool} {code : UInt64} {s s' : SvmState}
    (h : VaultErr.require cond code s = .ok () s') :
    cond = true ∧ s' = s := by
  cases cond with
  | false => exact absurd h (vaultThrow_not_ok code s () s')
  | true => simp [VaultErr.require, pure, SolanaM.pure] at h; exact ⟨rfl, h.symm⟩

private theorem ctx_ixPtr_ok {ctx : Ctx} {p : Ptr} {s s' : SvmState}
    (h : Ctx.ixPtr ctx s = .ok p s') : s' = s :=
  ((loadU64_ok_iff ctx 8 p s s').mp h).2

private theorem ctx_ixLen_ok {ctx : Ctx} {n : UInt64} {s s' : SvmState}
    (h : Ctx.ixLen ctx s = .ok n s') : s' = s :=
  ((loadU64_ok_iff ctx 16 n s s').mp h).2

private theorem ctx_programId_ok {ctx : Ctx} {p : Ptr} {s s' : SvmState}
    (h : Ctx.programId ctx s = .ok p s') : s' = s :=
  ((loadU64_ok_iff ctx 24 p s s').mp h).2

private theorem ctx_acc_ok {ctx : Ctx} {i : UInt64} {acc : AccountView} {s s' : SvmState}
    (h : Ctx.acc ctx i s = .ok acc s') : s' = s := by
  unfold Ctx.acc at h
  obtain ⟨n, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 : s1 = s := ((loadU64_ok_iff ctx 0 n s s1).mp h1).2
  subst s1
  by_cases hlt : i < n
  · simp only [hlt, ↓reduceIte] at h2
    exact ((loadU64_ok_iff ctx (32 + i * 8) acc s s').mp h2).2
  · simp only [hlt, ↓reduceIte] at h2
    exact absurd h2 (by simp [SolanaM.fail])

private theorem ctx_discriminator_ok {ctx : Ctx} {d : UInt64} {s s' : SvmState}
    (h : Ctx.discriminator ctx s = .ok d s') : s' = s := by
  unfold Ctx.discriminator at h
  obtain ⟨len, s1, hLen, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := ctx_ixLen_ok hLen; subst s1
  obtain ⟨_, s2, hReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨_, hs2⟩ := vaultRequire_ok hReq; subst s2
  obtain ⟨p, s3, hPtr, hLoad⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs3 := ctx_ixPtr_ok hPtr; subst s3
  exact ((loadU64_ok_iff p 0 d s s').mp hLoad).2

private theorem args_requireExactLen_ok {ctx : Ctx} {expected : UInt64} {s s' : SvmState}
    (h : Args.requireExactLen ctx expected s = .ok () s') : s' = s := by
  unfold Args.requireExactLen at h
  obtain ⟨len, s1, hLen, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := ctx_ixLen_ok hLen; subst s1
  cases hne : (len != expected) with
  | true =>
    simp only [hne, ↓reduceIte] at h
    exact absurd h (vaultThrow_not_ok _ _ _ _)
  | false =>
    simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at h
    exact h.2

private theorem args_u64_ok {ctx : Ctx} {off v : UInt64} {s s' : SvmState}
    (h : Args.u64 ctx off s = .ok v s') : s' = s := by
  unfold Args.u64 Args.base at h
  obtain ⟨base, s1, hBase, hLoad⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨p, s2, hPtr, hPure⟩ := (bind_ok_iff _ _ _ _ _).mp hBase
  have hs2 := ctx_ixPtr_ok hPtr; subst s2
  have ⟨_, hs1⟩ := (pure_ok_iff (p + 8) base s s1).mp hPure; subst s1
  exact ((loadU64_ok_iff base off v s s').mp hLoad).2

private theorem eqWords_ok {p w0 w1 w2 w3 : UInt64} {b : Bool} {s s' : SvmState}
    (h : Ids.eqWords p w0 w1 w2 w3 s = .ok b s') : s' = s := by
  unfold Ids.eqWords at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := ((loadU64_ok_iff p 0 _ s s1).mp h1).2; subst s1
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 := ((loadU64_ok_iff p 8 _ s s2).mp h2).2; subst s2
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs3 := ((loadU64_ok_iff p 16 _ s s3).mp h3).2; subst s3
  obtain ⟨_, s4, h4, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs4 := ((loadU64_ok_iff p 24 _ s s4).mp h4).2; subst s4
  exact ((pure_ok_iff _ b s s').mp h5).2

private theorem isSigner_state_eq {acc : AccountView} {b : Bool} {s s' : SvmState}
    (h : Account.isSigner acc s = .ok b s') : s' = s := by
  unfold Account.isSigner AccountView.isSigner at h
  obtain ⟨byte, s1, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := ((rawLoadU8_ok_iff _ byte s s1).mp h1).2; subst s1
  exact ((pure_ok_iff _ b s s').mp h2).2

private theorem requireSigner_ok {acc : AccountView} {s s' : SvmState}
    (h : Account.requireSigner acc s = .ok () s') :
    Account.isSigner acc s = .ok true s ∧ s' = s := by
  unfold Account.requireSigner at h
  obtain ⟨b, s1, hb, h2⟩ := (bind_ok_iff _ _ () s s').mp h
  have hs1 := isSigner_state_eq hb; subst s1
  cases b with
  | false => exact absurd h2 (vaultThrow_not_ok _ _ _ _)
  | true => simp [pure, SolanaM.pure] at h2; exact ⟨hb, h2.symm⟩

private theorem requireTokenProgram_ok {acc : AccountView} {s s' : SvmState}
    (h : Account.requireTokenProgram acc s = .ok () s') :
    Ids.isTOKEN (Account.key acc) s = .ok true s ∧ s' = s := by
  unfold Account.requireTokenProgram at h
  obtain ⟨b, s1, hb, h2⟩ := (bind_ok_iff _ _ () s s').mp h
  have hs1 := eqWords_ok hb; subst s1
  cases b with
  | false => exact absurd h2 (vaultThrow_not_ok _ _ _ _)
  | true => simp [pure, SolanaM.pure] at h2; exact ⟨hb, h2.symm⟩

private theorem requireSystemProgram_ok {acc : AccountView} {s s' : SvmState}
    (h : Account.requireSystemProgram acc s = .ok () s') :
    Ids.isSYSTEM (Account.key acc) s = .ok true s ∧ s' = s := by
  unfold Account.requireSystemProgram at h
  obtain ⟨b, s1, hb, h2⟩ := (bind_ok_iff _ _ () s s').mp h
  have hs1 := eqWords_ok hb; subst s1
  cases b with
  | false => exact absurd h2 (vaultThrow_not_ok _ _ _ _)
  | true => simp [pure, SolanaM.pure] at h2; exact ⟨hb, h2.symm⟩

private theorem vault_requireValid_ok {acc : AccountView} {programId : Ptr} {s s' : SvmState}
    (h : Vault.requireValid acc programId s = .ok () s') : s' = s := by
  unfold Vault.requireValid at h
  obtain ⟨ownerOk, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := ((pubkeyEq_ok_iff _ _ ownerOk s s1).mp h1).2; subst s1
  obtain ⟨len, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 := ((rawLoadU64_ok_iff _ len s s2).mp h2).2; subst s2
  by_cases hBad : (!(ownerOk && len == SIZE)) = true
  · simp only [hBad, ↓reduceIte] at h
    obtain ⟨_, _, hThrow, _⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact absurd hThrow (vaultThrow_not_ok _ _ _ _)
  · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨disc, s3, h3, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs3 := ((loadU64_ok_iff _ _ disc s s3).mp h3).2; subst s3
    exact (vaultRequire_ok h4).2

private theorem clock_slot_frame {slotOut : UInt64} {s s' : SvmState}
    (h : Clock.slot s = .ok slotOut s') :
    ∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → s'.mem x = s.mem x := by
  unfold Clock.slot at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64_ok_iff] at h
  rcases h with ⟨buf, s1, ⟨hbuf, rfl⟩, rc, s2, hclk, _, s3, ⟨hrc, rfl⟩, _, rfl⟩
  have hAlign : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [hAlign] at hbuf
  subst buf
  have hrc0 : rc = 0 := beq_iff_eq.mp hrc
  subst rc
  unfold getClock sysGetClock at hclk
  by_cases hZero : (s.stackSp - 40 == 0) = true
  · simp only [hZero, ↓reduceIte, SvmStep.ok.injEq] at hclk
    exact absurd hclk.1 (by decide)
  · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hclk
    split at hclk
    · cases hclk
    · rename_i hNotBad
      have hF : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) ||
          ((s.stackSp - 40).toNat % 8 != 0)) = false := Bool.eq_false_iff.mpr hNotBad
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hF
      have hAcc : (s.stackSp - 40).toNat < ACC_MEM_LO.toNat := Nat.lt_of_not_le hF.1
      have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := by decide
      cases hclk
      intro x hx
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h24 : (24 : UInt64).toNat = 24 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h8  : (8  : UInt64).toNat = 8  := rfl
      have hOff : ∀ c : UInt64, c.toNat ≤ 32 →
          (s.stackSp - 40 + c).toNat = (s.stackSp - 40).toNat + c.toNat :=
        fun c hc => u64_add_toNat_noWrap (by omega)
      have hOut : ∀ c : UInt64, c.toNat ≤ 32 → ¬ inSpan (s.stackSp - 40 + c) 8 x := by
        intro c hc hin
        apply hx; unfold inSpan at hin ⊢; rw [hOff c hc] at hin; omega
      rw [mem_writeU64_outside_span _ _ _ _ (by rw [hOff 32 (by decide)]; omega) (hOut 32 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (by rw [hOff 24 (by decide)]; omega) (hOut 24 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (by rw [hOff 16 (by decide)]; omega) (hOut 16 (by decide)),
          mem_writeU64_outside_span _ _ _ _ (by rw [hOff 8  (by decide)]; omega) (hOut 8  (by decide)),
          mem_writeU64_outside_span _ _ _ _ (by omega)
            (by intro hin; apply hx; unfold inSpan at hin ⊢; omega)]

private theorem requireValidTokenAccount_ok {ta pda : AccountView} {s s' : SvmState}
    (h : requireValidTokenAccount ta pda s = .ok () s') :
    s' = s ∧
    Account.isTokenOwned ta s = .ok true s ∧
    Account.dataLen ta s = .ok Token.TokenAccount.LEN s ∧
    pubkeyEq (Token.TokenAccount.owner ta) (Account.key pda) s = .ok true s ∧
    Token.TokenAccount.delegateTag ta s = .ok 0 s ∧
    Token.TokenAccount.state ta s = .ok Token.TokenAccount.STATE_INITIALIZED s ∧
    Token.TokenAccount.closeAuthorityTag ta s = .ok 0 s ∧
    isValidTokenAccount true Token.TokenAccount.LEN true 0
      Token.TokenAccount.STATE_INITIALIZED 0 = true := by
  unfold requireValidTokenAccount at h
  obtain ⟨owned, s1, hOwned, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := eqWords_ok hOwned; subst s1
  obtain ⟨len, s2, hLen, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 := ((rawLoadU64_ok_iff _ len s s2).mp hLen).2; subst s2
  by_cases hPre : (!(owned && len == Token.TokenAccount.LEN)) = true
  · simp only [hPre, ↓reduceIte] at h
    obtain ⟨_, _, hThrow, _⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact absurd hThrow (vaultThrow_not_ok _ _ _ _)
  · simp only [hPre, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ownerOk, s3, hOwner, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs3 := ((pubkeyEq_ok_iff _ _ ownerOk s s3).mp hOwner).2; subst s3
    obtain ⟨delTag, s4, hDel, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs4 := ((loadU32_ok_iff _ _ delTag s s4).mp hDel).2; subst s4
    obtain ⟨st, s5, hSt, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs5 := ((loadU8_ok_iff _ _ st s s5).mp hSt).2; subst s5
    obtain ⟨closeTag, s6, hClose, hReq⟩ := (bind_ok_iff _ _ _ _ _).mp h
    have hs6 := ((loadU32_ok_iff _ _ closeTag s s6).mp hClose).2; subst s6
    have ⟨hValid, hs'⟩ := vaultRequire_ok hReq
    have hUnpack := hValid
    simp only [isValidTokenAccount, Bool.and_eq_true, beq_iff_eq] at hUnpack
    rcases hUnpack with ⟨⟨⟨⟨⟨hOwnT, hLenEq⟩, hOwnerT⟩, hDel0⟩, hSt1⟩, hClose0⟩
    subst hOwnT; subst hLenEq; subst hOwnerT; subst hDel0; subst hSt1; subst hClose0
    exact ⟨hs', hOwned, hLen, hOwner, hDel, hSt, hClose, hValid⟩

private theorem mem_writeU64_add1_preserves_base (s : SvmState) (a v : UInt64) :
    (s.writeU64 (a + 1) v).mem a = s.mem a := by
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp [u64_add_assoc]

/-! ### The 7 Irreducible Public Theorems -/

/-- **Theorem 1 (`entrypoint_only_init_or_withdraw`)**:
    `Ratum.entrypoint` ONLY reaches `handleInit` (on `DISC_INIT`) or `handleWithdraw`
    (on `DISC_WITHDRAW`). Every other discriminator fails with `BadData` (6000). -/
theorem entrypoint_only_init_or_withdraw (input : Ptr) (s s' : SvmState)
    (h : Ratum.entrypoint input s = .ok () s') :
    ∃ (ctx : Ctx) (d : UInt64) (s1 sLog : SvmState),
      Ctx.parse input s = .ok ctx s1 ∧
      Ctx.discriminator ctx s1 = .ok d s1 ∧
      ((d = Disc.DISC_INIT ∧ log "Instruction: Init" s1 = .ok () sLog ∧ handleInit ctx sLog = .ok () s') ∨
       (d = Disc.DISC_WITHDRAW ∧ log "Instruction: Withdraw" s1 = .ok () sLog ∧ handleWithdraw ctx sLog = .ok () s')) := by
  unfold Ratum.entrypoint at h
  obtain ⟨ctx, s1, hParse, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨d, s2, hDisc, hDisp⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 := ctx_discriminator_ok hDisc; subst s2
  unfold Ratum.dispatch at hDisp
  by_cases hInit : (d == Disc.DISC_INIT) = true
  · simp only [hInit, ↓reduceIte] at hDisp
    obtain ⟨_, sLog, hLog, hRun⟩ := (bind_ok_iff _ _ _ _ _).mp hDisp
    exact ⟨ctx, d, s1, sLog, hParse, hDisc, Or.inl ⟨beq_iff_eq.mp hInit, hLog, hRun⟩⟩
  · simp only [hInit, Bool.false_eq_true, ↓reduceIte] at hDisp
    by_cases hWd : (d == Disc.DISC_WITHDRAW) = true
    · simp only [hWd, ↓reduceIte] at hDisp
      obtain ⟨_, sLog, hLog, hRun⟩ := (bind_ok_iff _ _ _ _ _).mp hDisp
      exact ⟨ctx, d, s1, sLog, hParse, hDisc, Or.inr ⟨beq_iff_eq.mp hWd, hLog, hRun⟩⟩
    · simp only [hWd, Bool.false_eq_true, ↓reduceIte] at hDisp
      exact absurd hDisp (vaultThrow_not_ok _ _ _ _)

/-- **Theorem 2 (`withdraw_end_to_end`)**:
    Whenever `handleWithdraw ctx s = .ok () s'`:
    - Memory is continuous across all read-only validation checks (no mutation outside
      the 40-byte stack Clock buffer before PDA derivation / CPI).
    - `tokenProgram == SPL_TOKEN`, `vaultPda` passes `Vault.requireValid`,
      `authority` signed and matched `vault.authority`.
    - Timelock is satisfied (`unlockSlot = 0 ∨ currentSlot ≥ unlockSlot`).
    - `0 < amount ≤ bal` with exact token conservation `(bal - amount) + amount = bal`.
    - `tokenAccount == vault.token_account`, `destTokenAccount ≠ tokenAccount`.
    - Canonical `Pda.check` passes and the final step is strictly
      `Token.transfer tokenProgram tokenAccount destTokenAccount vaultPda amount signerPtr 1`. -/
theorem withdraw_end_to_end (ctx : Ctx) (s s' : SvmState)
    (h : handleWithdraw ctx s = .ok () s') :
    ∃ (authority vaultPda tokenAccount destTokenAccount tokenProgram : AccountView)
      (amount unlockSlot currentSlot bal signerPtr programId : UInt64)
      (seeds : Seeds) (bump : UInt8)
      (sVal sSeeds sPda sPda' sCpi : SvmState),
      (∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → sVal.mem x = s.mem x) ∧
      Ids.isTOKEN (Account.key tokenProgram) s = .ok true s ∧
      Vault.requireValid vaultPda programId s = .ok () s ∧
      Account.isSigner authority s = .ok true s ∧
      pubkeyEq (Account.key authority) (Vault.authorityPtr vaultPda) s = .ok true s ∧
      Vault.unlockSlot vaultPda s = .ok unlockSlot s ∧
      (unlockSlot = 0 ∨ currentSlot ≥ unlockSlot) ∧
      currentSlot.toNat ≥ unlockSlot.toNat ∧
      canWithdraw true true currentSlot unlockSlot bal amount true = true ∧
      pubkeyEq (Account.key tokenAccount) (Vault.tokenAccountPtr vaultPda) sVal = .ok true sVal ∧
      Account.isTokenOwned tokenAccount sVal = .ok true sVal ∧
      Account.dataLen tokenAccount sVal = .ok Token.TokenAccount.LEN sVal ∧
      Token.TokenAccount.amount tokenAccount sVal = .ok bal sVal ∧
      0 < amount.toNat ∧
      amount.toNat ≤ bal.toNat ∧
      (bal - amount).toNat + amount.toNat = bal.toNat ∧
      Account.sameKey destTokenAccount tokenAccount sVal = .ok false sVal ∧
      Seeds.newSigner sVal = .ok seeds sSeeds ∧
      Vault.bump vaultPda sSeeds = .ok bump sSeeds ∧
      VaultSeeds.fill seeds (Vault.authorityPtr vaultPda) (Vault.tokenAccountPtr vaultPda) sSeeds = .ok () sPda ∧
      Pda.check vaultPda seeds VaultSeeds.COUNT bump programId sPda = .ok () sPda' ∧
      Seeds.signer seeds VaultSeeds.COUNT bump sPda' = .ok signerPtr sCpi ∧
      Token.transfer tokenProgram tokenAccount destTokenAccount vaultPda amount signerPtr 1 sCpi = .ok () s' := by
  unfold handleWithdraw at h
  obtain ⟨_, s1, hLen, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := args_requireExactLen_ok hLen; subst s1
  obtain ⟨amount, s2, hAmt, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 := args_u64_ok hAmt; subst s2
  obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨hPosB, hs3⟩ := vaultRequire_ok hPos; subst s3
  obtain ⟨authority, s4, hA0, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs4 := ctx_acc_ok hA0; subst s4
  obtain ⟨vaultPda, s5, hA1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs5 := ctx_acc_ok hA1; subst s5
  obtain ⟨tokenAccount, s6, hA2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs6 := ctx_acc_ok hA2; subst s6
  obtain ⟨destTokenAccount, s7, hA3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs7 := ctx_acc_ok hA3; subst s7
  obtain ⟨tokenProgram, s8, hA4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs8 := ctx_acc_ok hA4; subst s8
  obtain ⟨_, s9, hTokReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨hTokProg, hs9⟩ := requireTokenProgram_ok hTokReq; subst s9
  obtain ⟨programId, s10, hPid, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs10 := ctx_programId_ok hPid; subst s10
  obtain ⟨_, s11, hVaultValid, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs11 := vault_requireValid_ok hVaultValid; subst s11
  obtain ⟨_, s12, hSigReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨hSig, hs12⟩ := requireSigner_ok hSigReq; subst s12
  obtain ⟨authOk, s13, hAuthEq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs13 := ((pubkeyEq_ok_iff _ _ authOk s s13).mp hAuthEq).2; subst s13
  obtain ⟨_, s14, hAuthReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨hAuthTrue, hs14⟩ := vaultRequire_ok hAuthReq; subst s14
  rw [hAuthTrue] at hAuthEq
  obtain ⟨unlockSlot, s15, hUnlockRead, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs15 := ((loadU64_ok_iff _ _ unlockSlot s s15).mp hUnlockRead).2; subst s15
  have hAfterLock : ∃ (currentSlot : UInt64) (sVal : SvmState),
      (∀ x : UInt64, ¬ inSpan (s.stackSp - 40) 40 x → sVal.mem x = s.mem x) ∧
      isUnlocked currentSlot unlockSlot = true ∧
      (do
        let taKeyOk ← pubkeyEq (Account.key tokenAccount) (Vault.tokenAccountPtr vaultPda)
        let taOwned ← Account.isTokenOwned tokenAccount
        let taLen ← Account.dataLen tokenAccount
        if !(taKeyOk && taOwned && taLen == Token.TokenAccount.LEN) then
          VaultErr.throw VaultErr.badToken
        let bal ← Token.TokenAccount.amount tokenAccount
        VaultErr.require (bal >= amount) VaultErr.badToken
        let sameAcc ← Account.sameKey destTokenAccount tokenAccount
        VaultErr.require (!sameAcc) VaultErr.badToken
        let seeds ← Seeds.newSigner
        let bump ← Vault.bump vaultPda
        VaultSeeds.fill seeds (Vault.authorityPtr vaultPda) (Vault.tokenAccountPtr vaultPda)
        Pda.check vaultPda seeds VaultSeeds.COUNT bump programId
        let signerPtr ← Seeds.signer seeds VaultSeeds.COUNT bump
        Token.transfer tokenProgram tokenAccount destTokenAccount vaultPda amount signerPtr 1)
        sVal = .ok () s' := by
    by_cases hGt : unlockSlot > 0
    · simp only [hGt, ↓reduceIte] at h
      obtain ⟨cur, sClk, hClk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨_, sUnl, hReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      have ⟨hUnl, hsUnl⟩ := vaultRequire_ok hReq; subst sUnl
      exact ⟨cur, sClk, clock_slot_frame hClk, hUnl, h⟩
    · simp only [hGt, ↓reduceIte] at h
      have hZero : unlockSlot = 0 := by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have h1 : ¬ ((0 : UInt64).toNat < unlockSlot.toNat) :=
          fun hc => hGt (UInt64.lt_iff_toNat_lt.mpr hc)
        exact UInt64.toNat_inj.mp (by omega)
      exact ⟨0, s, fun _ _ => rfl, by simp [isUnlocked, hZero], h⟩
  obtain ⟨currentSlot, sVal, hFrame, hUnlocked, h⟩ := hAfterLock
  obtain ⟨taKeyOk, s17, hTaKey, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs17 := ((pubkeyEq_ok_iff _ _ taKeyOk sVal s17).mp hTaKey).2; subst s17
  obtain ⟨taOwned, s18, hTaOwned, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs18 := eqWords_ok hTaOwned; subst s18
  obtain ⟨taLen, s19, hTaLen, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs19 := ((rawLoadU64_ok_iff _ taLen sVal s19).mp hTaLen).2; subst s19
  by_cases hTaBad : (!(taKeyOk && taOwned && taLen == Token.TokenAccount.LEN)) = true
  · simp only [hTaBad, ↓reduceIte] at h
    obtain ⟨_, _, hThrow, _⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact absurd hThrow (vaultThrow_not_ok _ _ _ _)
  · have hTaBadF : (!(taKeyOk && taOwned && taLen == Token.TokenAccount.LEN)) = false :=
      Bool.eq_false_iff.mpr hTaBad
    have hTaOk : taKeyOk = true ∧ taOwned = true ∧ taLen = Token.TokenAccount.LEN := by
      simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hTaBadF
      exact ⟨hTaBadF.1.1, hTaBadF.1.2, hTaBadF.2⟩
    rcases hTaOk with ⟨hTaKeyT, hTaOwnedT, hTaLenEq⟩
    have hAfterTa := h
    simp only [hTaBadF, Bool.false_eq_true, ↓reduceIte] at hAfterTa
    subst taKeyOk; subst taOwned; subst taLen
    obtain ⟨bal, s21, hBal, hAfterBal⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterTa
    have hs21 := ((loadU64_ok_iff _ _ bal sVal s21).mp hBal).2; subst s21
    obtain ⟨_, s22, hBalReq, hAfterBalReq⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterBal
    have ⟨hBalGe, hs22⟩ := vaultRequire_ok hBalReq; subst s22
    obtain ⟨sameAcc, s23, hSameEq, hAfterSame⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterBalReq
    have hs23 := ((pubkeyEq_ok_iff _ _ sameAcc sVal s23).mp hSameEq).2; subst s23
    obtain ⟨_, s24, hSameReq, hAfterSameReq⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterSame
    have ⟨hNotSame, hs24⟩ := vaultRequire_ok hSameReq; subst s24
    have hSameFalse : sameAcc = false := by
      cases sameAcc with
      | false => rfl
      | true => cases hNotSame
    subst sameAcc
    obtain ⟨seeds, sSeeds, hSeeds, hAfterSeeds⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterSameReq
    obtain ⟨bump, sBump, hBump, hAfterBump⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterSeeds
    have hsBump := ((loadU8_ok_iff _ _ bump sSeeds sBump).mp hBump).2; subst sBump
    obtain ⟨_, sPda, hFill, hAfterFill⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterBump
    obtain ⟨_, sPda', hPdaCheck, hAfterPda⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterFill
    obtain ⟨signerPtr, sCpi, hSigner, hTransfer⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterPda
    have hUnlDisj : unlockSlot = 0 ∨ currentSlot ≥ unlockSlot := by
      simpa [isUnlocked, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using hUnlocked
    have hSlotGe : currentSlot.toNat ≥ unlockSlot.toNat := by
      rcases hUnlDisj with hZ | hGe
      · subst hZ; simp
      · exact UInt64.le_iff_toNat_le.mp hGe
    have hAmtPos : 0 < amount.toNat :=
      UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPosB)
    have hBalGeProp : amount ≤ bal := of_decide_eq_true hBalGe
    have hAmtLe : amount.toNat ≤ bal.toNat := UInt64.le_iff_toNat_le.mp hBalGeProp
    have hCons : (bal - amount).toNat + amount.toNat = bal.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hBalGeProp]; omega
    have hCan : canWithdraw true true currentSlot unlockSlot bal amount true = true := by
      simp [canWithdraw, hPosB, hUnlocked, hBalGe]
    exact ⟨authority, vaultPda, tokenAccount, destTokenAccount, tokenProgram,
           amount, unlockSlot, currentSlot, bal, signerPtr, programId, seeds, bump,
           sVal, sSeeds, sPda, sPda', sCpi,
           hFrame, hTokProg, hVaultValid, hSig, hAuthEq, hUnlockRead,
           hUnlDisj, hSlotGe, hCan, hTaKey, hTaOwned, hTaLen, hBal,
           hAmtPos, hAmtLe, hCons, hSameEq,
           hSeeds, hBump, hFill, hPdaCheck, hSigner, hTransfer⟩

/-- **Theorem 3 (`honeypot_unwithdrawable`)**:
    Permanent honeypot (`unlock_slot = UInt64.max`): for any `currentSlot < UInt64.max`,
    both `isUnlocked` and `canWithdraw` evaluate strictly to `false`. -/
theorem honeypot_unwithdrawable
    (isSigner authMatch : Bool) (currentSlot balance amount : UInt64) (destDistinct : Bool)
    (hLt : currentSlot < (0xffffffffffffffff : UInt64)) :
    isUnlocked currentSlot (0xffffffffffffffff : UInt64) = false ∧
    canWithdraw isSigner authMatch currentSlot (0xffffffffffffffff : UInt64)
      balance amount destDistinct = false := by
  have hLock : isUnlocked currentSlot (0xffffffffffffffff : UInt64) = false := by
    simp only [isUnlocked, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    constructor
    · decide
    · intro hGe
      have h1 : currentSlot.toNat < (0xffffffffffffffff : UInt64).toNat :=
        UInt64.lt_iff_toNat_lt.mp hLt
      have h2 : (0xffffffffffffffff : UInt64).toNat ≤ currentSlot.toNat :=
        UInt64.le_iff_toNat_le.mp hGe
      omega
  refine ⟨hLock, ?_⟩
  unfold canWithdraw
  rw [hLock]
  simp

/-- **Theorem 4 (`init_end_to_end`)**:
    Whenever `handleInit ctx s = .ok () s'`:
    - `authority` signed, `tokenProgram == SPL_TOKEN`, `systemProgram == SYSTEM`.
    - Canonical PDA derivation `Pda.checkFind` succeeded with `bump`.
    - `vaultPda` was strictly uninitialized (`dataLen = 0`, `lamports = 0`, System-owned)
      and mutually exclusive with any valid 81-byte `Vault` (`isValidVaultHeader = false`).
    - `tokenAccount` was SPL-Token-owned, 165 bytes, owned by `vaultPda`, `state = 1`,
      `delegateTag = 0`, `closeAuthTag = 0` (zero backdoor).
    - `System.createAccount` allocated `Vault.SIZE` (81 bytes) owned by `programId`.
    - The final step is strictly `Vault.write` with those exact validated keys,
      `unlockSlot`, and `bump`. -/
theorem init_end_to_end (ctx : Ctx) (s s' : SvmState)
    (h : handleInit ctx s = .ok () s') :
    ∃ (authority vaultPda tokenAccount tokenProgram systemProgram : AccountView)
      (unlockSlot rentLamports signerPtr programId : UInt64) (seeds : Seeds) (bump : UInt8)
      (sSeeds sFill sPda sRent sCreate sCreate' : SvmState),
      Account.isSigner authority s = .ok true s ∧
      Ids.isTOKEN (Account.key tokenProgram) s = .ok true s ∧
      Ids.isSYSTEM (Account.key systemProgram) s = .ok true s ∧
      Seeds.newSigner s = .ok seeds sSeeds ∧
      VaultSeeds.fill seeds (Account.key authority) (Account.key tokenAccount) sSeeds = .ok () sFill ∧
      Pda.checkFind vaultPda seeds VaultSeeds.COUNT programId sFill = .ok bump sPda ∧
      Account.dataLen vaultPda sPda = .ok 0 sPda ∧
      Account.lamports vaultPda sPda = .ok 0 sPda ∧
      Account.isSystemOwned vaultPda sPda = .ok true sPda ∧
      isUninitialized 0 0 true = true ∧
      (∀ (ownerMatches : Bool) (disc : UInt64), isValidVaultHeader ownerMatches 0 disc = false) ∧
      Account.isTokenOwned tokenAccount sPda = .ok true sPda ∧
      Account.dataLen tokenAccount sPda = .ok Token.TokenAccount.LEN sPda ∧
      pubkeyEq (Token.TokenAccount.owner tokenAccount) (Account.key vaultPda) sPda = .ok true sPda ∧
      Token.TokenAccount.delegateTag tokenAccount sPda = .ok 0 sPda ∧
      Token.TokenAccount.state tokenAccount sPda = .ok Token.TokenAccount.STATE_INITIALIZED sPda ∧
      Token.TokenAccount.closeAuthorityTag tokenAccount sPda = .ok 0 sPda ∧
      isValidTokenAccount true Token.TokenAccount.LEN true 0
        Token.TokenAccount.STATE_INITIALIZED 0 = true ∧
      Rent.minimumBalance Vault.SIZE sPda = .ok rentLamports sRent ∧
      Seeds.signer seeds VaultSeeds.COUNT bump sRent = .ok signerPtr sCreate ∧
      System.createAccount systemProgram authority vaultPda rentLamports Vault.SIZE programId signerPtr 1 sCreate = .ok () sCreate' ∧
      Vault.write vaultPda (Account.key authority) (Account.key tokenAccount) unlockSlot bump sCreate' = .ok () s' := by
  unfold handleInit at h
  obtain ⟨_, s1, hLen, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 := args_requireExactLen_ok hLen; subst s1
  obtain ⟨unlockSlot, s2, hUnl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 := args_u64_ok hUnl; subst s2
  obtain ⟨authority, s3, hA0, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs3 := ctx_acc_ok hA0; subst s3
  obtain ⟨vaultPda, s4, hA1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs4 := ctx_acc_ok hA1; subst s4
  obtain ⟨tokenAccount, s5, hA2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs5 := ctx_acc_ok hA2; subst s5
  obtain ⟨tokenProgram, s6, hA3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs6 := ctx_acc_ok hA3; subst s6
  obtain ⟨systemProgram, s7, hA4, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs7 := ctx_acc_ok hA4; subst s7
  obtain ⟨_, s8, hSigReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨hSig, hs8⟩ := requireSigner_ok hSigReq; subst s8
  obtain ⟨_, s9, hTokReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨hTokProg, hs9⟩ := requireTokenProgram_ok hTokReq; subst s9
  obtain ⟨_, s10, hSysReq, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨hSysProg, hs10⟩ := requireSystemProgram_ok hSysReq; subst s10
  obtain ⟨programId, s11, hPid, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs11 := ctx_programId_ok hPid; subst s11
  obtain ⟨seeds, sSeeds, hSeeds, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, sFill, hFill, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨bump, sPda, hPda, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨pdaLen, s15, hPdaLen, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs15 := ((rawLoadU64_ok_iff _ pdaLen sPda s15).mp hPdaLen).2; subst s15
  obtain ⟨pdaLamports, s16, hPdaLamp, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs16 := ((rawLoadU64_ok_iff _ pdaLamports sPda s16).mp hPdaLamp).2; subst s16
  obtain ⟨pdaSysOwned, s17, hPdaSys, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs17 := eqWords_ok hPdaSys; subst s17
  obtain ⟨_, s18, hUninitReq, hAfterUninit⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨hUninit, hs18⟩ := vaultRequire_ok hUninitReq; subst s18
  have hUninitUnpack := hUninit
  simp only [isUninitialized, Bool.and_eq_true, beq_iff_eq] at hUninitUnpack
  rcases hUninitUnpack with ⟨⟨hPdaLen0, hPdaLamp0⟩, hPdaSysT⟩
  subst pdaLen; subst pdaLamports; subst pdaSysOwned
  obtain ⟨_, s19, hTokAccReq, hAfterTok⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterUninit
  have ⟨hs19, hTaOwned, hTaLen, hTaOwner, hTaDel, hTaSt, hTaClose, hTaValid⟩ :=
    requireValidTokenAccount_ok hTokAccReq
  subst s19
  obtain ⟨rentLamports, sRent, hRent, hAfterRent⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterTok
  obtain ⟨signerPtr, sCreate, hSigner, hAfterSigner⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterRent
  obtain ⟨_, sCreate', hCreate, hWrite⟩ := (bind_ok_iff _ _ _ _ _).mp hAfterSigner
  have hNoReinit : ∀ (ownerMatches : Bool) (disc : UInt64),
      isValidVaultHeader ownerMatches 0 disc = false := fun ownerMatches disc => by
    simp [isValidVaultHeader, SIZE]
  exact ⟨authority, vaultPda, tokenAccount, tokenProgram, systemProgram,
         unlockSlot, rentLamports, signerPtr, programId, seeds, bump,
         sSeeds, sFill, sPda, sRent, sCreate, sCreate',
         hSig, hTokProg, hSysProg, hSeeds, hFill, hPda,
         hPdaLen, hPdaLamp, hPdaSys, hUninit, hNoReinit,
         hTaOwned, hTaLen, hTaOwner, hTaDel, hTaSt, hTaClose, hTaValid,
         hRent, hSigner, hCreate, hWrite⟩

/-- **Theorem 5 (`vault_write_exact_readback`)**:
    `Vault.write acc authKey tokKey unlockSlotVal bumpVal` writes the exact 81-byte
    layout `(VAULT_DISC, authKey, tokKey, unlockSlotVal, bumpVal)` at offsets
    `0, 8, 40, 72, 80` AND leaves every byte outside `[Account.data acc, Account.data acc + 81)`
    strictly untouched (exact memory frame isolation). -/
theorem vault_write_exact_readback
    (acc : AccountView) (authKey tokKey : Ptr)
    (unlockSlotVal : UInt64) (bumpVal : UInt8) (s s' : SvmState)
    (hd : (Account.data acc).toNat + 81 ≤ 2 ^ 64)
    (hAuth : authKey.toNat + 32 ≤ 2 ^ 64)
    (hTok : tokKey.toNat + 32 ≤ 2 ^ 64)
    (hDisjAuth : spansDisjoint (Account.data acc) Vault.SIZE authKey 32)
    (hDisjTok : spansDisjoint (Account.data acc) Vault.SIZE tokKey 32)
    (h : Vault.write acc authKey tokKey unlockSlotVal bumpVal s = .ok () s') :
    let d := Account.data acc
    s'.readU64 (d + Vault.OFF_DISC) = Vault.VAULT_DISC ∧
    readPubkey s' (d + Vault.OFF_AUTHORITY) = readPubkey s authKey ∧
    readPubkey s' (d + Vault.OFF_TOKEN_ACCOUNT) = readPubkey s tokKey ∧
    s'.readU64 (d + Vault.OFF_UNLOCK_SLOT) = unlockSlotVal ∧
    s'.readU8 (d + Vault.OFF_BUMP) = bumpVal ∧
    (∀ p : UInt64, ¬ inSpan d Vault.SIZE p → s'.mem p = s.mem p) := by
  dsimp only
  generalize hdEq : Account.data acc = d at hd hDisjAuth hDisjTok ⊢
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h81 : Vault.SIZE.toNat = 81 := rfl
  have hd8  : (d + 8).toNat  = d.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hd40 : (d + 40).toNat = d.toNat + 40 := by rw [u64_add_toNat_noWrap (by omega), h40]
  have hd72 : (d + 72).toNat = d.toNat + 72 := by rw [u64_add_toNat_noWrap (by omega), h72]
  have hd80 : (d + 80).toNat = d.toNat + 80 := by rw [u64_add_toNat_noWrap (by omega), h80]
  have hSubDisjAuth : spansDisjoint (d + 8) 32 authKey 32 := by
    rcases hDisjAuth with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hSubDisjTok : spansDisjoint (d + 40) 32 tokKey 32 := by
    rcases hDisjTok with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  unfold Vault.write at h
  rw [hdEq] at h
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 : s1 = s.writeU64 (d + 0) VAULT_DISC := (storeU64_ok_iff d 0 VAULT_DISC () s s1).mp h1
  subst s1
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs2 : s2 = writePubkey (s.writeU64 (d + 0) VAULT_DISC) (d + 8)
      (readPubkey (s.writeU64 (d + 0) VAULT_DISC) authKey) :=
    (pubkeyCopy_ok_iff (d + 8) authKey _ s2 hSubDisjAuth (by omega) hAuth).mp h2
  subst s2
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs3 : s3 = writePubkey _ (d + 40) (readPubkey _ tokKey) :=
    (pubkeyCopy_ok_iff (d + 40) tokKey _ s3 hSubDisjTok (by omega) hTok).mp h3
  subst s3
  obtain ⟨_, s4, h4, h5⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs4 : s4 = SvmState.writeU64 _ (d + 72) unlockSlotVal :=
    (storeU64_ok_iff d 72 unlockSlotVal () _ s4).mp h4
  subst s4
  have hs' : s' = SvmState.writeU8 _ (d + 80) bumpVal :=
    (storeU8_ok_iff d 80 bumpVal () _ s').mp h5
  subst s'
  have hd0 : d + 0 = d := u64_add_0 d
  rw [hd0]
  -- Source keys were not overwritten before being copied
  have hAuthUnchanged : readPubkey (s.writeU64 d VAULT_DISC) authKey = readPubkey s authKey :=
    readPubkey_eq_of_memEqRange hAuth
      (memEqRange_of_memEqOutside_span
        (fun x hx => mem_writeU64_outside_span s d x VAULT_DISC (by omega) hx)
        (by rcases hDisjAuth with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)))
  rw [hAuthUnchanged]
  have hTokUnchanged :
      readPubkey (writePubkey (s.writeU64 d VAULT_DISC) (d + 8) (readPubkey s authKey)) tokKey =
        readPubkey s tokKey := by
    rw [readPubkey_writePubkey_disjoint _ (d + 8) tokKey _ (by omega) hTok
          (by rcases hDisjTok with h1 | h2
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))]
    exact readPubkey_eq_of_memEqRange hTok
      (memEqRange_of_memEqOutside_span
        (fun x hx => mem_writeU64_outside_span s d x VAULT_DISC (by omega) hx)
        (by rcases hDisjTok with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)))
  rw [hTokUnchanged]
  let s1' := s.writeU64 d VAULT_DISC
  let s2' := writePubkey s1' (d + 8) (readPubkey s authKey)
  let s3' := writePubkey s2' (d + 40) (readPubkey s tokKey)
  let s4' := s3'.writeU64 (d + 72) unlockSlotVal
  -- Helper: writeU8 at d+80 preserves any span ending ≤ d+80
  have hW8 : ∀ (st : SvmState) (b l : UInt64),
      b.toNat + l.toNat ≤ (d + 80).toNat →
      memEqRange (st.writeU8 (d + 80) bumpVal).mem st.mem b l := fun st b l hle x hx =>
    mem_writeU8_outside st (d + 80) x bumpVal (by
      intro hin; unfold inSpan at hx hin; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. OFF_DISC (offset 0, 8 bytes)
    rw [readU64_eq_of_memEqRange (by omega) (hW8 s4' d 8 (by omega)),
        readU64_writeU64_disjoint_span s3' (d + 72) d unlockSlotVal (by omega) (by omega) (Or.inr (by omega)),
        readU64_eq_of_memEqRange (by omega)
          (memEqRange_of_memEqOutside_span
            (fun x hx => mem_writePubkey_outside_span s2' (d + 40) x _ (by omega) hx) (Or.inr (by omega))),
        readU64_eq_of_memEqRange (by omega)
          (memEqRange_of_memEqOutside_span
            (fun x hx => mem_writePubkey_outside_span s1' (d + 8) x _ (by omega) hx) (Or.inr (by omega)))]
    exact SvmState.readU64_writeU64_same s d VAULT_DISC
  · -- 2. OFF_AUTHORITY (offset 8, 32 bytes)
    rw [readPubkey_eq_of_memEqRange (by omega) (hW8 s4' (d + 8) 32 (by omega)),
        readPubkey_eq_of_memEqRange (by omega)
          (memEqRange_of_memEqOutside_span
            (fun x hx => mem_writeU64_outside_span s3' (d + 72) x unlockSlotVal (by omega) hx) (Or.inr (by omega))),
        readPubkey_writePubkey_disjoint s2' (d + 40) (d + 8) _ (by omega) (by omega) (Or.inr (by omega)),
        readPubkey_writePubkey_same s1' (d + 8) (readPubkey s authKey) (by omega)]
  · -- 3. OFF_TOKEN_ACCOUNT (offset 40, 32 bytes)
    rw [readPubkey_eq_of_memEqRange (by omega) (hW8 s4' (d + 40) 32 (by omega)),
        readPubkey_eq_of_memEqRange (by omega)
          (memEqRange_of_memEqOutside_span
            (fun x hx => mem_writeU64_outside_span s3' (d + 72) x unlockSlotVal (by omega) hx) (Or.inr (by omega))),
        readPubkey_writePubkey_same s2' (d + 40) (readPubkey s tokKey) (by omega)]
  · -- 4. OFF_UNLOCK_SLOT (offset 72, 8 bytes)
    rw [readU64_eq_of_memEqRange (by omega) (hW8 s4' (d + 72) 8 (by omega))]
    exact SvmState.readU64_writeU64_same s3' (d + 72) unlockSlotVal
  · -- 5. OFF_BUMP (offset 80, 1 byte)
    exact readU8_writeU8_same s4' (d + 80) bumpVal
  · -- 6. Exact memory frame isolation outside [d, d + 81)
    intro p hp
    have hOut80 : ¬ inSpan (d + 80) 1 p := fun hin =>
      hp (by unfold inSpan at hin ⊢; have : (1 : UInt64).toNat = 1 := rfl; omega)
    have hOut72 : ¬ inSpan (d + 72) 8 p := fun hin =>
      hp (by unfold inSpan at hin ⊢; omega)
    have hOut40 : ¬ inSpan (d + 40) 32 p := fun hin =>
      hp (by unfold inSpan at hin ⊢; omega)
    have hOut8 : ¬ inSpan (d + 8) 32 p := fun hin =>
      hp (by unfold inSpan at hin ⊢; omega)
    have hOut0 : ¬ inSpan d 8 p := fun hin =>
      hp (by unfold inSpan at hin ⊢; omega)
    rw [mem_writeU8_outside s4' (d + 80) p bumpVal hOut80,
        mem_writeU64_outside_span s3' (d + 72) p unlockSlotVal (by omega) hOut72,
        mem_writePubkey_outside_span s2' (d + 40) p _ (by omega) hOut40,
        mem_writePubkey_outside_span s1' (d + 8) p _ (by omega) hOut8,
        mem_writeU64_outside_span s d p VAULT_DISC (by omega) hOut0]

/-- **Theorem 6 (`token_transfer_wire_exact`)**:
    `Token.transfer tokenProgram src dst authority amount signers nSigners` invokes
    `Cpi.invoke (Account.key tokenProgram) l 3 data 9 signers nSigners` with the
    exact 9-byte SPL Token `Transfer` wire payload: tag byte `3` at `data` and
    little-endian `u64` `amount` at `data + 1`. -/
theorem token_transfer_wire_exact
    (tokenProgram src dst authority : AccountView)
    (amount signers nSigners : UInt64) (s s' : SvmState)
    (h : Token.transfer tokenProgram src dst authority amount signers nSigners s = .ok () s') :
    ∃ (l data : Ptr) (sCpi : SvmState),
      sCpi.mem data = 3 ∧
      sCpi.readU64 (data + 1) = amount ∧
      Cpi.invoke (Account.key tokenProgram) l 3 data 9 signers nSigners sCpi = .ok () s' := by
  unfold Token.transfer at h
  obtain ⟨l, s1, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s2, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s3, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s4, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨data, s5, _, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s6, hTag, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs6 : s6 = s5.writeU8 (data + 0) 3 := (storeU8_ok_iff data 0 3 () s5 s6).mp hTag
  subst s6
  obtain ⟨_, sCpi, hAmt, hInvoke⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hsCpi : sCpi = (s5.writeU8 (data + 0) 3).writeU64 (data + 1) amount :=
    (storeU64_ok_iff data 1 amount () _ sCpi).mp hAmt
  subst sCpi
  have hMemTag : ((s5.writeU8 (data + 0) 3).writeU64 (data + 1) amount).mem data = 3 := by
    rw [mem_writeU64_add1_preserves_base, u64_add_0, mem_writeU8_same]
  have hReadAmt : ((s5.writeU8 (data + 0) 3).writeU64 (data + 1) amount).readU64 (data + 1) = amount :=
    SvmState.readU64_writeU64_same _ (data + 1) amount
  exact ⟨l, data, _, hMemTag, hReadAmt, hInvoke⟩

/-- **Theorem 7 (`pda_seeds_injective`)**:
    Fixed-length PDA seed byte streams `vaultPrefix ++ auth1 ++ tok1 = vaultPrefix ++ auth2 ++ tok2`
    (with 32-byte `auth` and `tok` pubkey seeds) imply `auth1 = auth2 ∧ tok1 = tok2` —
    zero cross-vault PDA seed concatenation collisions. -/
theorem pda_seeds_injective
    (vaultPrefix auth1 tok1 auth2 tok2 : ByteArray)
    (hAuth1 : auth1.size = 32) (hAuth2 : auth2.size = 32)
    (_hTok1 : tok1.size = 32) (_hTok2 : tok2.size = 32)
    (hEq : vaultPrefix ++ auth1 ++ tok1 = vaultPrefix ++ auth2 ++ tok2) :
    auth1 = auth2 ∧ tok1 = tok2 := by
  have hList : (vaultPrefix.data.toList ++ auth1.data.toList) ++ tok1.data.toList =
      (vaultPrefix.data.toList ++ auth2.data.toList) ++ tok2.data.toList := by
    have hData := congrArg (fun b : ByteArray => b.data.toList) hEq
    simpa only [ByteArray.data_append, Array.toList_append] using hData
  rw [List.append_assoc, List.append_assoc] at hList
  have hRest : auth1.data.toList ++ tok1.data.toList = auth2.data.toList ++ tok2.data.toList :=
    List.append_cancel_left hList
  have hLenAuth : auth1.data.toList.length = auth2.data.toList.length := by
    have h1 : auth1.data.toList.length = auth1.size := Array.length_toList
    have h2 : auth2.data.toList.length = auth2.size := Array.length_toList
    omega
  have ⟨hAList, hTList⟩ := List.append_inj hRest hLenAuth
  have hA : auth1 = auth2 := by
    cases auth1; cases auth2
    congr 1; exact Array.toList_inj.mp hAList
  have hT : tok1 = tok2 := by
    cases tok1; cases tok2
    congr 1; exact Array.toList_inj.mp hTList
  exact ⟨hA, hT⟩

end Ratum.Proofs

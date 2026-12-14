/-
  LeanSVM.Verify.TypedTrail
  Single-Pass Trailing-Account Unpackers & Bounded Trailing-Account Cursor Loops (Gap 3):
    1. `IxData`, `nthCursorAt`, `isNonDupAcc`, and single-pass strict prefix+trail unpackers:
       `unpackTrailPrefix` and zero-allocation `@[inline] parseStrict{1,2,3,4,5,6,7}Trail`,
       returning `(a_0, ..., a_{k-1}, trailStart, trailCnt, ix, progId)` in a single cursor
       pass with exact `Input.parseStrict*` error codes (`Err.notEnoughAccountKeys`, `dupErr`).
    2. Soundness theorems (`ValidSerializedInput.unpackTrailPrefix_ok`,
       `ValidSerializedInput.parseStrict*Trail_ok`) and `TxSlotBundle` lifters
       (`unpackTrailPrefix_bundle`, `parseStrict*Trail_bundle` + `_of_mem_eq` for CPI states).
    3. Bounded trailing-account cursor loop combinators (`walkAccountsLoop`, `findAccountInTrail`)
       with `PureM` / `MemStackOr` / `SvmMetaPres` / `SvmCpiPres` and full `ValidSerializedInput`
       cursor-chain specs (`walkAccountsLoop_spec`, `walkAccountsLoop_pure_spec`,
       `findAccountInTrail_spec`, `findAccountInTrail_memStackOr_spec`) delivering
       `nthCursorAt specs (startIdx + step)` with `isNonDupAcc` / `readPubkey` / `dataPtr` / `dataLen`
       readback and `MemStackOr` framing.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `bv_decide`, ZERO `native_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.TypedAccounts
import LeanSVM.Verify.LoopFrame

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Types, Cursor Aliases, & Single-Pass Trailing-Account Unpackers -/

/-- Instruction data slice type alias (`ByteSlice`). -/
abbrev IxData := ByteSlice

/-- Pointer to the `k`-th serialized account cursor (`accPtr input specs k`). -/
abbrev nthCursorAt (input : Ptr) (specs : List SerializedAccSpec) (k : Nat) : Ptr :=
  accPtr input specs k

/-- Zero-overhead check whether an `AccountView` is a non-duplicate account (`[acc + 0] == 0xFF`). -/
@[inline] def isNonDupAcc (acc : AccountView) : SolanaM Bool := do
  let d ← rawLoadU8 acc
  return d == ABI.nonDupMarker

theorem isNonDupAcc_pureM (acc : AccountView) : PureM (isNonDupAcc acc) :=
  PureM.bind (PureM.rawLoadU8 acc) (fun _ => PureM.pure _)

theorem isNonDupAcc_ok_iff (acc : AccountView) (b : Bool) (s s' : SvmState) :
    isNonDupAcc acc s = .ok b s' ↔ b = (s.mem acc == ABI.nonDupMarker) ∧ s' = s := by
  unfold isNonDupAcc
  rw [bind_ok_iff]
  simp only [rawLoadU8_ok_iff, pure_ok_iff]
  constructor
  · rintro ⟨d, _, ⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨s'.readU8 acc, s', ⟨rfl, rfl⟩, rfl, rfl⟩

private def walkTrailPrefixAux (cur : AccountView) : Nat → SolanaM (List AccountView × Ptr)
  | 0 => pure ([], cur)
  | k + 1 => do
    let nxt ← AccountView.nextCursor cur
    let (rest, trailStart) ← walkTrailPrefixAux nxt k
    pure (cur :: rest, trailStart)

private def checkAllNonDup : List AccountView → UInt64 → SolanaM Unit
  | [], _ => pure ()
  | a :: rest, err => do
    AccountView.requireNonDup a err
    checkAllNonDup rest err

private theorem walkTrailPrefixAux_pureM (cur : AccountView) (k : Nat) :
    PureM (walkTrailPrefixAux cur k) := by
  induction k generalizing cur with
  | zero => exact PureM.pure ([], cur)
  | succ n ih =>
    unfold walkTrailPrefixAux
    exact PureM.bind (PureM.nextCursor cur) fun nxt =>
      PureM.bind (ih nxt) fun _ => PureM.pure _

private theorem checkAllNonDup_pureM (accs : List AccountView) (err : UInt64) :
    PureM (checkAllNonDup accs err) := by
  induction accs with
  | nil => exact PureM.pure ()
  | cons a rest ih =>
    unfold checkAllNonDup
    exact PureM.bind (PureM.requireNonDup a err) fun _ => ih

/-- Generic single-pass prefix+trail unpacker for `k` fixed strict non-duplicate accounts
    followed by `trailCnt = n - k` trailing accounts starting at `trailStart`. -/
@[inline] def unpackTrailPrefix (input : Ptr) (k : Nat)
    (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM (List AccountView × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= UInt64.ofNat k) Err.notEnoughAccountKeys
  let (accs, trailStart) ← walkTrailPrefixAux (Input.firstAccount input) k
  let trailCnt := n - UInt64.ofNat k
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  checkAllNonDup accs dupErr
  return (accs, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

/-- Single-pass strict 1-account + trailing-cursor unpacker (`a0, trailStart, trailCnt, ix, progId`). -/
@[inline] def parseStrict1Trail (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM (AccountView × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 1) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  let trailStart ← AccountView.nextCursor a0
  let trailCnt := n - 1
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  AccountView.requireNonDup a0 dupErr
  return (a0, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

/-- Single-pass strict 2-account + trailing-cursor unpacker. -/
@[inline] def parseStrict2Trail (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM (AccountView × AccountView × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 2) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  let a1 ← AccountView.nextCursor a0
  let trailStart ← AccountView.nextCursor a1
  let trailCnt := n - 2
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  AccountView.requireNonDup a0 dupErr
  AccountView.requireNonDup a1 dupErr
  return (a0, a1, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

/-- Single-pass strict 3-account + trailing-cursor unpacker. -/
@[inline] def parseStrict3Trail (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM (AccountView × AccountView × AccountView × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 3) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  let a1 ← AccountView.nextCursor a0
  let a2 ← AccountView.nextCursor a1
  let trailStart ← AccountView.nextCursor a2
  let trailCnt := n - 3
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  AccountView.requireNonDup a0 dupErr
  AccountView.requireNonDup a1 dupErr
  AccountView.requireNonDup a2 dupErr
  return (a0, a1, a2, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

/-- Single-pass strict 4-account + trailing-cursor unpacker. -/
@[inline] def parseStrict4Trail (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 4) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  let a1 ← AccountView.nextCursor a0
  let a2 ← AccountView.nextCursor a1
  let a3 ← AccountView.nextCursor a2
  let trailStart ← AccountView.nextCursor a3
  let trailCnt := n - 4
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  AccountView.requireNonDup a0 dupErr
  AccountView.requireNonDup a1 dupErr
  AccountView.requireNonDup a2 dupErr
  AccountView.requireNonDup a3 dupErr
  return (a0, a1, a2, a3, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

/-- Single-pass strict 5-account + trailing-cursor unpacker. -/
@[inline] def parseStrict5Trail (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  let a1 ← AccountView.nextCursor a0
  let a2 ← AccountView.nextCursor a1
  let a3 ← AccountView.nextCursor a2
  let a4 ← AccountView.nextCursor a3
  let trailStart ← AccountView.nextCursor a4
  let trailCnt := n - 5
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  AccountView.requireNonDup a0 dupErr
  AccountView.requireNonDup a1 dupErr
  AccountView.requireNonDup a2 dupErr
  AccountView.requireNonDup a3 dupErr
  AccountView.requireNonDup a4 dupErr
  return (a0, a1, a2, a3, a4, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

/-- Single-pass strict 6-account + trailing-cursor unpacker. -/
@[inline] def parseStrict6Trail (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 6) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  let a1 ← AccountView.nextCursor a0
  let a2 ← AccountView.nextCursor a1
  let a3 ← AccountView.nextCursor a2
  let a4 ← AccountView.nextCursor a3
  let a5 ← AccountView.nextCursor a4
  let trailStart ← AccountView.nextCursor a5
  let trailCnt := n - 6
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  AccountView.requireNonDup a0 dupErr
  AccountView.requireNonDup a1 dupErr
  AccountView.requireNonDup a2 dupErr
  AccountView.requireNonDup a3 dupErr
  AccountView.requireNonDup a4 dupErr
  AccountView.requireNonDup a5 dupErr
  return (a0, a1, a2, a3, a4, a5, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

/-- Single-pass strict 7-account + trailing-cursor unpacker. -/
@[inline] def parseStrict7Trail (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × Ptr × UInt64 × IxData × Ptr) := do
  let n ← Input.numAccounts input
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let a0 := Input.firstAccount input
  let a1 ← AccountView.nextCursor a0
  let a2 ← AccountView.nextCursor a1
  let a3 ← AccountView.nextCursor a2
  let a4 ← AccountView.nextCursor a3
  let a5 ← AccountView.nextCursor a4
  let a6 ← AccountView.nextCursor a5
  let trailStart ← AccountView.nextCursor a6
  let trailCnt := n - 7
  let after ← Input.skipAccounts trailStart trailCnt
  let ixLen ← rawLoadU64 after
  let ixPtr := after + 8
  AccountView.requireNonDup a0 dupErr
  AccountView.requireNonDup a1 dupErr
  AccountView.requireNonDup a2 dupErr
  AccountView.requireNonDup a3 dupErr
  AccountView.requireNonDup a4 dupErr
  AccountView.requireNonDup a5 dupErr
  AccountView.requireNonDup a6 dupErr
  return (a0, a1, a2, a3, a4, a5, a6, trailStart, trailCnt, { ptr := ixPtr, len := ixLen }, ixPtr + ixLen)

theorem unpackTrailPrefix_pureM (input : Ptr) (k : Nat) (dupErr : UInt64 := Err.invalidAccountData) :
    PureM (unpackTrailPrefix input k dupErr) :=
  PureM.bind (PureM.numAccounts input) fun _ =>
  PureM.bind (PureM.require _ _) fun _ =>
  PureM.bind (walkTrailPrefixAux_pureM _ k) fun ⟨accs, _⟩ =>
  PureM.bind (PureM.skipAccounts _ _) fun _ =>
  PureM.bind (PureM.rawLoadU64 _) fun _ =>
  PureM.bind (checkAllNonDup_pureM accs dupErr) fun _ => PureM.pure _

/-! ### 2. Single-Pass Unpacker Soundness (`ValidSerializedInput` & `TxSlotBundle`) -/

private theorem firstAccount_eq_nthCursorAt (input : Ptr) (specs : List SerializedAccSpec) :
    Input.firstAccount input = nthCursorAt input specs 0 := by
  unfold Input.firstAccount nthCursorAt accPtr
  have h0 : accOffsetNat specs 0 = 0 := by cases specs <;> rfl
  rw [h0]; exact (u64_add_0 _).symm

private theorem parseTrail_head_ok {β : Type} {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {k : Nat} (hk64 : k < 2 ^ 64)
    {rest : UInt64 → SolanaM β} {res : β}
    (h : (Input.numAccounts input >>= fun n =>
      SolanaM.require (n >= UInt64.ofNat k) Err.notEnoughAccountKeys >>= fun _ => rest n) s = .ok res s') :
    k ≤ specs.length ∧
    UInt64.ofNat specs.length - UInt64.ofNat k = UInt64.ofNat (specs.length - k) ∧
    (UInt64.ofNat (specs.length - k)).toNat = specs.length - k ∧
    rest (UInt64.ofNat specs.length) s = .ok res s' := by
  rw [bind_ok_iff] at h
  rcases h with ⟨n, s1, hn, hreq⟩
  unfold Input.numAccounts at hn
  rw [rawLoadU64_ok_iff] at hn; rcases hn with ⟨rfl, rfl⟩
  rw [bind_ok_iff] at hreq
  rcases hreq with ⟨_, s2, hcond, hrest⟩
  rw [require_ok_iff] at hcond; rcases hcond with ⟨hge, rfl⟩
  rw [decide_eq_true_eq] at hge
  have hlen : k ≤ specs.length := by
    rw [hv.numAccsEq] at hge
    have := UInt64.le_iff_toNat_le.mp hge
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, Nat.mod_eq_of_lt hk64] at this
    exact this
  have hSub : UInt64.ofNat specs.length - UInt64.ofNat k = UInt64.ofNat (specs.length - k) := by
    apply UInt64.toNat_inj.mp
    rw [u64_sub_toNat_noWrap, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hv.lenLt64, Nat.mod_eq_of_lt hk64,
        Nat.mod_eq_of_lt (by have := hv.lenLt64; omega)]
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hv.lenLt64]
    exact hlen
  have hRemNat : (UInt64.ofNat (specs.length - k)).toNat = specs.length - k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hv.lenLt64; omega)]
  rw [hv.numAccsEq] at hrest
  exact ⟨hlen, hSub, hRemNat, hrest⟩

private theorem bind_skipAccounts_valid_ok {β : Type} {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {k : Nat} (hk : k ≤ specs.length)
    (f : Ptr → SolanaM β) {res : β}
    (h : (Input.skipAccounts (nthCursorAt input specs k) (UInt64.ofNat (specs.length - k)) >>= f) s = .ok res s') :
    f (afterAccsPtr input specs) s = .ok res s' := by
  rw [bind_ok_iff] at h
  rcases h with ⟨_, _, hSk, hF⟩
  rw [hv.skipAccounts_valid k hk] at hSk; cases hSk; exact hF

private theorem bind_ixLen_valid_ok {β : Type} {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen)
    (f : UInt64 → SolanaM β) {res : β}
    (h : (rawLoadU64 (afterAccsPtr input specs) >>= f) s = .ok res s') :
    f ixLen s = .ok res s' := by
  rw [bind_ok_iff] at h
  rcases h with ⟨len, s1, hL, hF⟩
  rw [rawLoadU64_ok_iff] at hL; rcases hL with ⟨rfl, rfl⟩
  rw [hv.ixLenEq] at hF; exact hF

private theorem bind_requireNonDup_valid_ok {β : Type} {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {i : Nat} (hi : i < specs.length)
    (f : Unit → SolanaM β) {res : β}
    (h : (AccountView.requireNonDup (nthCursorAt input specs i) dupErr >>= f) s = .ok res s') :
    (specs[i]'hi).isDup = false ∧ f () s = .ok res s' := by
  rw [bind_ok_iff] at h
  rcases h with ⟨_, s1, hR, hF⟩
  rw [AccountView.requireNonDup_ok_iff] at hR; rcases hR with ⟨hMark, rfl⟩
  exact ⟨nonDup_of_marker_on_validInput hv hi hMark, hF⟩

private theorem walkTrailPrefixAux_valid {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) :
    ∀ (rem idx : Nat), idx + rem ≤ specs.length →
      walkTrailPrefixAux (nthCursorAt input specs idx) rem s =
        .ok (List.ofFn (fun i : Fin rem => nthCursorAt input specs (idx + i.val)),
             nthCursorAt input specs (idx + rem)) s := by
  intro rem
  induction rem with
  | zero => intro idx _; rfl
  | succ r ih =>
    intro idx hle
    unfold walkTrailPrefixAux
    rw [bind_ok_iff]
    refine ⟨nthCursorAt input specs (idx + 1), s, hv.nextCursor_at (by omega), ?_⟩
    rw [bind_ok_iff]
    refine ⟨(List.ofFn (fun i : Fin r => nthCursorAt input specs (idx + 1 + i.val)),
             nthCursorAt input specs (idx + 1 + r)), s, ih (idx + 1) (by omega), ?_⟩
    simp only [pure_ok_iff, Prod.mk.injEq, and_true]
    constructor
    · rw [List.ofFn_succ]; congr 2
      funext j; exact congrArg (nthCursorAt input specs) (by simp [Fin.val_succ]; omega)
    · rw [show idx + 1 + r = idx + (r + 1) by omega]

private theorem checkAllNonDup_valid_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) :
    ∀ (k : Nat) (hk : k ≤ specs.length),
      checkAllNonDup (List.ofFn (fun i : Fin k => nthCursorAt input specs i.val)) dupErr s = .ok () s' →
      s' = s ∧ ∀ (i : Nat) (hi : i < k), (specs[i]'(by omega)).isDup = false := by
  intro k hk h
  have hPure : s' = s := checkAllNonDup_pureM _ dupErr s () s' h
  subst hPure
  refine ⟨rfl, ?_⟩
  suffices ∀ (start : Nat) (rem : Nat) (hB : start + rem ≤ specs.length),
      checkAllNonDup (List.ofFn (fun i : Fin rem => nthCursorAt input specs (start + i.val))) dupErr s' = .ok () s' →
      ∀ (j : Nat) (hj : j < rem), (specs[start + j]'(by omega)).isDup = false by
    intro i hi; simpa using this 0 k (by simpa using hk) (by simpa using h) i hi
  intro start rem
  induction rem generalizing start with
  | zero => intro _ _ j hj; omega
  | succ r ih =>
    intro hB hC j hj
    rw [List.ofFn_succ] at hC
    unfold checkAllNonDup at hC
    rcases (bind_ok_iff ..).mp hC with ⟨_, s1, hReq, hTail⟩
    rw [AccountView.requireNonDup_ok_iff] at hReq; rcases hReq with ⟨hMark, hS1⟩
    rw [hS1] at hTail
    cases j with
    | zero => exact nonDup_of_marker_on_validInput hv (by omega) (by simpa using hMark)
    | succ j' =>
      have hTail' : checkAllNonDup
          (List.ofFn (fun i : Fin r => nthCursorAt input specs (start + 1 + i.val))) dupErr s' = .ok () s' := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hTail
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (start + 1) (by omega) hTail' j' (by omega)

/-- Soundness of generic single-pass `unpackTrailPrefix` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.unpackTrailPrefix_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64} {k : Nat} (hk64 : k < 2 ^ 64)
    {accs : List AccountView} {trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : unpackTrailPrefix input k dupErr s = .ok (accs, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ _ : k ≤ specs.length,
      accs = List.ofFn (fun i : Fin k => nthCursorAt input specs i.val) ∧
      trailStart = nthCursorAt input specs k ∧
      trailCnt = UInt64.ofNat (specs.length - k) ∧
      trailCnt.toNat = specs.length - k ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      ∀ (i : Nat) (hi : i < k), (specs[i]'(by omega)).isDup = false := by
  unfold unpackTrailPrefix at h
  obtain ⟨hk, hSub, hRemNat, h1⟩ := parseTrail_head_ok hv hk64 h
  rw [bind_ok_iff] at h1
  rcases h1 with ⟨⟨accs', ts'⟩, s1, hWalk, h2⟩
  rw [firstAccount_eq_nthCursorAt input specs, walkTrailPrefixAux_valid hv k 0 (by omega)] at hWalk
  cases hWalk
  simp only [Nat.zero_add] at h2
  rw [hSub] at h2
  have h3 := bind_skipAccounts_valid_ok hv hk _ h2
  have h4 := bind_ixLen_valid_ok hv _ h3
  rcases (bind_ok_iff ..).mp h4 with ⟨_, s2, hChk, hRet⟩
  have ⟨hs2, hAllNd⟩ := checkAllNonDup_valid_ok hv k hk hChk
  subst hs2
  rw [pure_ok_iff] at hRet; rcases hRet with ⟨hEq, rfl⟩
  cases hEq
  exact ⟨rfl, hk, rfl, rfl, rfl, hRemNat, rfl, rfl, hAllNd⟩

/-- Soundness of `parseStrict1Trail` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict1Trail_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : parseStrict1Trail input dupErr s = .ok (a0, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ _ : 1 ≤ specs.length,
      a0 = nthCursorAt input specs 0 ∧
      trailStart = nthCursorAt input specs 1 ∧
      trailCnt = UInt64.ofNat (specs.length - 1) ∧ trailCnt.toNat = specs.length - 1 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false := by
  unfold parseStrict1Trail at h
  obtain ⟨hk, hSub, hRemNat, h1⟩ := parseTrail_head_ok hv (k := 1) (by decide) h
  rw [firstAccount_eq_nthCursorAt input specs] at h1
  have h2 := bind_nextCursor_at_ok hv (k := 0) (by omega) _ h1
  rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, hSub] at h2
  have h3 := bind_skipAccounts_valid_ok hv hk _ h2
  have h4 := bind_ixLen_valid_ok hv _ h3
  obtain ⟨m0, h4⟩ := bind_requireNonDup_valid_ok hv (i := 0) (by omega) _ h4
  rw [pure_ok_iff] at h4; rcases h4 with ⟨hEq, rfl⟩; cases hEq
  exact ⟨rfl, hk, rfl, rfl, rfl, hRemNat, rfl, rfl, m0⟩

/-- Soundness of `parseStrict2Trail` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict2Trail_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : parseStrict2Trail input dupErr s = .ok (a0, a1, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ _ : 2 ≤ specs.length,
      a0 = nthCursorAt input specs 0 ∧ a1 = nthCursorAt input specs 1 ∧
      trailStart = nthCursorAt input specs 2 ∧
      trailCnt = UInt64.ofNat (specs.length - 2) ∧ trailCnt.toNat = specs.length - 2 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false := by
  unfold parseStrict2Trail at h
  obtain ⟨hk, hSub, hRemNat, h1⟩ := parseTrail_head_ok hv (k := 2) (by decide) h
  rw [firstAccount_eq_nthCursorAt input specs] at h1
  have h2 := bind_nextCursor_at_ok hv (k := 0) (by omega) _ h1
  have h2 := bind_nextCursor_at_ok hv (k := 1) (by omega) _ h2
  rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, hSub] at h2
  have h3 := bind_skipAccounts_valid_ok hv hk _ h2
  have h4 := bind_ixLen_valid_ok hv _ h3
  obtain ⟨m0, h4⟩ := bind_requireNonDup_valid_ok hv (i := 0) (by omega) _ h4
  obtain ⟨m1, h4⟩ := bind_requireNonDup_valid_ok hv (i := 1) (by omega) _ h4
  rw [pure_ok_iff] at h4; rcases h4 with ⟨hEq, rfl⟩; cases hEq
  exact ⟨rfl, hk, rfl, rfl, rfl, rfl, hRemNat, rfl, rfl, m0, m1⟩

/-- Soundness of `parseStrict3Trail` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict3Trail_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : parseStrict3Trail input dupErr s = .ok (a0, a1, a2, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ _ : 3 ≤ specs.length,
      a0 = nthCursorAt input specs 0 ∧ a1 = nthCursorAt input specs 1 ∧
      a2 = nthCursorAt input specs 2 ∧ trailStart = nthCursorAt input specs 3 ∧
      trailCnt = UInt64.ofNat (specs.length - 3) ∧ trailCnt.toNat = specs.length - 3 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false := by
  unfold parseStrict3Trail at h
  obtain ⟨hk, hSub, hRemNat, h1⟩ := parseTrail_head_ok hv (k := 3) (by decide) h
  rw [firstAccount_eq_nthCursorAt input specs] at h1
  have h2 := bind_nextCursor_at_ok hv (k := 0) (by omega) _ h1
  have h2 := bind_nextCursor_at_ok hv (k := 1) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 2) (by omega) _ h2
  rw [show (3 : UInt64) = UInt64.ofNat 3 from rfl, hSub] at h2
  have h3 := bind_skipAccounts_valid_ok hv hk _ h2
  have h4 := bind_ixLen_valid_ok hv _ h3
  obtain ⟨m0, h4⟩ := bind_requireNonDup_valid_ok hv (i := 0) (by omega) _ h4
  obtain ⟨m1, h4⟩ := bind_requireNonDup_valid_ok hv (i := 1) (by omega) _ h4
  obtain ⟨m2, h4⟩ := bind_requireNonDup_valid_ok hv (i := 2) (by omega) _ h4
  rw [pure_ok_iff] at h4; rcases h4 with ⟨hEq, rfl⟩; cases hEq
  exact ⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, hRemNat, rfl, rfl, m0, m1, m2⟩

/-- Soundness of `parseStrict4Trail` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict4Trail_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : parseStrict4Trail input dupErr s = .ok (a0, a1, a2, a3, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ _ : 4 ≤ specs.length,
      a0 = nthCursorAt input specs 0 ∧ a1 = nthCursorAt input specs 1 ∧
      a2 = nthCursorAt input specs 2 ∧ a3 = nthCursorAt input specs 3 ∧
      trailStart = nthCursorAt input specs 4 ∧
      trailCnt = UInt64.ofNat (specs.length - 4) ∧ trailCnt.toNat = specs.length - 4 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false := by
  unfold parseStrict4Trail at h
  obtain ⟨hk, hSub, hRemNat, h1⟩ := parseTrail_head_ok hv (k := 4) (by decide) h
  rw [firstAccount_eq_nthCursorAt input specs] at h1
  have h2 := bind_nextCursor_at_ok hv (k := 0) (by omega) _ h1
  have h2 := bind_nextCursor_at_ok hv (k := 1) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 2) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 3) (by omega) _ h2
  rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, hSub] at h2
  have h3 := bind_skipAccounts_valid_ok hv hk _ h2
  have h4 := bind_ixLen_valid_ok hv _ h3
  obtain ⟨m0, h4⟩ := bind_requireNonDup_valid_ok hv (i := 0) (by omega) _ h4
  obtain ⟨m1, h4⟩ := bind_requireNonDup_valid_ok hv (i := 1) (by omega) _ h4
  obtain ⟨m2, h4⟩ := bind_requireNonDup_valid_ok hv (i := 2) (by omega) _ h4
  obtain ⟨m3, h4⟩ := bind_requireNonDup_valid_ok hv (i := 3) (by omega) _ h4
  rw [pure_ok_iff] at h4; rcases h4 with ⟨hEq, rfl⟩; cases hEq
  exact ⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, hRemNat, rfl, rfl, m0, m1, m2, m3⟩

/-- Soundness of `parseStrict5Trail` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict5Trail_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 a4 trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : parseStrict5Trail input dupErr s = .ok (a0, a1, a2, a3, a4, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ _ : 5 ≤ specs.length,
      a0 = nthCursorAt input specs 0 ∧ a1 = nthCursorAt input specs 1 ∧
      a2 = nthCursorAt input specs 2 ∧ a3 = nthCursorAt input specs 3 ∧
      a4 = nthCursorAt input specs 4 ∧ trailStart = nthCursorAt input specs 5 ∧
      trailCnt = UInt64.ofNat (specs.length - 5) ∧ trailCnt.toNat = specs.length - 5 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false := by
  unfold parseStrict5Trail at h
  obtain ⟨hk, hSub, hRemNat, h1⟩ := parseTrail_head_ok hv (k := 5) (by decide) h
  rw [firstAccount_eq_nthCursorAt input specs] at h1
  have h2 := bind_nextCursor_at_ok hv (k := 0) (by omega) _ h1
  have h2 := bind_nextCursor_at_ok hv (k := 1) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 2) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 3) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 4) (by omega) _ h2
  rw [show (5 : UInt64) = UInt64.ofNat 5 from rfl, hSub] at h2
  have h3 := bind_skipAccounts_valid_ok hv hk _ h2
  have h4 := bind_ixLen_valid_ok hv _ h3
  obtain ⟨m0, h4⟩ := bind_requireNonDup_valid_ok hv (i := 0) (by omega) _ h4
  obtain ⟨m1, h4⟩ := bind_requireNonDup_valid_ok hv (i := 1) (by omega) _ h4
  obtain ⟨m2, h4⟩ := bind_requireNonDup_valid_ok hv (i := 2) (by omega) _ h4
  obtain ⟨m3, h4⟩ := bind_requireNonDup_valid_ok hv (i := 3) (by omega) _ h4
  obtain ⟨m4, h4⟩ := bind_requireNonDup_valid_ok hv (i := 4) (by omega) _ h4
  rw [pure_ok_iff] at h4; rcases h4 with ⟨hEq, rfl⟩; cases hEq
  exact ⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRemNat, rfl, rfl, m0, m1, m2, m3, m4⟩

/-- Soundness of `parseStrict6Trail` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict6Trail_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 a4 a5 trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : parseStrict6Trail input dupErr s = .ok (a0, a1, a2, a3, a4, a5, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ _ : 6 ≤ specs.length,
      a0 = nthCursorAt input specs 0 ∧ a1 = nthCursorAt input specs 1 ∧
      a2 = nthCursorAt input specs 2 ∧ a3 = nthCursorAt input specs 3 ∧
      a4 = nthCursorAt input specs 4 ∧ a5 = nthCursorAt input specs 5 ∧
      trailStart = nthCursorAt input specs 6 ∧
      trailCnt = UInt64.ofNat (specs.length - 6) ∧ trailCnt.toNat = specs.length - 6 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false := by
  unfold parseStrict6Trail at h
  obtain ⟨hk, hSub, hRemNat, h1⟩ := parseTrail_head_ok hv (k := 6) (by decide) h
  rw [firstAccount_eq_nthCursorAt input specs] at h1
  have h2 := bind_nextCursor_at_ok hv (k := 0) (by omega) _ h1
  have h2 := bind_nextCursor_at_ok hv (k := 1) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 2) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 3) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 4) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 5) (by omega) _ h2
  rw [show (6 : UInt64) = UInt64.ofNat 6 from rfl, hSub] at h2
  have h3 := bind_skipAccounts_valid_ok hv hk _ h2
  have h4 := bind_ixLen_valid_ok hv _ h3
  obtain ⟨m0, h4⟩ := bind_requireNonDup_valid_ok hv (i := 0) (by omega) _ h4
  obtain ⟨m1, h4⟩ := bind_requireNonDup_valid_ok hv (i := 1) (by omega) _ h4
  obtain ⟨m2, h4⟩ := bind_requireNonDup_valid_ok hv (i := 2) (by omega) _ h4
  obtain ⟨m3, h4⟩ := bind_requireNonDup_valid_ok hv (i := 3) (by omega) _ h4
  obtain ⟨m4, h4⟩ := bind_requireNonDup_valid_ok hv (i := 4) (by omega) _ h4
  obtain ⟨m5, h4⟩ := bind_requireNonDup_valid_ok hv (i := 5) (by omega) _ h4
  rw [pure_ok_iff] at h4; rcases h4 with ⟨hEq, rfl⟩; cases hEq
  exact ⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRemNat, rfl, rfl, m0, m1, m2, m3, m4, m5⟩

/-- Soundness of `parseStrict7Trail` under `ValidSerializedInput`. -/
theorem ValidSerializedInput.parseStrict7Trail_ok {s s' : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen dupErr : UInt64}
    {a0 a1 a2 a3 a4 a5 a6 trailStart trailCnt : UInt64} {ix : IxData} {pid : Ptr}
    (hv : ValidSerializedInput s input specs ixLen)
    (h : parseStrict7Trail input dupErr s = .ok (a0, a1, a2, a3, a4, a5, a6, trailStart, trailCnt, ix, pid) s') :
    s' = s ∧ ∃ _ : 7 ≤ specs.length,
      a0 = nthCursorAt input specs 0 ∧ a1 = nthCursorAt input specs 1 ∧
      a2 = nthCursorAt input specs 2 ∧ a3 = nthCursorAt input specs 3 ∧
      a4 = nthCursorAt input specs 4 ∧ a5 = nthCursorAt input specs 5 ∧
      a6 = nthCursorAt input specs 6 ∧ trailStart = nthCursorAt input specs 7 ∧
      trailCnt = UInt64.ofNat (specs.length - 7) ∧ trailCnt.toNat = specs.length - 7 ∧
      ix = { ptr := afterAccsPtr input specs + 8, len := ixLen } ∧
      pid = afterAccsPtr input specs + 8 + ixLen ∧
      (specs[0]'(by omega)).isDup = false ∧ (specs[1]'(by omega)).isDup = false ∧
      (specs[2]'(by omega)).isDup = false ∧ (specs[3]'(by omega)).isDup = false ∧
      (specs[4]'(by omega)).isDup = false ∧ (specs[5]'(by omega)).isDup = false ∧
      (specs[6]'(by omega)).isDup = false := by
  unfold parseStrict7Trail at h
  obtain ⟨hk, hSub, hRemNat, h1⟩ := parseTrail_head_ok hv (k := 7) (by decide) h
  rw [firstAccount_eq_nthCursorAt input specs] at h1
  have h2 := bind_nextCursor_at_ok hv (k := 0) (by omega) _ h1
  have h2 := bind_nextCursor_at_ok hv (k := 1) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 2) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 3) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 4) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 5) (by omega) _ h2
  have h2 := bind_nextCursor_at_ok hv (k := 6) (by omega) _ h2
  rw [show (7 : UInt64) = UInt64.ofNat 7 from rfl, hSub] at h2
  have h3 := bind_skipAccounts_valid_ok hv hk _ h2
  have h4 := bind_ixLen_valid_ok hv _ h3
  obtain ⟨m0, h4⟩ := bind_requireNonDup_valid_ok hv (i := 0) (by omega) _ h4
  obtain ⟨m1, h4⟩ := bind_requireNonDup_valid_ok hv (i := 1) (by omega) _ h4
  obtain ⟨m2, h4⟩ := bind_requireNonDup_valid_ok hv (i := 2) (by omega) _ h4
  obtain ⟨m3, h4⟩ := bind_requireNonDup_valid_ok hv (i := 3) (by omega) _ h4
  obtain ⟨m4, h4⟩ := bind_requireNonDup_valid_ok hv (i := 4) (by omega) _ h4
  obtain ⟨m5, h4⟩ := bind_requireNonDup_valid_ok hv (i := 5) (by omega) _ h4
  obtain ⟨m6, h4⟩ := bind_requireNonDup_valid_ok hv (i := 6) (by omega) _ h4
  rw [pure_ok_iff] at h4; rcases h4 with ⟨hEq, rfl⟩; cases hEq
  exact ⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRemNat, rfl, rfl, m0, m1, m2, m3, m4, m5, m6⟩

private def mkStrictTrailBundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {k : Nat}
    (hk : k ≤ (txAccSpecs c metas signers).length)
    (hNd : ∀ (i : Nat) (hi : i < k),
      ((txAccSpecs c metas signers)[i]'(by omega)).isDup = false) :
    TxSlotBundle c metas signers ix progId k :=
  mkStrictBundle hB (by rw [txAccSpecs_length] at hk; exact hk) (fun i => hNd i.val i.isLt)

/-- Lift `unpackTrailPrefix` into `TxSlotBundle` + exact trailing cursor & count. -/
theorem unpackTrailPrefix_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {k : Nat} (hk64 : k < 2 ^ 64) {dupErr : UInt64}
    {accs : List AccountView} {trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (h : unpackTrailPrefix ACC_MEM_LO k dupErr s = .ok (accs, trailStart, trailCnt, ixS, pid) s') :
    s' = s ∧ ∃ b : TxSlotBundle c metas signers ix progId k,
      (∀ i, b.nonDup i = true) ∧
      accs = List.ofFn (fun i : Fin k => b.slotPtr i.val) ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs k ∧
      trailCnt = UInt64.ofNat (b.specs.length - k) ∧ trailCnt.toNat = b.specs.length - k ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = b.progIdPtr := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, hCnt, rfl, rfl, hNd⟩ := hv.unpackTrailPrefix_ok hk64 h
  exact ⟨rfl, mkStrictTrailBundle hB hL hNd, fun _ => rfl, rfl, rfl, rfl, hCnt, rfl, rfl⟩

theorem parseStrict1Trail_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {dupErr : UInt64} {a0 trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (h : parseStrict1Trail ACC_MEM_LO dupErr s = .ok (a0, trailStart, trailCnt, ixS, pid) s') :
    s' = s ∧ ∃ b : TxSlotBundle c metas signers ix progId 1,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs 1 ∧
      trailCnt = UInt64.ofNat (b.specs.length - 1) ∧ trailCnt.toNat = b.specs.length - 1 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = b.progIdPtr := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, hCnt, rfl, rfl, m0⟩ := hv.parseStrict1Trail_ok h
  exact ⟨rfl, mkStrictTrailBundle hB hL (fun | 0, _ => m0), fun _ => rfl, rfl, rfl, rfl, hCnt, rfl, rfl⟩

theorem parseStrict2Trail_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {dupErr : UInt64} {a0 a1 trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (h : parseStrict2Trail ACC_MEM_LO dupErr s = .ok (a0, a1, trailStart, trailCnt, ixS, pid) s') :
    s' = s ∧ ∃ b : TxSlotBundle c metas signers ix progId 2,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs 2 ∧
      trailCnt = UInt64.ofNat (b.specs.length - 2) ∧ trailCnt.toNat = b.specs.length - 2 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = b.progIdPtr := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, hCnt, rfl, rfl, m0, m1⟩ := hv.parseStrict2Trail_ok h
  exact ⟨rfl, mkStrictTrailBundle hB hL (fun | 0, _ => m0 | 1, _ => m1), fun _ => rfl,
    rfl, rfl, rfl, rfl, hCnt, rfl, rfl⟩

theorem parseStrict3Trail_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {dupErr : UInt64} {a0 a1 a2 trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (h : parseStrict3Trail ACC_MEM_LO dupErr s = .ok (a0, a1, a2, trailStart, trailCnt, ixS, pid) s') :
    s' = s ∧ ∃ b : TxSlotBundle c metas signers ix progId 3,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs 3 ∧
      trailCnt = UInt64.ofNat (b.specs.length - 3) ∧ trailCnt.toNat = b.specs.length - 3 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = b.progIdPtr := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl, m0, m1, m2⟩ := hv.parseStrict3Trail_ok h
  exact ⟨rfl, mkStrictTrailBundle hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2), fun _ => rfl,
    rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl⟩

theorem parseStrict4Trail_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {dupErr : UInt64} {a0 a1 a2 a3 trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (h : parseStrict4Trail ACC_MEM_LO dupErr s = .ok (a0, a1, a2, a3, trailStart, trailCnt, ixS, pid) s') :
    s' = s ∧ ∃ b : TxSlotBundle c metas signers ix progId 4,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs 4 ∧
      trailCnt = UInt64.ofNat (b.specs.length - 4) ∧ trailCnt.toNat = b.specs.length - 4 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = b.progIdPtr := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl, m0, m1, m2, m3⟩ := hv.parseStrict4Trail_ok h
  exact ⟨rfl, mkStrictTrailBundle hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3), fun _ => rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl⟩

theorem parseStrict5Trail_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {dupErr : UInt64} {a0 a1 a2 a3 a4 trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (h : parseStrict5Trail ACC_MEM_LO dupErr s = .ok (a0, a1, a2, a3, a4, trailStart, trailCnt, ixS, pid) s') :
    s' = s ∧ ∃ b : TxSlotBundle c metas signers ix progId 5,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs 5 ∧
      trailCnt = UInt64.ofNat (b.specs.length - 5) ∧ trailCnt.toNat = b.specs.length - 5 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = b.progIdPtr := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl, m0, m1, m2, m3, m4⟩ := hv.parseStrict5Trail_ok h
  exact ⟨rfl, mkStrictTrailBundle hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4),
    fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl⟩

theorem parseStrict6Trail_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (h : parseStrict6Trail ACC_MEM_LO dupErr s = .ok (a0, a1, a2, a3, a4, a5, trailStart, trailCnt, ixS, pid) s') :
    s' = s ∧ ∃ b : TxSlotBundle c metas signers ix progId 6,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ a5 = b.slotPtr 5 ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs 6 ∧
      trailCnt = UInt64.ofNat (b.specs.length - 6) ∧ trailCnt.toNat = b.specs.length - 6 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = b.progIdPtr := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl, m0, m1, m2, m3, m4, m5⟩ := hv.parseStrict6Trail_ok h
  exact ⟨rfl, mkStrictTrailBundle hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5),
    fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl⟩

theorem parseStrict7Trail_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 a6 trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {s s' : SvmState} (hMem : s.mem = (serializeTx c metas signers ix progId).mem)
    (h : parseStrict7Trail ACC_MEM_LO dupErr s = .ok (a0, a1, a2, a3, a4, a5, a6, trailStart, trailCnt, ixS, pid) s') :
    s' = s ∧ ∃ b : TxSlotBundle c metas signers ix progId 7,
      (∀ i, b.nonDup i = true) ∧ a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ a5 = b.slotPtr 5 ∧ a6 = b.slotPtr 6 ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs 7 ∧
      trailCnt = UInt64.ofNat (b.specs.length - 7) ∧ trailCnt.toNat = b.specs.length - 7 ∧
      ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧
      pid = b.progIdPtr := by
  have hv := validSerializedInput_of_mem_eq hMem (serializeTx_valid_input_of_bounds c metas signers ix progId hB)
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl, m0, m1, m2, m3, m4, m5, m6⟩ := hv.parseStrict7Trail_ok h
  exact ⟨rfl, mkStrictTrailBundle hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5 | 6, _ => m6),
    fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCnt, rfl, rfl⟩

/-! ### 3. Bounded Trailing-Account Cursor Loops (`walkAccountsLoop`, `findAccountInTrail`) -/

/-- Bounded trailing-account cursor loop advancing `cur ← AccountView.nextCursor cur`
    over `rem` trailing accounts starting at `cur`, carrying accumulator `acc : α`. -/
def walkAccountsLoop {α : Type} (cur : AccountView) (rem : UInt64)
    (body : AccountView → α → SolanaM α) (acc : α)
    (fuel : Nat := rem.toNat) : SolanaM α :=
  match fuel with
  | 0 => pure acc
  | fuel' + 1 =>
    if rem == 0 then pure acc
    else do
      let acc' ← body cur acc
      let nxt ← AccountView.nextCursor cur
      walkAccountsLoop nxt (rem - 1) body acc' fuel'

/-- Bounded early-exit search over `rem` trailing accounts starting at `cur`.
    Returns `some cur` on the first cursor where `pred cur` returns `true`, or `none`. -/
def findAccountInTrail (cur : AccountView) (rem : UInt64)
    (pred : AccountView → SolanaM Bool)
    (fuel : Nat := rem.toNat) : SolanaM (Option AccountView) :=
  match fuel with
  | 0 => pure none
  | fuel' + 1 =>
    if rem == 0 then pure none
    else do
      let hit ← pred cur
      if hit then pure (some cur)
      else do
        let nxt ← AccountView.nextCursor cur
        findAccountInTrail nxt (rem - 1) pred fuel'

/-- Exact ABI header byte length of an account slot (`8` for dup stubs, `88` for non-dup accounts). -/
def accHeaderSize (spec : SerializedAccSpec) : UInt64 :=
  if spec.isDup then 8 else 88

theorem ValidSerializedInput.header_spanValid {s : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input specs ixLen) {idx : Nat} (hi : idx < specs.length) :
    SpanValid (nthCursorAt input specs idx) (accHeaderSize (specs[idx]'hi)) := by
  have hpi := hv.accPtr_toNat (Nat.le_of_lt hi)
  have hcur : (nthCursorAt input specs idx).toNat = (accPtr input specs idx).toNat := rfl
  have hLo := hv.aboveAccLo
  have hStackLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hNoW := hv.noWrap
  have hTot := accOffsetNat_add_stride_le_total hi
  have hLe : (accHeaderSize (specs[idx]'hi)).toNat ≤ (specs[idx]'hi).stride.toNat := by
    unfold accHeaderSize SerializedAccSpec.stride
    cases hD : (specs[idx]'hi).isDup
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hSlot := hv.slotsValid idx hi
      unfold ValidAccSlot at hSlot; rw [hD] at hSlot; simp only [Bool.false_eq_true, ↓reduceIte] at hSlot
      have hB := accStride_bounds (specs[idx]'hi).dataLen hSlot.2.2.2.2.2.2.2.2
      have h88 : (88 : UInt64).toNat = 88 := rfl
      rw [h88]; omega
    · simp only [↓reduceIte]; exact Nat.le_refl _
  exact ⟨by omega, by omega⟩

/-- Under `ValidSerializedInput` and `MemStackOr s0 st W` preserving the header of slot `idx`,
    `nextCursor` advances `nthCursorAt input specs idx` to `nthCursorAt input specs (idx + 1)` and
    every header field (`isNonDupAcc`, `readPubkey`, `dataLen`, `dataPtr`, `SpanValid`) matches `s0`! -/
theorem MemStackOr.validInput_cursor_readback {s0 st : SvmState} {input : Ptr}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {W : Ptr → Prop}
    (hv : ValidSerializedInput s0 input specs ixLen) (hMem : MemStackOr s0 st W)
    {idx : Nat} (hi : idx < specs.length)
    (hHdrDisj : ∀ x, inSpan (nthCursorAt input specs idx) (accHeaderSize (specs[idx]'hi)) x → ¬ W x) :
    let cur := nthCursorAt input specs idx
    let spec := specs[idx]'hi
    AccountView.nextCursor cur st = .ok (nthCursorAt input specs (idx + 1)) st ∧
    AccMemUnchanged s0 st cur (accHeaderSize spec) ∧
    isNonDupAcc cur st = .ok (!spec.isDup) st ∧
    (st.mem cur = ABI.nonDupMarker ↔ spec.isDup = false) ∧
    (spec.isDup = false →
      readPubkey st (AccountView.keyPtr cur) = spec.key ∧
      readPubkey st (AccountView.ownerPtr cur) = spec.owner ∧
      AccountView.dataLen cur st = .ok spec.dataLen st ∧
      st.readU64 (cur + ABI.accDataLenOffset) = spec.dataLen ∧
      SpanValid (AccountView.dataPtr cur) spec.dataLen) := by
  intro cur spec
  have hvH : SpanValid cur (accHeaderSize spec) := hv.header_spanValid hi
  have hUnch : AccMemUnchanged s0 st cur (accHeaderSize spec) :=
    hMem.accMemUnchanged hvH hHdrDisj
  have hSlot := hv.slotsValid idx hi
  have h0Mem : st.mem cur = s0.mem cur := by
    have := hUnch.readU8 hvH (off := 0) (by unfold accHeaderSize; cases spec.isDup <;> decide)
    rw [u64_add_0] at this; exact this.symm
  have hMark : st.mem cur = ABI.nonDupMarker ↔ spec.isDup = false := by
    rw [h0Mem]
    unfold ValidAccSlot at hSlot
    cases hD : spec.isDup
    · rw [hD] at hSlot; simp only [Bool.false_eq_true, ↓reduceIte] at hSlot
      exact ⟨fun _ => rfl, fun _ => hSlot.1⟩
    · rw [hD] at hSlot; simp only [↓reduceIte] at hSlot
      exact ⟨fun h => absurd (hSlot.1.symm.trans h) hSlot.2, fun h => by cases h⟩
  have hNonDupOk : isNonDupAcc cur st = .ok (!spec.isDup) st := by
    rw [isNonDupAcc_ok_iff]; refine ⟨?_, rfl⟩
    cases hD : spec.isDup
    · simp only [Bool.not_false]; rw [eq_comm, beq_iff_eq]; exact hMark.mpr hD
    · simp only [Bool.not_true]; rw [eq_comm, beq_eq_false_iff_ne]
      intro hEq; have := hMark.mp hEq; rw [hD] at this; cases this
  have hNonDupFields : spec.isDup = false →
      readPubkey st (AccountView.keyPtr cur) = spec.key ∧
      readPubkey st (AccountView.ownerPtr cur) = spec.owner ∧
      AccountView.dataLen cur st = .ok spec.dataLen st ∧
      st.readU64 (cur + ABI.accDataLenOffset) = spec.dataLen ∧
      SpanValid (AccountView.dataPtr cur) spec.dataLen := by
    intro hnd
    have hSz88 : accHeaderSize spec = 88 := by simp [accHeaderSize, hnd]
    have hv88 : SpanValid cur 88 := by simpa [hSz88] using hvH
    have hU88 : AccMemUnchanged s0 st cur 88 := by simpa [hSz88] using hUnch
    unfold ValidAccSlot at hSlot; rw [hnd] at hSlot; simp only [Bool.false_eq_true, ↓reduceIte] at hSlot
    have hKey : readPubkey st (AccountView.keyPtr cur) = spec.key := by
      change readPubkey st (cur + ABI.accKeyOffset) = spec.key
      rw [← hU88.readPubkey hv88 (by decide)]
      exact hSlot.2.2.2.2.1
    have hOwn : readPubkey st (AccountView.ownerPtr cur) = spec.owner := by
      change readPubkey st (cur + ABI.accOwnerOffset) = spec.owner
      rw [← hU88.readPubkey hv88 (by decide)]
      exact hSlot.2.2.2.2.2.1
    have hDLen : st.readU64 (cur + ABI.accDataLenOffset) = spec.dataLen := by
      rw [← hU88.readU64 hv88 (by decide)]
      exact hSlot.2.2.2.2.2.2.2.1
    have hDLenOk : AccountView.dataLen cur st = .ok spec.dataLen st := by
      unfold AccountView.dataLen; rw [rawLoadU64_ok_iff]; exact ⟨hDLen.symm, rfl⟩
    exact ⟨hKey, hOwn, hDLenOk, hDLen, hv.slot_dataSpanValid hi hnd⟩
  have hNC : AccountView.nextCursor cur st = .ok (nthCursorAt input specs (idx + 1)) st := by
    have hNC0 := hv.nextCursor_at hi
    rw [AccountView.nextCursor_exact] at hNC0 ⊢
    dsimp only [cur]
    rw [h0Mem]
    by_cases hM : s0.mem cur = ABI.nonDupMarker
    · have hnd : spec.isDup = false := nonDup_of_marker_on_validInput hv hi hM
      have hDL : st.readU64 (cur + ABI.accDataLenOffset) =
          s0.readU64 (cur + ABI.accDataLenOffset) := by
        have hSz88 : accHeaderSize spec = 88 := by simp [accHeaderSize, hnd]
        have hv88 : SpanValid cur 88 := by simpa [hSz88] using hvH
        have hU88 : AccMemUnchanged s0 st cur 88 := by simpa [hSz88] using hUnch
        exact (hU88.readU64 hv88 (by decide)).symm
      dsimp only [cur] at h0Mem hM hDL ⊢
      simp only [hM, ↓reduceIte] at hNC0 ⊢
      injection hNC0 with hNxt _
      rw [hDL, hNxt]
    · dsimp only [cur] at h0Mem hM ⊢
      simp only [hM, ↓reduceIte] at hNC0 ⊢
      injection hNC0 with hNxt _
      rw [hNxt]
  exact ⟨hNC, hUnch, hNonDupOk, hMark, hNonDupFields⟩

theorem walkAccountsLoop_pureM {α : Type} {body : AccountView → α → SolanaM α}
    (hb : ∀ c a, PureM (body c a)) (cur : AccountView) (rem : UInt64) (acc : α) (fuel : Nat) :
    PureM (walkAccountsLoop cur rem body acc fuel) := by
  induction fuel generalizing cur rem acc with
  | zero => exact PureM.pure acc
  | succ k ih =>
    unfold walkAccountsLoop
    refine PureM.ite (rem == 0) (fun _ => PureM.pure acc) fun _ => ?_
    exact PureM.bind (hb cur acc) fun acc' =>
      PureM.bind (PureM.nextCursor cur) fun nxt => ih nxt (rem - 1) acc'

theorem findAccountInTrail_pureM {pred : AccountView → SolanaM Bool}
    (hp : ∀ c, PureM (pred c)) (cur : AccountView) (rem : UInt64) (fuel : Nat) :
    PureM (findAccountInTrail cur rem pred fuel) := by
  induction fuel generalizing cur rem with
  | zero => exact PureM.pure none
  | succ k ih =>
    unfold findAccountInTrail
    refine PureM.ite (rem == 0) (fun _ => PureM.pure none) fun _ => ?_
    refine PureM.bind (hp cur) fun hit => ?_
    by_cases h : hit = true <;> simp [h, PureM.pure]
    exact PureM.bind (PureM.nextCursor cur) fun nxt => ih nxt (rem - 1)

theorem walkAccountsLoop_cpiPres {α : Type} {body : AccountView → α → SolanaM α}
    (hb : ∀ c a, SvmCpiPres (body c a)) (cur : AccountView) (rem : UInt64) (acc : α) (fuel : Nat) :
    SvmCpiPres (walkAccountsLoop cur rem body acc fuel) := by
  induction fuel generalizing cur rem acc with
  | zero => exact SvmCpiPres.pure acc
  | succ k ih =>
    unfold walkAccountsLoop
    refine SvmCpiPres.ite (rem == 0) (SvmCpiPres.pure acc) ?_
    exact SvmCpiPres.bind (hb cur acc) fun acc' =>
      SvmCpiPres.bind (SvmCpiPres.of_pureM (PureM.nextCursor cur)) fun nxt => ih nxt (rem - 1) acc'

theorem walkAccountsLoop_metaPres {α : Type} {body : AccountView → α → SolanaM α}
    (hb : ∀ c a, SvmMetaPres (body c a)) (cur : AccountView) (rem : UInt64) (acc : α) (fuel : Nat) :
    SvmMetaPres (walkAccountsLoop cur rem body acc fuel) := by
  induction fuel generalizing cur rem acc with
  | zero => exact SvmMetaPres.pure acc
  | succ k ih =>
    unfold walkAccountsLoop
    refine SvmMetaPres.ite (rem == 0) (SvmMetaPres.pure acc) ?_
    exact SvmMetaPres.bind (hb cur acc) fun acc' =>
      SvmMetaPres.bind (SvmMetaPres.of_pureM (PureM.nextCursor cur)) fun nxt => ih nxt (rem - 1) acc'

theorem findAccountInTrail_cpiPres {pred : AccountView → SolanaM Bool}
    (hp : ∀ c, SvmCpiPres (pred c)) (cur : AccountView) (rem : UInt64) (fuel : Nat) :
    SvmCpiPres (findAccountInTrail cur rem pred fuel) := by
  induction fuel generalizing cur rem with
  | zero => exact SvmCpiPres.pure none
  | succ k ih =>
    unfold findAccountInTrail
    refine SvmCpiPres.ite (rem == 0) (SvmCpiPres.pure none) ?_
    refine SvmCpiPres.bind (hp cur) fun hit => ?_
    by_cases h : hit = true <;> simp [h, SvmCpiPres.pure]
    exact SvmCpiPres.bind (SvmCpiPres.of_pureM (PureM.nextCursor cur)) fun nxt => ih nxt (rem - 1)

theorem findAccountInTrail_metaPres {pred : AccountView → SolanaM Bool}
    (hp : ∀ c, SvmMetaPres (pred c)) (cur : AccountView) (rem : UInt64) (fuel : Nat) :
    SvmMetaPres (findAccountInTrail cur rem pred fuel) := by
  induction fuel generalizing cur rem with
  | zero => exact SvmMetaPres.pure none
  | succ k ih =>
    unfold findAccountInTrail
    refine SvmMetaPres.ite (rem == 0) (SvmMetaPres.pure none) ?_
    refine SvmMetaPres.bind (hp cur) fun hit => ?_
    by_cases h : hit = true <;> simp [h, SvmMetaPres.pure]
    exact SvmMetaPres.bind (SvmMetaPres.of_pureM (PureM.nextCursor cur)) fun nxt => ih nxt (rem - 1)

private theorem rem_sub_one_toNat {rem : UInt64} {k : Nat} (h : rem.toNat = k + 1) :
    (rem == 0) = false ∧ (rem - 1).toNat = k := by
  have hne : rem ≠ 0 := fun h0 => by subst h0; simp at h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  refine ⟨beq_false_of_ne hne, ?_⟩
  rw [u64_sub_toNat_noWrap (by omega), h1]; omega

/-- Full `ValidSerializedInput` cursor-chain specification for `walkAccountsLoop`:
    every visited cursor at `step < rem.toNat` is `nthCursorAt input specs (startIdx + step)` with
    preserved slot header (`isNonDupAcc`, `readPubkey`, `dataPtr`, `dataLen`) and `MemStackOr s0 s' W`. -/
theorem walkAccountsLoop_spec {α : Type}
    {s0 s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 input specs ixLen)
    {startIdx : Nat} {rem : UInt64} (hBound : startIdx + rem.toNat ≤ specs.length)
    {body : AccountView → α → SolanaM α} {init res : α}
    (Inv : Nat → α → SvmState → Prop) (W : Ptr → Prop)
    (hHdrDisj : ∀ (j : Nat) (hj : j < specs.length), startIdx ≤ j → j < startIdx + rem.toNat →
      ∀ x, inSpan (nthCursorAt input specs j) (accHeaderSize (specs[j]'hj)) x → ¬ W x)
    (hInit : Inv 0 init s0)
    (hStep : ∀ (step : Nat) (hi : startIdx + step < specs.length) (a : α) (st : SvmState)
        (a' : α) (st' : SvmState),
      step < rem.toNat →
      Inv step a st →
      MemStackOr s0 st W →
      let cur := nthCursorAt input specs (startIdx + step)
      let spec := specs[startIdx + step]'hi
      (isNonDupAcc cur st = .ok (!spec.isDup) st ∧
       (st.mem cur = ABI.nonDupMarker ↔ spec.isDup = false) ∧
       (spec.isDup = false →
         readPubkey st (AccountView.keyPtr cur) = spec.key ∧
         readPubkey st (AccountView.ownerPtr cur) = spec.owner ∧
         AccountView.dataLen cur st = .ok spec.dataLen st ∧
         SpanValid (AccountView.dataPtr cur) spec.dataLen)) →
      body cur a st = .ok a' st' →
      Inv (step + 1) a' st' ∧ MemStackOr st st' W)
    (hok : walkAccountsLoop (nthCursorAt input specs startIdx) rem body init rem.toNat s0 = .ok res s') :
    Inv rem.toNat res s' ∧ MemStackOr s0 s' W := by
  suffices ∀ (fuel step : Nat) (r : UInt64) (a : α) (st : SvmState),
      r.toNat = fuel →
      step + fuel = rem.toNat →
      Inv step a st →
      MemStackOr s0 st W →
      walkAccountsLoop (nthCursorAt input specs (startIdx + step)) r body a fuel st = .ok res s' →
      Inv rem.toNat res s' ∧ MemStackOr s0 s' W by
    exact this rem.toNat 0 rem init s0 rfl (by omega) hInit (MemStackOr.refl s0 W) hok
  intro fuel
  induction fuel with
  | zero =>
    intro step r a st hr hSum hI hM hrun
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold walkAccountsLoop at hrun
    rw [pure_ok_iff] at hrun; rcases hrun with ⟨rfl, rfl⟩
    have hEq : step = rem.toNat := by omega
    subst hEq; exact ⟨hI, hM⟩
  | succ k ih =>
    intro step r a st hr hSum hI hM hrun
    have ⟨hNe, hSub⟩ := rem_sub_one_toNat hr
    unfold walkAccountsLoop at hrun
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hrun
    rcases (bind_ok_iff ..).mp hrun with ⟨a1, s1, hB, hTail⟩
    have hi : startIdx + step < specs.length := by omega
    have hRB0 := hM.validInput_cursor_readback hv hi (hHdrDisj (startIdx + step) hi (by omega) (by omega))
    have ⟨hI1, hM1⟩ := hStep step hi a st a1 s1 (by omega) hI hM
      ⟨hRB0.2.2.1, hRB0.2.2.2.1, fun hnd =>
        let hf := hRB0.2.2.2.2 hnd
        ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2⟩⟩ hB
    have hMs1 : MemStackOr s0 s1 W := hM.trans_same hM1
    have hRB1 := hMs1.validInput_cursor_readback hv hi (hHdrDisj (startIdx + step) hi (by omega) (by omega))
    rcases (bind_ok_iff ..).mp hTail with ⟨nxt, s2, hNC, hRec⟩
    rw [hRB1.1] at hNC
    injection hNC with hNxt hS2
    rw [← hNxt, ← hS2] at hRec
    have hRec' : walkAccountsLoop (nthCursorAt input specs (startIdx + (step + 1))) (r - 1) body a1 k s1 = .ok res s' := by
      simpa [Nat.add_assoc] using hRec
    exact ih (step + 1) (r - 1) a1 s1 hSub (by omega) hI1 hMs1 hRec'

/-- Read-only specialization of `walkAccountsLoop_spec` (`s' = s0`, zero header-disjointness premise). -/
theorem walkAccountsLoop_pure_spec {α : Type}
    {s0 s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 input specs ixLen)
    {startIdx : Nat} {rem : UInt64} (hBound : startIdx + rem.toNat ≤ specs.length)
    {body : AccountView → α → SolanaM α} {init res : α}
    (Inv : Nat → α → Prop)
    (hInit : Inv 0 init)
    (hStep : ∀ (step : Nat) (hi : startIdx + step < specs.length) (a : α) (a' : α) (st' : SvmState),
      step < rem.toNat → Inv step a →
      let cur := nthCursorAt input specs (startIdx + step)
      let spec := specs[startIdx + step]'hi
      (isNonDupAcc cur s0 = .ok (!spec.isDup) s0 ∧
       (s0.mem cur = ABI.nonDupMarker ↔ spec.isDup = false) ∧
       (spec.isDup = false →
         readPubkey s0 (AccountView.keyPtr cur) = spec.key ∧
         readPubkey s0 (AccountView.ownerPtr cur) = spec.owner ∧
         AccountView.dataLen cur s0 = .ok spec.dataLen s0 ∧
         SpanValid (AccountView.dataPtr cur) spec.dataLen)) →
      body cur a s0 = .ok a' st' →
      st' = s0 ∧ Inv (step + 1) a')
    (hok : walkAccountsLoop (nthCursorAt input specs startIdx) rem body init rem.toNat s0 = .ok res s') :
    s' = s0 ∧ Inv rem.toNat res := by
  have hW := walkAccountsLoop_spec hv hBound (body := body) (init := init) (res := res)
    (fun step a st => st = s0 ∧ Inv step a) (fun _ => False)
    (fun _ _ _ _ _ _ => id) ⟨rfl, hInit⟩
    (fun step hi a st a' st' hlt ⟨hSt, hI⟩ _ hRB hB => by
      subst hSt
      rcases hStep step hi a a' st' hlt hI hRB hB with ⟨hEq, hI'⟩
      rw [hEq]
      exact ⟨⟨rfl, hI'⟩, MemStackOr.refl _ _⟩)
    hok
  exact ⟨hW.1.1, hW.1.2⟩

/-- Stateful `MemStackOr` early-exit specification for `findAccountInTrail` over `ValidSerializedInput`. -/
theorem findAccountInTrail_memStackOr_spec
    {s0 s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 input specs ixLen)
    {startIdx : Nat} {rem : UInt64} (hBound : startIdx + rem.toNat ≤ specs.length)
    {pred : AccountView → SolanaM Bool} {res : Option AccountView}
    (P : Nat → AccountView → SvmState → Prop) (W : Ptr → Prop)
    (hHdrDisj : ∀ (j : Nat) (hj : j < specs.length), startIdx ≤ j → j < startIdx + rem.toNat →
      ∀ x, inSpan (nthCursorAt input specs j) (accHeaderSize (specs[j]'hj)) x → ¬ W x)
    (hp : ∀ (step : Nat) (hi : startIdx + step < specs.length) (st : SvmState) (b : Bool) (st' : SvmState),
      step < rem.toNat → MemStackOr s0 st W →
      let cur := nthCursorAt input specs (startIdx + step)
      let spec := specs[startIdx + step]'hi
      (isNonDupAcc cur st = .ok (!spec.isDup) st ∧
       (st.mem cur = ABI.nonDupMarker ↔ spec.isDup = false) ∧
       (spec.isDup = false →
         readPubkey st (AccountView.keyPtr cur) = spec.key ∧
         readPubkey st (AccountView.ownerPtr cur) = spec.owner ∧
         AccountView.dataLen cur st = .ok spec.dataLen st ∧
         SpanValid (AccountView.dataPtr cur) spec.dataLen)) →
      pred cur st = .ok b st' →
      MemStackOr st st' W ∧ (b = true ↔ P (startIdx + step) cur s0))
    (hok : findAccountInTrail (nthCursorAt input specs startIdx) rem pred rem.toNat s0 = .ok res s') :
    MemStackOr s0 s' W ∧
    (∀ found, res = some found →
      ∃ step : Nat, step < rem.toNat ∧
        found = nthCursorAt input specs (startIdx + step) ∧
        P (startIdx + step) found s0 ∧
        ∀ j : Nat, j < step → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) ∧
    (res = none →
      ∀ j : Nat, j < rem.toNat → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) := by
  suffices ∀ (fuel step : Nat) (r : UInt64) (st : SvmState),
      r.toNat = fuel →
      step + fuel = rem.toNat →
      MemStackOr s0 st W →
      (∀ j : Nat, j < step → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) →
      findAccountInTrail (nthCursorAt input specs (startIdx + step)) r pred fuel st = .ok res s' →
      MemStackOr s0 s' W ∧
      (∀ found, res = some found →
        ∃ k : Nat, k < rem.toNat ∧
          found = nthCursorAt input specs (startIdx + k) ∧
          P (startIdx + k) found s0 ∧
          ∀ j : Nat, j < k → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) ∧
      (res = none →
        ∀ j : Nat, j < rem.toNat → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) by
    exact this rem.toNat 0 rem s0 rfl (by omega) (MemStackOr.refl s0 W) (fun _ hj => by omega) hok
  intro fuel
  induction fuel with
  | zero =>
    intro step r st hr hSum hM hPrev hrun
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr; subst hr0
    unfold findAccountInTrail at hrun
    rw [pure_ok_iff] at hrun; rcases hrun with ⟨rfl, rfl⟩
    exact ⟨hM, fun _ h => by simp at h, fun _ j hj => hPrev j (by omega)⟩
  | succ k ih =>
    intro step r st hr hSum hM hPrev hrun
    have ⟨hNe, hSub⟩ := rem_sub_one_toNat hr
    unfold findAccountInTrail at hrun
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hrun
    rcases (bind_ok_iff ..).mp hrun with ⟨hit, s1, hPred, hTail⟩
    have hi : startIdx + step < specs.length := by omega
    have hRB0 := hM.validInput_cursor_readback hv hi (hHdrDisj (startIdx + step) hi (by omega) (by omega))
    have ⟨hM1, hIff⟩ := hp step hi st hit s1 (by omega) hM
      ⟨hRB0.2.2.1, hRB0.2.2.2.1, fun hnd =>
        let hf := hRB0.2.2.2.2 hnd
        ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2⟩⟩ hPred
    have hMs1 : MemStackOr s0 s1 W := hM.trans_same hM1
    by_cases hHit : hit = true
    · simp only [hHit, ↓reduceIte, pure_ok_iff] at hTail
      rcases hTail with ⟨rfl, rfl⟩
      refine ⟨hMs1, fun found hEq => ?_, fun hEq => by simp at hEq⟩
      cases hEq
      exact ⟨step, by omega, rfl, hIff.mp hHit, hPrev⟩
    · have hHitF : hit = false := Bool.eq_false_iff.mpr hHit
      simp only [hHitF, Bool.false_eq_true, ↓reduceIte] at hTail
      have hRB1 := hMs1.validInput_cursor_readback hv hi (hHdrDisj (startIdx + step) hi (by omega) (by omega))
      rcases (bind_ok_iff ..).mp hTail with ⟨nxt, s2, hNC, hRec⟩
      rw [hRB1.1] at hNC
      injection hNC with hNxt hS2
      rw [← hNxt, ← hS2] at hRec
      have hRec' : findAccountInTrail (nthCursorAt input specs (startIdx + (step + 1))) (r - 1) pred k s1 = .ok res s' := by
        simpa [Nat.add_assoc] using hRec
      refine ih (step + 1) (r - 1) s1 hSub (by omega) hMs1 (fun j hj => ?_) hRec'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt | rfl
      · exact hPrev j hLt
      · intro hP; exact hHit (hIff.mpr hP)

/-- Read-only early-exit specification for `findAccountInTrail` over `ValidSerializedInput`
    (`s' = s0`, exact `nthCursorAt specs (startIdx + step)` match & minimality). -/
theorem findAccountInTrail_spec
    {s0 s' : SvmState} {input : Ptr} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 input specs ixLen)
    {startIdx : Nat} {rem : UInt64} (hBound : startIdx + rem.toNat ≤ specs.length)
    {pred : AccountView → SolanaM Bool} {res : Option AccountView}
    (P : Nat → AccountView → SvmState → Prop)
    (hp : ∀ (step : Nat) (hi : startIdx + step < specs.length) (b : Bool) (st' : SvmState),
      step < rem.toNat →
      let cur := nthCursorAt input specs (startIdx + step)
      let spec := specs[startIdx + step]'hi
      (isNonDupAcc cur s0 = .ok (!spec.isDup) s0 ∧
       (s0.mem cur = ABI.nonDupMarker ↔ spec.isDup = false) ∧
       (spec.isDup = false →
         readPubkey s0 (AccountView.keyPtr cur) = spec.key ∧
         readPubkey s0 (AccountView.ownerPtr cur) = spec.owner ∧
         AccountView.dataLen cur s0 = .ok spec.dataLen s0 ∧
         SpanValid (AccountView.dataPtr cur) spec.dataLen)) →
      pred cur s0 = .ok b st' →
      st' = s0 ∧ (b = true ↔ P (startIdx + step) cur s0))
    (hok : findAccountInTrail (nthCursorAt input specs startIdx) rem pred rem.toNat s0 = .ok res s') :
    s' = s0 ∧
    (∀ found, res = some found →
      ∃ step : Nat, step < rem.toNat ∧
        found = nthCursorAt input specs (startIdx + step) ∧
        P (startIdx + step) found s0 ∧
        ∀ j : Nat, j < step → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) ∧
    (res = none →
      ∀ j : Nat, j < rem.toNat → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) := by
  suffices ∀ (fuel step : Nat) (r : UInt64) (st : SvmState),
      r.toNat = fuel →
      step + fuel = rem.toNat →
      st = s0 →
      (∀ j : Nat, j < step → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) →
      findAccountInTrail (nthCursorAt input specs (startIdx + step)) r pred fuel st = .ok res s' →
      s' = s0 ∧
      (∀ found, res = some found →
        ∃ k : Nat, k < rem.toNat ∧
          found = nthCursorAt input specs (startIdx + k) ∧
          P (startIdx + k) found s0 ∧
          ∀ j : Nat, j < k → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) ∧
      (res = none →
        ∀ j : Nat, j < rem.toNat → ¬ P (startIdx + j) (nthCursorAt input specs (startIdx + j)) s0) by
    exact this rem.toNat 0 rem s0 rfl (by omega) rfl (fun _ hj => by omega) hok
  intro fuel
  induction fuel with
  | zero =>
    intro step r st hr hSum hSt hPrev hrun
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr; subst hr0; subst hSt
    unfold findAccountInTrail at hrun
    rw [pure_ok_iff] at hrun; rcases hrun with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ h => by simp at h, fun _ j hj => hPrev j (by omega)⟩
  | succ k ih =>
    intro step r st hr hSum hSt hPrev hrun
    subst st
    have ⟨hNe, hSub⟩ := rem_sub_one_toNat hr
    unfold findAccountInTrail at hrun
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hrun
    rcases (bind_ok_iff ..).mp hrun with ⟨hit, s1, hPred, hTail⟩
    have hi : startIdx + step < specs.length := by omega
    have hRB0 := (MemStackOr.refl s0 (fun _ => False)).validInput_cursor_readback hv hi (fun _ _ hF => hF)
    have ⟨hs1, hIff⟩ := hp step hi hit s1 (by omega)
      ⟨hRB0.2.2.1, hRB0.2.2.2.1, fun hnd =>
        let hf := hRB0.2.2.2.2 hnd
        ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2⟩⟩ hPred
    rw [hs1] at hTail
    by_cases hHit : hit = true
    · simp only [hHit, ↓reduceIte, pure_ok_iff] at hTail
      rcases hTail with ⟨rfl, rfl⟩
      refine ⟨rfl, fun found hEq => ?_, fun hEq => by simp at hEq⟩
      cases hEq
      exact ⟨step, by omega, rfl, hIff.mp hHit, hPrev⟩
    · have hHitF : hit = false := Bool.eq_false_iff.mpr hHit
      simp only [hHitF, Bool.false_eq_true, ↓reduceIte] at hTail
      rcases (bind_ok_iff ..).mp hTail with ⟨nxt, s2, hNC, hRec⟩
      rw [hRB0.1] at hNC
      injection hNC with hNxt hS2
      rw [← hNxt, ← hS2] at hRec
      have hRec' : findAccountInTrail (nthCursorAt input specs (startIdx + (step + 1))) (r - 1) pred k s0 = .ok res s' := by
        simpa [Nat.add_assoc] using hRec
      refine ih (step + 1) (r - 1) s0 hSub (by omega) rfl (fun j hj => ?_) hRec'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hLt | rfl
      · exact hPrev j hLt
      · intro hP; exact hHit (hIff.mpr hP)

/-! ### 4. Smoke Test: `parseStrict2Trail` + `findAccountInTrail` + `walkAccountsLoop` -/

private def matchNonDupKey (targetKeyPtr : Ptr) (cur : AccountView) : SolanaM Bool := do
  let nd ← isNonDupAcc cur
  if nd then pubkeyEq (AccountView.keyPtr cur) targetKeyPtr
  else return false

private def sumTrailLamports (cur : AccountView) (acc : UInt64) : SolanaM UInt64 := do
  let nd ← isNonDupAcc cur
  if nd then
    let lam ← AccountView.lamports cur
    checkedAdd64 acc lam
  else
    return acc

theorem smoke_typedTrail_parse_find_walk
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix)
    {a0 a1 trailStart trailCnt : UInt64} {ixS : IxData} {pid : Ptr}
    {found : Option AccountView} {totalLam : UInt64}
    {s1 s2 s3 : SvmState}
    (hParse : parseStrict2Trail ACC_MEM_LO Err.invalidAccountData
        (serializeTx c metas signers ix progId) = .ok (a0, a1, trailStart, trailCnt, ixS, pid) s1)
    (hFind : findAccountInTrail trailStart trailCnt
        (matchNonDupKey (AccountView.keyPtr a0)) trailCnt.toNat s1 = .ok found s2)
    (hWalk : walkAccountsLoop trailStart trailCnt sumTrailLamports 0 trailCnt.toNat s2 =
        .ok totalLam s3) :
    s1 = serializeTx c metas signers ix progId ∧
    s2 = s1 ∧ s3 = s2 ∧
    (∃ b : TxSlotBundle c metas signers ix progId 2,
      (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧
      trailStart = nthCursorAt ACC_MEM_LO b.specs 2 ∧
      trailCnt.toNat = b.specs.length - 2) ∧
    (∀ acc, found = some acc →
      ∃ step : Nat, step < trailCnt.toNat ∧
        acc = nthCursorAt ACC_MEM_LO (txAccSpecs c metas signers) (2 + step) ∧
        ((txAccSpecs c metas signers)[2 + step]?.map SerializedAccSpec.isDup) = some false) := by
  have ⟨hS1, b, hNd, ha0, ha1, hTS, hTC, hTCNat, _, _⟩ :=
    parseStrict2Trail_bundle hB rfl hParse
  have hv := b.validInput
  have hBound : 2 + trailCnt.toNat ≤ b.specs.length := by
    have := b.hLen; unfold TxSlotBundle.specs at hTCNat ⊢; rw [txAccSpecs_length] at hTCNat ⊢; omega
  have hFindSpec := findAccountInTrail_spec hv hBound
    (pred := matchNonDupKey (AccountView.keyPtr a0))
    (P := fun idx _ st => ∃ hIdx : idx < b.specs.length,
      (b.specs[idx]'hIdx).isDup = false ∧
      (b.specs[idx]'hIdx).key = readPubkey st (AccountView.keyPtr a0))
    (fun step hi bt st' _ ⟨hND, _, hFields⟩ hP => by
      unfold matchNonDupKey at hP
      rcases (bind_ok_iff ..).mp hP with ⟨nd, sTmp, hNdOk, hTail⟩
      rw [hND] at hNdOk; cases hNdOk
      cases hD : (b.specs[2 + step]'hi).isDup
      · simp only [hD, Bool.not_false, ↓reduceIte] at hTail
        rw [pubkeyEq_ok_iff] at hTail
        rcases hTail with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        rw [(hFields hD).1]
        constructor
        · intro hEq; exact ⟨hi, hD, decide_eq_true_eq.mp hEq⟩
        · rintro ⟨_, _, hEq⟩; exact decide_eq_true_eq.mpr hEq
      · simp only [hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hTail
        rcases hTail with ⟨rfl, rfl⟩
        exact ⟨rfl, Iff.intro (fun h => by cases h) (fun ⟨_, hF, _⟩ => by rw [hD] at hF; cases hF)⟩)
    (by simpa [hTS, hS1, TxSlotBundle.sPre] using hFind)
  have hs2 : s2 = b.sPre := hFindSpec.1
  have hWalkSpec := walkAccountsLoop_pure_spec hv hBound
    (body := sumTrailLamports)
    (Inv := fun _ _ => True) trivial
    (fun step hi acc a' st' _ _ hRB hB => by
      unfold sumTrailLamports at hB
      rcases (bind_ok_iff ..).mp hB with ⟨nd, sTmp, hNdOk, hTail⟩
      rw [hRB.1] at hNdOk; cases hNdOk
      cases hD : (b.specs[2 + step]'hi).isDup
      · simp only [hD, Bool.not_false, ↓reduceIte] at hTail
        rcases (bind_ok_iff ..).mp hTail with ⟨lam, sTmp2, hLam, hAdd⟩
        unfold AccountView.lamports at hLam
        rw [rawLoadU64_ok_iff] at hLam; rcases hLam with ⟨_, rfl⟩
        rw [checkedAdd64_ok_iff] at hAdd; rcases hAdd with ⟨_, _, _, rfl⟩
        exact ⟨rfl, trivial⟩
      · simp only [hD, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_ok_iff] at hTail
        rcases hTail with ⟨_, rfl⟩
        exact ⟨rfl, trivial⟩)
    (by simpa [hTS, hs2] using hWalk)
  refine ⟨hS1, hs2.trans hS1.symm, hWalkSpec.1.trans hs2.symm,
    ⟨b, hNd, ha0, ha1, hTS, hTCNat⟩, fun acc hSome => ?_⟩
  obtain ⟨step, hStep, hAcc, hP, _⟩ := hFindSpec.2.1 acc hSome
  refine ⟨step, hStep, hAcc, ?_⟩
  rcases hP with ⟨hIdx, hNdStep, _⟩
  simp [TxSlotBundle.specs] at hIdx hNdStep
  simp [hIdx, hNdStep]

end LeanSVM.Verify



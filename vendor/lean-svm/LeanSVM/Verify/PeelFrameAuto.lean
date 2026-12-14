/-
  LeanSVM.Verify.PeelFrameAuto
  Multi-Struct Context Framing (`StructFrame2..4`, `FrameCtx2..4`),
  Composable `StackStep` / `StackRoom` Threading, Outside-Write Framing
  (`pubkeyCopy`, `CPI.zeroWords`), and Extended `SvmPeel.PureOp` Engine.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only):
  0 `sorry`, 0 warnings, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat overrides.
-/
import LeanSVM.Verify.FrameAuto
import LeanSVM.Verify.SvmPeel
import LeanSVM.Verify.Hygiene

namespace LeanSVM.Verify.PeelFrameAuto

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SvmPeel

/-! ### 1. `pubkeyIsZero`, Extended `PureM` Lemmas, & `SvmPeel.PureOp` Instances -/

/-- Return `true` iff all 32 bytes at `p` are zero (`Pubkey.zero`). -/
@[inline] def pubkeyIsZero (p : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 p 0
  let w1 ← loadU64 p 8
  let w2 ← loadU64 p 16
  let w3 ← loadU64 p 24
  return (w0 ||| w1 ||| w2 ||| w3) == 0

private theorem or4_eq_zero_iff (a b c d : UInt64) :
    (a ||| b ||| c ||| d) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hor0 : ∀ x y : UInt64, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
    constructor
    · intro h
      constructor
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
          BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.1
      · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i _
        have := congrArg (fun z : UInt64 => z.toBitVec.getLsbD i) h
        simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_zero,
          BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
        simpa [UInt64.toBitVec_zero, BitVec.getLsbD_zero] using this.2
    · rintro ⟨rfl, rfl⟩; decide
  rw [hor0, hor0, hor0, and_assoc, and_assoc]

theorem pubkeyIsZero_ok_iff (p : Ptr) (b : Bool) (s s' : SvmState) :
    pubkeyIsZero p s = .ok b s' ↔ b = decide (readPubkey s p = Pubkey.zero) ∧ s' = s := by
  unfold pubkeyIsZero readPubkey Pubkey.zero
  simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff, u64_add_0]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩
    refine ⟨Bool.eq_iff_iff.mpr ?_, rfl⟩
    simp only [decide_eq_true_eq, beq_iff_eq, or4_eq_zero_iff, Pubkey.mk.injEq]
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, _, s', ⟨rfl, rfl⟩, ?_, rfl⟩
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq, or4_eq_zero_iff, Pubkey.mk.injEq])

theorem pureM_pubkeyIsZero (p : Ptr) : PureM (pubkeyIsZero p) :=
  fun s b s' h => ((pubkeyIsZero_ok_iff p b s s').mp h).2

theorem pureM_parse9 (input : Ptr) : PureM (Input.parse9 input) := by
  unfold Input.parse9
  exact PureM.bind (PureM.numAccounts input) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.nextCursor _) fun _ =>
    PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.nextCursor _) fun _ =>
    PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.nextCursor _) fun _ =>
    PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.nextCursor _) fun _ =>
    PureM.bind (PureM.nextCursor _) fun _ => PureM.bind (PureM.skipAccounts _ _) fun _ =>
    PureM.bind (PureM.rawLoadU64 _) fun _ => PureM.pure _

theorem pureM_loadPubkeyAt (base off : UInt64) : PureM (loadPubkeyAt base off) :=
  fun s v s' h => ((loadPubkeyAt_ok_iff base off v s s').mp h).2

theorem pureM_checkSigner (acc : AccountView) (err : UInt64) :
    PureM (checkSigner acc err) :=
  PureM.requireSigner acc err

theorem pureM_checkWritable (acc : AccountView) (err : UInt64) :
    PureM (checkWritable acc err) :=
  PureM.requireWritable acc err

theorem pureM_checkExecutable (acc : AccountView) (err : UInt64) :
    PureM (checkExecutable acc err) :=
  PureM.bind (PureM.isExecutable acc) fun _ => PureM.require _ err

theorem pureM_checkOwned (acc : AccountView) (progId : Ptr) (exactLen : UInt64) :
    PureM (checkOwned acc progId exactLen) :=
  PureM.bind (PureM.requireKeyEq _ _ _) fun _ =>
    PureM.bind (PureM.dataLen acc) fun _ => PureM.require _ _

theorem pureM_checkMagic (acc : AccountView) (magic : UInt32) (err : UInt64) :
    PureM (checkMagic acc magic err) :=
  PureM.bind (PureM.readDataU32 acc 0) fun _ => PureM.require _ err

theorem pureM_checkOwnedMagic (acc : AccountView) (progId : Ptr) (exactLen : UInt64)
    (magic : UInt32) (err : UInt64) :
    PureM (checkOwnedMagic acc progId exactLen magic err) :=
  PureM.bind (pureM_checkOwned acc progId exactLen) fun _ => pureM_checkMagic acc magic err

theorem pureM_checkUninit (acc : AccountView) : PureM (checkUninit acc) :=
  pureM_checkMagic acc 0 Err.invalidAccountData

theorem pureM_checkUninitErr (acc : AccountView) (err : UInt64) :
    PureM (checkUninitErr acc err) :=
  pureM_checkMagic acc 0 err

theorem pureM_readIxTag (ix : ByteSlice) (err : UInt64) : PureM (readIxTag ix err) :=
  PureM.bind (PureM.require _ _) fun _ => PureM.loadU8 _ _

theorem pureM_readIxU8 (ix : ByteSlice) (off err : UInt64) : PureM (readIxU8 ix off err) :=
  PureM.bind (PureM.require _ _) fun _ => PureM.loadU8 _ _

theorem pureM_readIxU64 (ix : ByteSlice) (off err : UInt64) : PureM (readIxU64 ix off err) :=
  PureM.bind (PureM.require _ _) fun _ => PureM.loadU64 _ _

section PureOpInstances

instance instSysLogComputeUnits : PureOp LeanSVM.sysLogComputeUnits :=
  ⟨PureM.sysLogComputeUnits⟩

instance instReadDataU8 (acc : AccountView) (off : UInt64) :
    PureOp (AccountView.readDataU8 acc off) :=
  ⟨PureM.readDataU8 acc off⟩

instance instReadDataU32 (acc : AccountView) (off : UInt64) :
    PureOp (AccountView.readDataU32 acc off) :=
  ⟨PureM.readDataU32 acc off⟩

instance instReadDataU64 (acc : AccountView) (off : UInt64) :
    PureOp (AccountView.readDataU64 acc off) :=
  ⟨PureM.readDataU64 acc off⟩

instance instAccRequireSigner (acc : AccountView) (err : UInt64) :
    PureOp (AccountView.requireSigner acc err) :=
  ⟨PureM.requireSigner acc err⟩

instance instAccRequireWritable (acc : AccountView) (err : UInt64) :
    PureOp (AccountView.requireWritable acc err) :=
  ⟨PureM.requireWritable acc err⟩

instance instAccRequireNonDup (acc : AccountView) (err : UInt64) :
    PureOp (AccountView.requireNonDup acc err) :=
  ⟨PureM.requireNonDup acc err⟩

instance instResolveDup (acc : AccountView) (prevIdx : UInt8) (prevAcc : AccountView)
    (err : UInt64) : PureOp (AccountView.resolveDup acc prevIdx prevAcc err) :=
  ⟨PureM.resolveDup acc prevIdx prevAcc err⟩

instance instRequireKeyEq (p1 p2 : Ptr) (err : UInt64) :
    PureOp (LeanSVM.requireKeyEq p1 p2 err) :=
  ⟨PureM.requireKeyEq p1 p2 err⟩

instance instRequireKeyNe (p1 p2 : Ptr) (err : UInt64) :
    PureOp (LeanSVM.requireKeyNe p1 p2 err) :=
  ⟨PureM.requireKeyNe p1 p2 err⟩

instance instPubkeyIsZero (p : Ptr) : PureOp (pubkeyIsZero p) :=
  ⟨pureM_pubkeyIsZero p⟩

instance instLoadPubkeyAt (base off : UInt64) : PureOp (loadPubkeyAt base off) :=
  ⟨pureM_loadPubkeyAt base off⟩

instance instNumAccounts (input : Ptr) : PureOp (Input.numAccounts input) :=
  ⟨PureM.numAccounts input⟩

instance instSkipAccounts (cursor : Ptr) (rem : UInt64) :
    PureOp (Input.skipAccounts cursor rem) :=
  ⟨PureM.skipAccounts cursor rem⟩

instance instInstructionDataAt (after : Ptr) : PureOp (Input.instructionDataAt after) :=
  ⟨PureM.instructionDataAt after⟩

instance instProgramIdAt (after : Ptr) : PureOp (Input.programIdAt after) :=
  ⟨PureM.programIdAt after⟩

instance instParse0 (input : Ptr) : PureOp (Input.parse0 input) := ⟨PureM.parse0 input⟩
instance instParse1 (input : Ptr) : PureOp (Input.parse1 input) := ⟨PureM.parse1 input⟩
instance instParse2 (input : Ptr) : PureOp (Input.parse2 input) := ⟨PureM.parse2 input⟩
instance instParse3 (input : Ptr) : PureOp (Input.parse3 input) := ⟨PureM.parse3 input⟩
instance instParse4 (input : Ptr) : PureOp (Input.parse4 input) := ⟨PureM.parse4 input⟩
instance instParse5 (input : Ptr) : PureOp (Input.parse5 input) := ⟨PureM.parse5 input⟩
instance instParse6 (input : Ptr) : PureOp (Input.parse6 input) := ⟨PureM.parse6 input⟩
instance instParse7 (input : Ptr) : PureOp (Input.parse7 input) := ⟨PureM.parse7 input⟩
instance instParse8 (input : Ptr) : PureOp (Input.parse8 input) := ⟨PureM.parse8 input⟩
instance instParse9 (input : Ptr) : PureOp (Input.parse9 input) := ⟨pureM_parse9 input⟩
instance instParseIxOnly (input : Ptr) : PureOp (Input.parseIxOnly input) :=
  ⟨PureM.parseIxOnly input⟩

instance instParseStrict1 (input : Ptr) (err : UInt64) : PureOp (Input.parseStrict1 input err) :=
  ⟨PureM.parseStrict1 input err⟩
instance instParseStrict2 (input : Ptr) (err : UInt64) : PureOp (Input.parseStrict2 input err) :=
  ⟨PureM.parseStrict2 input err⟩
instance instParseStrict3 (input : Ptr) (err : UInt64) : PureOp (Input.parseStrict3 input err) :=
  ⟨PureM.parseStrict3 input err⟩
instance instParseStrict4 (input : Ptr) (err : UInt64) : PureOp (Input.parseStrict4 input err) :=
  ⟨PureM.parseStrict4 input err⟩
instance instParseStrict5 (input : Ptr) (err : UInt64) : PureOp (Input.parseStrict5 input err) :=
  ⟨PureM.parseStrict5 input err⟩
instance instParseStrict6 (input : Ptr) (err : UInt64) : PureOp (Input.parseStrict6 input err) :=
  ⟨PureM.parseStrict6 input err⟩
instance instParseStrict7 (input : Ptr) (err : UInt64) : PureOp (Input.parseStrict7 input err) :=
  ⟨PureM.parseStrict7 input err⟩
instance instParseStrict8 (input : Ptr) (err : UInt64) : PureOp (Input.parseStrict8 input err) :=
  ⟨PureM.parseStrict8 input err⟩

instance instCheckSystemProg (acc : AccountView) : PureOp (CPI.checkSystemProg acc) :=
  ⟨PureM.checkSystemProg acc⟩
instance instCheckTokenProg (acc : AccountView) : PureOp (CPI.checkTokenProg acc) :=
  ⟨PureM.checkTokenProg acc⟩
instance instCheckTokenOr2022Prog (acc : AccountView) :
    PureOp (CPI.checkTokenOr2022Prog acc) :=
  ⟨PureM.checkTokenOr2022Prog acc⟩

instance instCheckSigner (acc : AccountView) (err : UInt64) : PureOp (checkSigner acc err) :=
  ⟨pureM_checkSigner acc err⟩
instance instCheckWritable (acc : AccountView) (err : UInt64) : PureOp (checkWritable acc err) :=
  ⟨pureM_checkWritable acc err⟩
instance instCheckExecutable (acc : AccountView) (err : UInt64) :
    PureOp (checkExecutable acc err) :=
  ⟨pureM_checkExecutable acc err⟩
instance instCheckOwned (acc : AccountView) (progId : Ptr) (exactLen : UInt64) :
    PureOp (checkOwned acc progId exactLen) :=
  ⟨pureM_checkOwned acc progId exactLen⟩
instance instCheckMagic (acc : AccountView) (magic : UInt32) (err : UInt64) :
    PureOp (checkMagic acc magic err) :=
  ⟨pureM_checkMagic acc magic err⟩
instance instCheckOwnedMagic (acc : AccountView) (progId : Ptr) (exactLen : UInt64)
    (magic : UInt32) (err : UInt64) : PureOp (checkOwnedMagic acc progId exactLen magic err) :=
  ⟨pureM_checkOwnedMagic acc progId exactLen magic err⟩
instance instCheckUninit (acc : AccountView) : PureOp (checkUninit acc) :=
  ⟨pureM_checkUninit acc⟩
instance instCheckUninitErr (acc : AccountView) (err : UInt64) :
    PureOp (checkUninitErr acc err) :=
  ⟨pureM_checkUninitErr acc err⟩

instance instUnpack1 (input : Ptr) (err : UInt64) : PureOp (unpack1 input err) :=
  ⟨PureM.parseStrict1 input err⟩
instance instUnpack2 (input : Ptr) (err : UInt64) : PureOp (unpack2 input err) :=
  ⟨PureM.parseStrict2 input err⟩
instance instUnpack3 (input : Ptr) (err : UInt64) : PureOp (unpack3 input err) :=
  ⟨PureM.parseStrict3 input err⟩
instance instUnpack4 (input : Ptr) (err : UInt64) : PureOp (unpack4 input err) :=
  ⟨PureM.parseStrict4 input err⟩
instance instUnpack5 (input : Ptr) (err : UInt64) : PureOp (unpack5 input err) :=
  ⟨PureM.parseStrict5 input err⟩
instance instUnpack6 (input : Ptr) (err : UInt64) : PureOp (unpack6 input err) :=
  ⟨PureM.parseStrict6 input err⟩
instance instUnpack7 (input : Ptr) (err : UInt64) : PureOp (unpack7 input err) :=
  ⟨PureM.parseStrict7 input err⟩
instance instUnpack8 (input : Ptr) (err : UInt64) : PureOp (unpack8 input err) :=
  ⟨PureM.parseStrict8 input err⟩

instance instReadIxTag (ix : ByteSlice) (err : UInt64) : PureOp (readIxTag ix err) :=
  ⟨pureM_readIxTag ix err⟩
instance instReadIxU8 (ix : ByteSlice) (off err : UInt64) : PureOp (readIxU8 ix off err) :=
  ⟨pureM_readIxU8 ix off err⟩
instance instReadIxU64 (ix : ByteSlice) (off err : UInt64) : PureOp (readIxU64 ix off err) :=
  ⟨pureM_readIxU64 ix off err⟩

end PureOpInstances

/-! #### Extended One-Step Bind Peel Lemmas -/

theorem bind_pubkeyIsZero_ok {β : Type} {p : Ptr} {f : Bool → SolanaM β} {r : β}
    {s s' : SvmState} (h : (pubkeyIsZero p >>= f) s = .ok r s') :
    f (decide (readPubkey s p = Pubkey.zero)) s = .ok r s' := by
  obtain ⟨b, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  rw [((pubkeyIsZero_ok_iff p b s s).mp h1).1] at h2; exact h2

theorem bind_loadPubkeyAt_ok {β : Type} {base off : UInt64} {f : Pubkey → SolanaM β} {r : β}
    {s s' : SvmState} (h : (loadPubkeyAt base off >>= f) s = .ok r s') :
    f (readPubkey s (base + off)) s = .ok r s' := by
  obtain ⟨pk, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  rw [((loadPubkeyAt_ok_iff base off pk s s).mp h1).1] at h2; exact h2

theorem bind_requireKeyEq_ok {β : Type} {p1 p2 err : UInt64} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (LeanSVM.requireKeyEq p1 p2 err >>= f) s = .ok r s') :
    readPubkey s p1 = readPubkey s p2 ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u; exact ⟨((requireKeyEq_ok_iff p1 p2 err s s).mp h1).1, h2⟩

theorem bind_requireKeyNe_ok {β : Type} {p1 p2 err : UInt64} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (LeanSVM.requireKeyNe p1 p2 err >>= f) s = .ok r s') :
    readPubkey s p1 ≠ readPubkey s p2 ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u; exact ⟨((requireKeyNe_ok_iff p1 p2 err s s).mp h1).1, h2⟩

theorem bind_checkSigner_ok {β : Type} {acc : AccountView} {err : UInt64} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState} (h : (checkSigner acc err >>= f) s = .ok r s') :
    s.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u; exact ⟨((requireSigner_ok_iff acc err s s).mp h1).1, h2⟩

theorem bind_checkWritable_ok {β : Type} {acc : AccountView} {err : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkWritable acc err >>= f) s = .ok r s') :
    s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u; exact ⟨((requireWritable_ok_iff acc err s s).mp h1).1, h2⟩

theorem bind_checkOwned_ok {β : Type} {acc : AccountView} {progId exactLen : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkOwned acc progId exactLen >>= f) s = .ok r s') :
    (accOwner s acc = readPubkey s progId ∧ s.readU64 (acc + ABI.accDataLenOffset) = exactLen) ∧
      f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u
  unfold checkOwned at h1
  obtain ⟨hOwn, h1⟩ := bind_requireKeyEq_ok h1
  obtain ⟨hLen, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  rcases h1 with ⟨s1, hDlen, hReq⟩
  rw [(rawLoadU64_ok_iff _ hLen s s1).mp hDlen |>.2] at hReq
  obtain ⟨hEq, _⟩ := (require_ok_iff _ _ () s s).mp hReq
  rw [(rawLoadU64_ok_iff _ hLen s s1).mp hDlen |>.1, beq_iff_eq] at hEq
  exact ⟨⟨hOwn, hEq⟩, h2⟩

theorem bind_checkMagic_ok {β : Type} {acc : AccountView} {magic : UInt32} {err : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkMagic acc magic err >>= f) s = .ok r s') :
    s.readU32 (acc + ABI.accDataOffset) = magic ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u
  unfold checkMagic AccountView.readDataU32 at h1
  obtain ⟨m, s1, hm, hReq⟩ := (bind_ok_iff _ _ () s s).mp h1
  have ⟨hmEq, hs1⟩ := (rawLoadU32_ok_iff _ m s s1).mp hm
  rw [hs1, hmEq] at hReq
  obtain ⟨hEq, _⟩ := (require_ok_iff _ err () s s).mp hReq
  rw [u64_add_0] at hEq
  exact ⟨beq_iff_eq.mp hEq, h2⟩

theorem bind_checkOwnedMagic_ok {β : Type} {acc : AccountView}
    {progId exactLen : UInt64} {magic : UInt32} {err : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkOwnedMagic acc progId exactLen magic err >>= f) s = .ok r s') :
    (accOwner s acc = readPubkey s progId ∧ s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
      s.readU32 (acc + ABI.accDataOffset) = magic) ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u
  unfold checkOwnedMagic at h1
  obtain ⟨⟨hOwn, hLen⟩, hMag⟩ := bind_checkOwned_ok h1
  obtain ⟨hM, _⟩ := bind_checkMagic_ok (f := fun _ => pure ()) (r := ())
    ((bind_ok_iff _ _ () s s).mpr ⟨(), s, hMag, rfl⟩)
  exact ⟨⟨hOwn, hLen, hM⟩, h2⟩

theorem bind_checkUninit_ok {β : Type} {acc : AccountView} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState} (h : (checkUninit acc >>= f) s = .ok r s') :
    s.readU32 (acc + ABI.accDataOffset) = 0 ∧ f () s = .ok r s' :=
  bind_checkMagic_ok h

theorem bind_checkUninitErr_ok {β : Type} {acc : AccountView} {err : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkUninitErr acc err >>= f) s = .ok r s') :
    s.readU32 (acc + ABI.accDataOffset) = 0 ∧ f () s = .ok r s' :=
  bind_checkMagic_ok h

theorem bind_checkExecutable_ok {β : Type} {acc : AccountView} {err : UInt64}
    {f : Unit → SolanaM β} {r : β} {s s' : SvmState}
    (h : (checkExecutable acc err >>= f) s = .ok r s') :
    s.readU8 (acc + ABI.accIsExecutableOffset) ≠ 0 ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u
  unfold checkExecutable at h1
  obtain ⟨b, s1, hb, hreq⟩ := (bind_ok_iff _ _ () s s).mp h1
  unfold AccountView.isExecutable at hb
  obtain ⟨v, s2, h3, h4⟩ := (bind_ok_iff _ _ b s s1).mp hb
  obtain ⟨hv, hs2⟩ := (rawLoadU8_ok_iff _ v s s2).mp h3
  obtain ⟨hbv, hs1⟩ := (pure_ok_iff _ b s2 s1).mp h4
  subst hs2 hs1
  obtain ⟨hbt, _⟩ := (require_ok_iff b err () _ _).mp hreq
  rw [hbv, hv] at hbt
  exact ⟨bne_iff_ne.mp hbt, h2⟩

theorem bind_checkSystemProg_ok {β : Type} {sysProg : AccountView} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState} (h : (CPI.checkSystemProg sysProg >>= f) s = .ok r s') :
    accKey s sysProg = systemProgId ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u
  have hs := CPI.checkSystemProg_sound sysProg s s h1
  dsimp only at hs
  refine ⟨?_, h2⟩
  unfold accKey readPubkey systemProgId Pubkey.zero
  rw [u64_add_0] at hs
  rw [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]

theorem bind_checkTokenProg_ok {β : Type} {tokProg : AccountView} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState} (h : (CPI.checkTokenProg tokProg >>= f) s = .ok r s') :
    accKey s tokProg = splTokenProgId ∧ f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u
  have hs := CPI.checkTokenProg_sound tokProg s s h1
  dsimp only at hs
  refine ⟨?_, h2⟩
  unfold accKey readPubkey splTokenProgId
  rw [u64_add_0] at hs
  rw [hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2]

theorem bind_checkTokenOr2022Prog_ok {β : Type} {tokProg : AccountView} {f : Unit → SolanaM β}
    {r : β} {s s' : SvmState}
    (h : (CPI.checkTokenOr2022Prog tokProg >>= f) s = .ok r s') :
    (accKey s tokProg = splTokenProgId ∨ accKey s tokProg = splToken2022ProgId) ∧
      f () s = .ok r s' := by
  obtain ⟨u, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  cases u
  have hs := CPI.checkTokenOr2022Prog_sound tokProg s s h1
  dsimp only at hs
  refine ⟨?_, h2⟩
  unfold accKey readPubkey splTokenProgId splToken2022ProgId
  rw [u64_add_0] at hs
  rcases hs.2 with h1' | h2'
  · exact Or.inl (by rw [h1'.1, h1'.2.1, h1'.2.2.1, h1'.2.2.2])
  · exact Or.inr (by rw [h2'.1, h2'.2.1, h2'.2.2.1, h2'.2.2.2])

theorem bind_readDataU8_ok {β : Type} {acc : AccountView} {off : UInt64} {f : UInt8 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (AccountView.readDataU8 acc off >>= f) s = .ok r s') :
    f (s.readU8 (acc + (ABI.accDataOffset + off))) s = .ok r s' :=
  bind_rawLoadU8_ok h

theorem bind_readDataU32_ok {β : Type} {acc : AccountView} {off : UInt64} {f : UInt32 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (AccountView.readDataU32 acc off >>= f) s = .ok r s') :
    f (s.readU32 (acc + (ABI.accDataOffset + off))) s = .ok r s' :=
  bind_rawLoadU32_ok h

theorem bind_readDataU64_ok {β : Type} {acc : AccountView} {off : UInt64} {f : UInt64 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (AccountView.readDataU64 acc off >>= f) s = .ok r s') :
    f (s.readU64 (acc + (ABI.accDataOffset + off))) s = .ok r s' :=
  bind_rawLoadU64_ok h

theorem bind_readIxTag_ok {β : Type} {ix : ByteSlice} {err : UInt64} {f : UInt8 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (readIxTag ix err >>= f) s = .ok r s') :
    1 ≤ ix.len.toNat ∧ f (s.readU8 (ix.ptr + 0)) s = .ok r s' := by
  obtain ⟨v, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  unfold readIxTag at h1
  obtain ⟨hge, hld⟩ := bind_require_ok h1
  obtain ⟨hv, _⟩ := (loadU8_ok_iff ix.ptr 0 v s s).mp hld
  rw [hv] at h2
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  exact ⟨by simpa [h1Nat, UInt64.le_iff_toNat_le] using hge, h2⟩

theorem bind_readIxU8_ok {β : Type} {ix : ByteSlice} {off err : UInt64} {f : UInt8 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (readIxU8 ix off err >>= f) s = .ok r s') :
    (off + 1 ≤ ix.len) ∧ f (s.readU8 (ix.ptr + off)) s = .ok r s' := by
  obtain ⟨v, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  unfold readIxU8 at h1
  obtain ⟨hge, hld⟩ := bind_require_ok h1
  obtain ⟨hv, _⟩ := (loadU8_ok_iff ix.ptr off v s s).mp hld
  rw [hv] at h2
  exact ⟨by simpa using hge, h2⟩

theorem bind_readIxU64_ok {β : Type} {ix : ByteSlice} {off err : UInt64} {f : UInt64 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (readIxU64 ix off err >>= f) s = .ok r s') :
    (off + 8 ≤ ix.len) ∧ f (s.readU64 (ix.ptr + off)) s = .ok r s' := by
  obtain ⟨v, h1, h2⟩ := SvmPeel.bind_pureM_ok h
  unfold readIxU64 at h1
  obtain ⟨hge, hld⟩ := bind_require_ok h1
  obtain ⟨hv, _⟩ := (loadU64_ok_iff ix.ptr off v s s).mp hld
  rw [hv] at h2
  exact ⟨by simpa using hge, h2⟩

/-- Extended peel step that dispatches in O(1) by head constant for `pubkeyIsZero`,
`requireKey*`, `check*` (every `check*` arm, including `checkExecutable`, keeps its guard),
`readDataU*`, `readIx*`, `loadPubkeyAt`, and `Input.parse*` before falling back to `SvmPeel.svm_peel_step`. -/
elab "svm_peel_step_ext " h:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let fvar ← Lean.Elab.Tactic.getFVarId h
  let ty ← Lean.instantiateMVars (← Lean.Meta.inferType (Lean.mkFVar fvar))
  let some (_, lhs, _) := ty.eq? | throwError "svm_peel_step_ext: {h} is not an equation"
  let fn := lhs.appFn!
  let hd := fn.getAppFn
  let args := fn.getAppArgs
  let act? : Option Lean.Expr :=
    if hd.isConstOf ``Bind.bind && args.size ≥ 5 then some args[4]!
    else if hd.isConstOf ``SolanaM.bind && args.size ≥ 3 then some args[2]!
    else none
  let hg := Lean.mkIdentFrom h `hg
  if let some act := act? then
    match act.getAppFn.constName? with
    | some ``pubkeyIsZero =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_pubkeyIsZero_ok $h; svm_clean $h)))
      return
    | some ``LeanSVM.Verify.loadPubkeyAt =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_loadPubkeyAt_ok $h; svm_clean $h)))
      return
    | some ``LeanSVM.AccountView.readDataU8 =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_readDataU8_ok $h; svm_clean $h)))
      return
    | some ``LeanSVM.AccountView.readDataU32 =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_readDataU32_ok $h; svm_clean $h)))
      return
    | some ``LeanSVM.AccountView.readDataU64 =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_readDataU64_ok $h; svm_clean $h)))
      return
    | some ``LeanSVM.Verify.readIxTag =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_readIxTag_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.readIxU8 =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_readIxU8_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.readIxU64 =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_readIxU64_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.requireKeyEq =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_requireKeyEq_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.requireKeyNe =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_requireKeyNe_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.checkSigner =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkSigner_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.checkWritable =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkWritable_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.checkOwnedMagic =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkOwnedMagic_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.checkOwned =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkOwned_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.checkMagic =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkMagic_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.checkUninit =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkUninit_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.checkUninitErr =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkUninitErr_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.CPI.checkSystemProg =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkSystemProg_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.CPI.checkTokenProg =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkTokenProg_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.CPI.checkTokenOr2022Prog =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkTokenOr2022Prog_ok $h;
         obtain ⟨$hg:ident, $h:ident⟩ := $h; svm_clean $h)))
      return
    | some ``LeanSVM.Input.parseIxOnly
    | some ``LeanSVM.Input.parse0 | some ``LeanSVM.Input.parse1 | some ``LeanSVM.Input.parse2
    | some ``LeanSVM.Input.parse3 | some ``LeanSVM.Input.parse4 | some ``LeanSVM.Input.parse5
    | some ``LeanSVM.Input.parse6 | some ``LeanSVM.Input.parse7 | some ``LeanSVM.Input.parse8
    | some ``LeanSVM.Input.parse9
    | some ``LeanSVM.Input.parseStrict1 | some ``LeanSVM.Input.parseStrict2
    | some ``LeanSVM.Input.parseStrict3 | some ``LeanSVM.Input.parseStrict4
    | some ``LeanSVM.Input.parseStrict5 | some ``LeanSVM.Input.parseStrict6
    | some ``LeanSVM.Input.parseStrict7 | some ``LeanSVM.Input.parseStrict8
    | some ``LeanSVM.Verify.unpack1 | some ``LeanSVM.Verify.unpack2
    | some ``LeanSVM.Verify.unpack3 | some ``LeanSVM.Verify.unpack4
    | some ``LeanSVM.Verify.unpack5 | some ``LeanSVM.Verify.unpack6
    | some ``LeanSVM.Verify.unpack7 | some ``LeanSVM.Verify.unpack8 =>
      -- Keep the parse result equation as `hp : parseK .. s = .ok a s` (never drop payloads).
      let hp := Lean.mkIdentFrom h `hp
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := SvmPeel.bind_pureM_ok $h; obtain ⟨_, $hp:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | some ``LeanSVM.Verify.checkExecutable =>
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        (replace $h:ident := bind_checkExecutable_ok $h; obtain ⟨$hg:ident, $h:ident⟩ := $h;
         svm_clean $h)))
      return
    | _ => pure ()
  Lean.Elab.Tactic.evalTactic (← `(tactic| svm_peel_step $h))

/-- Peel all linear leading steps of `h` using the extended guard-preserving peel rules. -/
macro "svm_peel_ext_all " h:ident : tactic => `(tactic| repeat svm_peel_step_ext $h)

/-! ### 2. Generic Multi-Struct Disjoint Frames (`StructFrame2..4`) & `FrameCtx2..4` -/

private theorem read_preserved_of_stack {α : Type} (c : TypedStructCodec α)
    {s s' : SvmState} {p : Ptr} {v : α}
    (hr : c.read s p = v) (hv : SpanValid p c.size)
    (hw : MemStackOr s s' (fun _ => False)) : c.read s' p = v := by
  rw [c.read_eq_of_memStackOr hv hw (fun _ _ h => h)]; exact hr

private theorem read_preserved_of_disj {α : Type} (c : TypedStructCodec α)
    {s s' : SvmState} {p q sz : Ptr} {v : α}
    (hr : c.read s p = v) (hv : SpanValid p c.size)
    (hd : spansDisjoint q sz p c.size) (hw : MemStackOr s s' (inSpan q sz)) :
    c.read s' p = v := by
  rw [c.read_eq_of_memStackOr hv hw (fun _ hx => not_inSpan_of_spansDisjoint hd hx)]; exact hr

private theorem memStackOr_of_structWrites {p sz : Ptr} {allowed : List FieldSpan}
    {s s' : SvmState} (hv : SpanValid p sz)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hw : StructMemWrites p allowed s s') : MemStackOr s s' (inSpan p sz) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => hv.inSpan_sub (hFit g hg) hx) hw

private theorem memStackOr_of_fieldWrite {p sz : Ptr} {sp : FieldSpan} {s s' : SvmState}
    (hv : SpanValid p sz) (hFit : sp.off.toNat + sp.size.toNat ≤ sz.toNat)
    (hw : StructMemWrites p [sp] s s') : MemStackOr s s' (inSpan p sz) :=
  memStackOr_of_structWrites hv (fun _ hg => by cases List.mem_singleton.mp hg; exact hFit) hw

/-! #### 2.1 `StructFrame2` & `FrameCtx2` -/

/-- Pairwise-disjoint, non-wrapping account regions for two `TypedStructCodec` records. -/
structure StructFrame2 {α₁ α₂ : Type} (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (p1 p2 : Ptr) : Prop where
  v1 : SpanValid p1 c1.size
  v2 : SpanValid p2 c2.size
  d12 : spansDisjoint p1 c1.size p2 c2.size

/-- Union of two struct byte spans `[p1, p1 + c1.size)` and `[p2, p2 + c2.size)`. -/
def unionSpan2 {α₁ α₂ : Type} (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (p1 p2 : Ptr) (x : Ptr) : Prop :=
  inSpan p1 c1.size x ∨ inSpan p2 c2.size x

/-- Tracked two-struct state context from anchor state `s0` to `s`. -/
structure FrameCtx2 {α₁ α₂ : Type} (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (s0 s : SvmState) (p1 p2 : Ptr) (v1 : α₁) (v2 : α₂) : Prop where
  r1 : c1.read s p1 = v1
  r2 : c2.read s p2 = v2
  mem : MemStackOr s0 s (unionSpan2 c1 c2 p1 p2)

namespace FrameCtx2

variable {α₁ α₂ : Type} {c1 : TypedStructCodec α₁} {c2 : TypedStructCodec α₂}
  {s0 s s' s'' : SvmState} {p1 p2 : Ptr} {v1 v1' : α₁} {v2 v2' : α₂}

theorem refl (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (s : SvmState) (p1 p2 : Ptr) :
    FrameCtx2 c1 c2 s s p1 p2 (c1.read s p1) (c2.read s p2) :=
  ⟨rfl, rfl, MemStackOr.refl s _⟩

theorem trans (h12 : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2)
    (h23 : FrameCtx2 c1 c2 s s' p1 p2 v1' v2') :
    FrameCtx2 c1 c2 s0 s' p1 p2 v1' v2' :=
  ⟨h23.r1, h23.r2, h12.mem.trans_same h23.mem⟩

theorem stackOnly (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) (f : StructFrame2 c1 c2 p1 p2)
    (hSt : MemStackOr s s' (fun _ => False)) : FrameCtx2 c1 c2 s0 s' p1 p2 v1 v2 :=
  ⟨read_preserved_of_stack c1 ctx.r1 f.v1 hSt,
   read_preserved_of_stack c2 ctx.r2 f.v2 hSt,
   ctx.mem.trans_same (hSt.weaken (fun _ => False.elim))⟩

theorem stackOnly_mem (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) (f : StructFrame2 c1 c2 p1 p2)
    (hSt : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    FrameCtx2 c1 c2 s0 s' p1 p2 v1 v2 :=
  ctx.stackOnly f (MemStackOr.of_stack_writes _ hSt)

theorem upd1 (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) (f : StructFrame2 c1 c2 p1 p2)
    (hr : c1.read s' p1 = v1') (hw : MemStackOr s s' (inSpan p1 c1.size)) :
    FrameCtx2 c1 c2 s0 s' p1 p2 v1' v2 :=
  ⟨hr,
   read_preserved_of_disj c2 ctx.r2 f.v2 f.d12 hw,
   ctx.mem.trans_same (hw.weaken (fun _ => Or.inl))⟩

theorem upd2 (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) (f : StructFrame2 c1 c2 p1 p2)
    (hr : c2.read s' p2 = v2') (hw : MemStackOr s s' (inSpan p2 c2.size)) :
    FrameCtx2 c1 c2 s0 s' p1 p2 v1 v2' :=
  ⟨read_preserved_of_disj c1 ctx.r1 f.v1 (spansDisjoint_symm f.d12) hw,
   hr,
   ctx.mem.trans_same (hw.weaken (fun _ => Or.inr))⟩

theorem upd1_writes (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) (f : StructFrame2 c1 c2 p1 p2)
    {allowed : List FieldSpan} (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c1.size.toNat)
    (hr : c1.read s' p1 = v1') (hw : StructMemWrites p1 allowed s s') :
    FrameCtx2 c1 c2 s0 s' p1 p2 v1' v2 :=
  ctx.upd1 f hr (memStackOr_of_structWrites f.v1 hFit hw)

theorem upd2_writes (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) (f : StructFrame2 c1 c2 p1 p2)
    {allowed : List FieldSpan} (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c2.size.toNat)
    (hr : c2.read s' p2 = v2') (hw : StructMemWrites p2 allowed s s') :
    FrameCtx2 c1 c2 s0 s' p1 p2 v1 v2' :=
  ctx.upd2 f hr (memStackOr_of_structWrites f.v2 hFit hw)

theorem upd1_field (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) (f : StructFrame2 c1 c2 p1 p2)
    {sp : FieldSpan} (hFit : sp.off.toNat + sp.size.toNat ≤ c1.size.toNat)
    (hr : c1.read s' p1 = v1') (hw : StructMemWrites p1 [sp] s s') :
    FrameCtx2 c1 c2 s0 s' p1 p2 v1' v2 :=
  ctx.upd1 f hr (memStackOr_of_fieldWrite f.v1 hFit hw)

theorem upd2_field (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) (f : StructFrame2 c1 c2 p1 p2)
    {sp : FieldSpan} (hFit : sp.off.toNat + sp.size.toNat ≤ c2.size.toNat)
    (hr : c2.read s' p2 = v2') (hw : StructMemWrites p2 [sp] s s') :
    FrameCtx2 c1 c2 s0 s' p1 p2 v1 v2' :=
  ctx.upd2 f hr (memStackOr_of_fieldWrite f.v2 hFit hw)

theorem preserves_outside (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) {x : Ptr}
    (hStack : STACK_MEM_HI.toNat ≤ x.toNat)
    (hOut1 : ¬ inSpan p1 c1.size x) (hOut2 : ¬ inSpan p2 c2.size x) :
    s.mem x = s0.mem x :=
  ctx.mem x (fun h => h.elim (fun hSt => by omega) (fun hu => hu.elim hOut1 hOut2))

theorem preserves_span_outside (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) {q sz : Ptr}
    (hq : SpanValid q sz)
    (hd1 : spansDisjoint q sz p1 c1.size) (hd2 : spansDisjoint q sz p2 c2.size) :
    AccMemUnchanged s0 s q sz :=
  ctx.mem.accMemUnchanged hq fun _ hx hu =>
    hu.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd1) hx)
      (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd2) hx)

theorem preserves_other_struct (ctx : FrameCtx2 c1 c2 s0 s p1 p2 v1 v2) {α : Type}
    (c : TypedStructCodec α) {q : Ptr} (hq : SpanValid q c.size)
    (hd1 : spansDisjoint q c.size p1 c1.size) (hd2 : spansDisjoint q c.size p2 c2.size) :
    c.read s q = c.read s0 q :=
  c.read_local hq (ctx.preserves_span_outside hq hd1 hd2)

end FrameCtx2

/-! #### 2.2 `StructFrame3` & `FrameCtx3` -/

/-- Pairwise-disjoint, non-wrapping account regions for three `TypedStructCodec` records. -/
structure StructFrame3 {α₁ α₂ α₃ : Type} (c1 : TypedStructCodec α₁)
    (c2 : TypedStructCodec α₂) (c3 : TypedStructCodec α₃) (p1 p2 p3 : Ptr) : Prop where
  v1 : SpanValid p1 c1.size
  v2 : SpanValid p2 c2.size
  v3 : SpanValid p3 c3.size
  d12 : spansDisjoint p1 c1.size p2 c2.size
  d13 : spansDisjoint p1 c1.size p3 c3.size
  d23 : spansDisjoint p2 c2.size p3 c3.size

namespace StructFrame3

variable {α₁ α₂ α₃ : Type} {c1 : TypedStructCodec α₁} {c2 : TypedStructCodec α₂}
  {c3 : TypedStructCodec α₃} {p1 p2 p3 : Ptr}

theorem to12 (f : StructFrame3 c1 c2 c3 p1 p2 p3) : StructFrame2 c1 c2 p1 p2 := ⟨f.v1, f.v2, f.d12⟩
theorem to13 (f : StructFrame3 c1 c2 c3 p1 p2 p3) : StructFrame2 c1 c3 p1 p3 := ⟨f.v1, f.v3, f.d13⟩
theorem to23 (f : StructFrame3 c1 c2 c3 p1 p2 p3) : StructFrame2 c2 c3 p2 p3 := ⟨f.v2, f.v3, f.d23⟩

end StructFrame3

/-- Union of three struct byte spans `[p1, p1 + c1.size)`, `[p2, p2 + c2.size)`,
`[p3, p3 + c3.size)`. -/
def unionSpan3 {α₁ α₂ α₃ : Type} (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (c3 : TypedStructCodec α₃) (p1 p2 p3 : Ptr) (x : Ptr) : Prop :=
  inSpan p1 c1.size x ∨ inSpan p2 c2.size x ∨ inSpan p3 c3.size x

/-- Tracked three-struct state context from anchor state `s0` to `s`. -/
structure FrameCtx3 {α₁ α₂ α₃ : Type} (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (c3 : TypedStructCodec α₃) (s0 s : SvmState) (p1 p2 p3 : Ptr)
    (v1 : α₁) (v2 : α₂) (v3 : α₃) : Prop where
  r1 : c1.read s p1 = v1
  r2 : c2.read s p2 = v2
  r3 : c3.read s p3 = v3
  mem : MemStackOr s0 s (unionSpan3 c1 c2 c3 p1 p2 p3)

namespace FrameCtx3

variable {α₁ α₂ α₃ : Type} {c1 : TypedStructCodec α₁} {c2 : TypedStructCodec α₂}
  {c3 : TypedStructCodec α₃} {s0 s s' : SvmState} {p1 p2 p3 : Ptr}
  {v1 v1' : α₁} {v2 v2' : α₂} {v3 v3' : α₃}

theorem refl (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂) (c3 : TypedStructCodec α₃)
    (s : SvmState) (p1 p2 p3 : Ptr) :
    FrameCtx3 c1 c2 c3 s s p1 p2 p3 (c1.read s p1) (c2.read s p2) (c3.read s p3) :=
  ⟨rfl, rfl, rfl, MemStackOr.refl s _⟩

theorem trans (h12 : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (h23 : FrameCtx3 c1 c2 c3 s s' p1 p2 p3 v1' v2' v3') :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1' v2' v3' :=
  ⟨h23.r1, h23.r2, h23.r3, h12.mem.trans_same h23.mem⟩

theorem stackOnly (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) (hSt : MemStackOr s s' (fun _ => False)) :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1 v2 v3 :=
  ⟨read_preserved_of_stack c1 ctx.r1 f.v1 hSt,
   read_preserved_of_stack c2 ctx.r2 f.v2 hSt,
   read_preserved_of_stack c3 ctx.r3 f.v3 hSt,
   ctx.mem.trans_same (hSt.weaken (fun _ => False.elim))⟩

theorem stackOnly_mem (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3)
    (hSt : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1 v2 v3 :=
  ctx.stackOnly f (MemStackOr.of_stack_writes _ hSt)

theorem upd1 (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) (hr : c1.read s' p1 = v1')
    (hw : MemStackOr s s' (inSpan p1 c1.size)) :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1' v2 v3 :=
  ⟨hr,
   read_preserved_of_disj c2 ctx.r2 f.v2 f.d12 hw,
   read_preserved_of_disj c3 ctx.r3 f.v3 f.d13 hw,
   ctx.mem.trans_same (hw.weaken (fun _ => Or.inl))⟩

theorem upd2 (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) (hr : c2.read s' p2 = v2')
    (hw : MemStackOr s s' (inSpan p2 c2.size)) :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1 v2' v3 :=
  ⟨read_preserved_of_disj c1 ctx.r1 f.v1 (spansDisjoint_symm f.d12) hw,
   hr,
   read_preserved_of_disj c3 ctx.r3 f.v3 f.d23 hw,
   ctx.mem.trans_same (hw.weaken (fun _ hx => Or.inr (Or.inl hx)))⟩

theorem upd3 (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) (hr : c3.read s' p3 = v3')
    (hw : MemStackOr s s' (inSpan p3 c3.size)) :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1 v2 v3' :=
  ⟨read_preserved_of_disj c1 ctx.r1 f.v1 (spansDisjoint_symm f.d13) hw,
   read_preserved_of_disj c2 ctx.r2 f.v2 (spansDisjoint_symm f.d23) hw,
   hr,
   ctx.mem.trans_same (hw.weaken (fun _ hx => Or.inr (Or.inr hx)))⟩

theorem upd1_writes (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c1.size.toNat)
    (hr : c1.read s' p1 = v1') (hw : StructMemWrites p1 allowed s s') :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1' v2 v3 :=
  ctx.upd1 f hr (memStackOr_of_structWrites f.v1 hFit hw)

theorem upd2_writes (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c2.size.toNat)
    (hr : c2.read s' p2 = v2') (hw : StructMemWrites p2 allowed s s') :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1 v2' v3 :=
  ctx.upd2 f hr (memStackOr_of_structWrites f.v2 hFit hw)

theorem upd3_writes (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c3.size.toNat)
    (hr : c3.read s' p3 = v3') (hw : StructMemWrites p3 allowed s s') :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1 v2 v3' :=
  ctx.upd3 f hr (memStackOr_of_structWrites f.v3 hFit hw)

theorem upd1_field (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) {sp : FieldSpan}
    (hFit : sp.off.toNat + sp.size.toNat ≤ c1.size.toNat)
    (hr : c1.read s' p1 = v1') (hw : StructMemWrites p1 [sp] s s') :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1' v2 v3 :=
  ctx.upd1 f hr (memStackOr_of_fieldWrite f.v1 hFit hw)

theorem upd2_field (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) {sp : FieldSpan}
    (hFit : sp.off.toNat + sp.size.toNat ≤ c2.size.toNat)
    (hr : c2.read s' p2 = v2') (hw : StructMemWrites p2 [sp] s s') :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1 v2' v3 :=
  ctx.upd2 f hr (memStackOr_of_fieldWrite f.v2 hFit hw)

theorem upd3_field (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3)
    (f : StructFrame3 c1 c2 c3 p1 p2 p3) {sp : FieldSpan}
    (hFit : sp.off.toNat + sp.size.toNat ≤ c3.size.toNat)
    (hr : c3.read s' p3 = v3') (hw : StructMemWrites p3 [sp] s s') :
    FrameCtx3 c1 c2 c3 s0 s' p1 p2 p3 v1 v2 v3' :=
  ctx.upd3 f hr (memStackOr_of_fieldWrite f.v3 hFit hw)

theorem preserves_outside (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3) {x : Ptr}
    (hStack : STACK_MEM_HI.toNat ≤ x.toNat) (hOut1 : ¬ inSpan p1 c1.size x)
    (hOut2 : ¬ inSpan p2 c2.size x) (hOut3 : ¬ inSpan p3 c3.size x) :
    s.mem x = s0.mem x :=
  ctx.mem x (fun h => h.elim (fun hSt => by omega)
    (fun hu => hu.elim hOut1 (fun hu2 => hu2.elim hOut2 hOut3)))

theorem preserves_span_outside (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3) {q sz : Ptr}
    (hq : SpanValid q sz) (hd1 : spansDisjoint q sz p1 c1.size)
    (hd2 : spansDisjoint q sz p2 c2.size) (hd3 : spansDisjoint q sz p3 c3.size) :
    AccMemUnchanged s0 s q sz :=
  ctx.mem.accMemUnchanged hq fun _ hx hu =>
    hu.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd1) hx) fun hu2 =>
      hu2.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd2) hx)
        (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd3) hx)

theorem preserves_other_struct (ctx : FrameCtx3 c1 c2 c3 s0 s p1 p2 p3 v1 v2 v3) {α : Type}
    (c : TypedStructCodec α) {q : Ptr} (hq : SpanValid q c.size)
    (hd1 : spansDisjoint q c.size p1 c1.size) (hd2 : spansDisjoint q c.size p2 c2.size)
    (hd3 : spansDisjoint q c.size p3 c3.size) :
    c.read s q = c.read s0 q :=
  c.read_local hq (ctx.preserves_span_outside hq hd1 hd2 hd3)

end FrameCtx3

/-! #### 2.3 `StructFrame4` & `FrameCtx4` -/

/-- Pairwise-disjoint, non-wrapping account regions for four `TypedStructCodec` records. -/
structure StructFrame4 {α₁ α₂ α₃ α₄ : Type} (c1 : TypedStructCodec α₁)
    (c2 : TypedStructCodec α₂) (c3 : TypedStructCodec α₃) (c4 : TypedStructCodec α₄)
    (p1 p2 p3 p4 : Ptr) : Prop where
  v1 : SpanValid p1 c1.size
  v2 : SpanValid p2 c2.size
  v3 : SpanValid p3 c3.size
  v4 : SpanValid p4 c4.size
  d12 : spansDisjoint p1 c1.size p2 c2.size
  d13 : spansDisjoint p1 c1.size p3 c3.size
  d14 : spansDisjoint p1 c1.size p4 c4.size
  d23 : spansDisjoint p2 c2.size p3 c3.size
  d24 : spansDisjoint p2 c2.size p4 c4.size
  d34 : spansDisjoint p3 c3.size p4 c4.size

namespace StructFrame4

variable {α₁ α₂ α₃ α₄ : Type} {c1 : TypedStructCodec α₁} {c2 : TypedStructCodec α₂}
  {c3 : TypedStructCodec α₃} {c4 : TypedStructCodec α₄} {p1 p2 p3 p4 : Ptr}

theorem to123 (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) : StructFrame3 c1 c2 c3 p1 p2 p3 :=
  ⟨f.v1, f.v2, f.v3, f.d12, f.d13, f.d23⟩
theorem to124 (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) : StructFrame3 c1 c2 c4 p1 p2 p4 :=
  ⟨f.v1, f.v2, f.v4, f.d12, f.d14, f.d24⟩
theorem to134 (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) : StructFrame3 c1 c3 c4 p1 p3 p4 :=
  ⟨f.v1, f.v3, f.v4, f.d13, f.d14, f.d34⟩
theorem to234 (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) : StructFrame3 c2 c3 c4 p2 p3 p4 :=
  ⟨f.v2, f.v3, f.v4, f.d23, f.d24, f.d34⟩

end StructFrame4

/-- Union of four struct byte spans `[p_i, p_i + c_i.size)`. -/
def unionSpan4 {α₁ α₂ α₃ α₄ : Type} (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (c3 : TypedStructCodec α₃) (c4 : TypedStructCodec α₄)
    (p1 p2 p3 p4 : Ptr) (x : Ptr) : Prop :=
  inSpan p1 c1.size x ∨ inSpan p2 c2.size x ∨ inSpan p3 c3.size x ∨ inSpan p4 c4.size x

/-- Tracked four-struct state context from anchor state `s0` to `s`. -/
structure FrameCtx4 {α₁ α₂ α₃ α₄ : Type} (c1 : TypedStructCodec α₁)
    (c2 : TypedStructCodec α₂) (c3 : TypedStructCodec α₃) (c4 : TypedStructCodec α₄)
    (s0 s : SvmState) (p1 p2 p3 p4 : Ptr) (v1 : α₁) (v2 : α₂) (v3 : α₃) (v4 : α₄) : Prop where
  r1 : c1.read s p1 = v1
  r2 : c2.read s p2 = v2
  r3 : c3.read s p3 = v3
  r4 : c4.read s p4 = v4
  mem : MemStackOr s0 s (unionSpan4 c1 c2 c3 c4 p1 p2 p3 p4)

namespace FrameCtx4

variable {α₁ α₂ α₃ α₄ : Type} {c1 : TypedStructCodec α₁} {c2 : TypedStructCodec α₂}
  {c3 : TypedStructCodec α₃} {c4 : TypedStructCodec α₄} {s0 s s' : SvmState}
  {p1 p2 p3 p4 : Ptr} {v1 v1' : α₁} {v2 v2' : α₂} {v3 v3' : α₃} {v4 v4' : α₄}

theorem refl (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (c3 : TypedStructCodec α₃) (c4 : TypedStructCodec α₄)
    (s : SvmState) (p1 p2 p3 p4 : Ptr) :
    FrameCtx4 c1 c2 c3 c4 s s p1 p2 p3 p4
      (c1.read s p1) (c2.read s p2) (c3.read s p3) (c4.read s p4) :=
  ⟨rfl, rfl, rfl, rfl, MemStackOr.refl s _⟩

theorem trans (h12 : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (h23 : FrameCtx4 c1 c2 c3 c4 s s' p1 p2 p3 p4 v1' v2' v3' v4') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1' v2' v3' v4' :=
  ⟨h23.r1, h23.r2, h23.r3, h23.r4, h12.mem.trans_same h23.mem⟩

theorem stackOnly (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) (hSt : MemStackOr s s' (fun _ => False)) :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2 v3 v4 :=
  ⟨read_preserved_of_stack c1 ctx.r1 f.v1 hSt,
   read_preserved_of_stack c2 ctx.r2 f.v2 hSt,
   read_preserved_of_stack c3 ctx.r3 f.v3 hSt,
   read_preserved_of_stack c4 ctx.r4 f.v4 hSt,
   ctx.mem.trans_same (hSt.weaken (fun _ => False.elim))⟩

theorem stackOnly_mem (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4)
    (hSt : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2 v3 v4 :=
  ctx.stackOnly f (MemStackOr.of_stack_writes _ hSt)

theorem upd1 (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) (hr : c1.read s' p1 = v1')
    (hw : MemStackOr s s' (inSpan p1 c1.size)) :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1' v2 v3 v4 :=
  ⟨hr,
   read_preserved_of_disj c2 ctx.r2 f.v2 f.d12 hw,
   read_preserved_of_disj c3 ctx.r3 f.v3 f.d13 hw,
   read_preserved_of_disj c4 ctx.r4 f.v4 f.d14 hw,
   ctx.mem.trans_same (hw.weaken (fun _ => Or.inl))⟩

theorem upd2 (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) (hr : c2.read s' p2 = v2')
    (hw : MemStackOr s s' (inSpan p2 c2.size)) :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2' v3 v4 :=
  ⟨read_preserved_of_disj c1 ctx.r1 f.v1 (spansDisjoint_symm f.d12) hw,
   hr,
   read_preserved_of_disj c3 ctx.r3 f.v3 f.d23 hw,
   read_preserved_of_disj c4 ctx.r4 f.v4 f.d24 hw,
   ctx.mem.trans_same (hw.weaken (fun _ hx => Or.inr (Or.inl hx)))⟩

theorem upd3 (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) (hr : c3.read s' p3 = v3')
    (hw : MemStackOr s s' (inSpan p3 c3.size)) :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2 v3' v4 :=
  ⟨read_preserved_of_disj c1 ctx.r1 f.v1 (spansDisjoint_symm f.d13) hw,
   read_preserved_of_disj c2 ctx.r2 f.v2 (spansDisjoint_symm f.d23) hw,
   hr,
   read_preserved_of_disj c4 ctx.r4 f.v4 f.d34 hw,
   ctx.mem.trans_same (hw.weaken (fun _ hx => Or.inr (Or.inr (Or.inl hx))))⟩

theorem upd4 (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) (hr : c4.read s' p4 = v4')
    (hw : MemStackOr s s' (inSpan p4 c4.size)) :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2 v3 v4' :=
  ⟨read_preserved_of_disj c1 ctx.r1 f.v1 (spansDisjoint_symm f.d14) hw,
   read_preserved_of_disj c2 ctx.r2 f.v2 (spansDisjoint_symm f.d24) hw,
   read_preserved_of_disj c3 ctx.r3 f.v3 (spansDisjoint_symm f.d34) hw,
   hr,
   ctx.mem.trans_same (hw.weaken (fun _ hx => Or.inr (Or.inr (Or.inr hx))))⟩

theorem upd1_writes (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c1.size.toNat)
    (hr : c1.read s' p1 = v1') (hw : StructMemWrites p1 allowed s s') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1' v2 v3 v4 :=
  ctx.upd1 f hr (memStackOr_of_structWrites f.v1 hFit hw)

theorem upd2_writes (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c2.size.toNat)
    (hr : c2.read s' p2 = v2') (hw : StructMemWrites p2 allowed s s') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2' v3 v4 :=
  ctx.upd2 f hr (memStackOr_of_structWrites f.v2 hFit hw)

theorem upd3_writes (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c3.size.toNat)
    (hr : c3.read s' p3 = v3') (hw : StructMemWrites p3 allowed s s') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2 v3' v4 :=
  ctx.upd3 f hr (memStackOr_of_structWrites f.v3 hFit hw)

theorem upd4_writes (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) {allowed : List FieldSpan}
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ c4.size.toNat)
    (hr : c4.read s' p4 = v4') (hw : StructMemWrites p4 allowed s s') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2 v3 v4' :=
  ctx.upd4 f hr (memStackOr_of_structWrites f.v4 hFit hw)

theorem upd1_field (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) {sp : FieldSpan}
    (hFit : sp.off.toNat + sp.size.toNat ≤ c1.size.toNat)
    (hr : c1.read s' p1 = v1') (hw : StructMemWrites p1 [sp] s s') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1' v2 v3 v4 :=
  ctx.upd1 f hr (memStackOr_of_fieldWrite f.v1 hFit hw)

theorem upd2_field (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) {sp : FieldSpan}
    (hFit : sp.off.toNat + sp.size.toNat ≤ c2.size.toNat)
    (hr : c2.read s' p2 = v2') (hw : StructMemWrites p2 [sp] s s') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2' v3 v4 :=
  ctx.upd2 f hr (memStackOr_of_fieldWrite f.v2 hFit hw)

theorem upd3_field (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) {sp : FieldSpan}
    (hFit : sp.off.toNat + sp.size.toNat ≤ c3.size.toNat)
    (hr : c3.read s' p3 = v3') (hw : StructMemWrites p3 [sp] s s') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2 v3' v4 :=
  ctx.upd3 f hr (memStackOr_of_fieldWrite f.v3 hFit hw)

theorem upd4_field (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    (f : StructFrame4 c1 c2 c3 c4 p1 p2 p3 p4) {sp : FieldSpan}
    (hFit : sp.off.toNat + sp.size.toNat ≤ c4.size.toNat)
    (hr : c4.read s' p4 = v4') (hw : StructMemWrites p4 [sp] s s') :
    FrameCtx4 c1 c2 c3 c4 s0 s' p1 p2 p3 p4 v1 v2 v3 v4' :=
  ctx.upd4 f hr (memStackOr_of_fieldWrite f.v4 hFit hw)

theorem preserves_outside (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4) {x : Ptr}
    (hStack : STACK_MEM_HI.toNat ≤ x.toNat) (hOut1 : ¬ inSpan p1 c1.size x)
    (hOut2 : ¬ inSpan p2 c2.size x) (hOut3 : ¬ inSpan p3 c3.size x)
    (hOut4 : ¬ inSpan p4 c4.size x) :
    s.mem x = s0.mem x :=
  ctx.mem x (fun h => h.elim (fun hSt => by omega)
    (fun hu => hu.elim hOut1 (fun hu2 => hu2.elim hOut2 (fun hu3 => hu3.elim hOut3 hOut4))))

theorem preserves_span_outside (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    {q sz : Ptr} (hq : SpanValid q sz)
    (hd1 : spansDisjoint q sz p1 c1.size) (hd2 : spansDisjoint q sz p2 c2.size)
    (hd3 : spansDisjoint q sz p3 c3.size) (hd4 : spansDisjoint q sz p4 c4.size) :
    AccMemUnchanged s0 s q sz :=
  ctx.mem.accMemUnchanged hq fun _ hx hu =>
    hu.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd1) hx) fun hu2 =>
      hu2.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd2) hx) fun hu3 =>
        hu3.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd3) hx)
          (not_inSpan_of_spansDisjoint (spansDisjoint_symm hd4) hx)

theorem preserves_other_struct (ctx : FrameCtx4 c1 c2 c3 c4 s0 s p1 p2 p3 p4 v1 v2 v3 v4)
    {α : Type} (c : TypedStructCodec α) {q : Ptr} (hq : SpanValid q c.size)
    (hd1 : spansDisjoint q c.size p1 c1.size) (hd2 : spansDisjoint q c.size p2 c2.size)
    (hd3 : spansDisjoint q c.size p3 c3.size) (hd4 : spansDisjoint q c.size p4 c4.size) :
    c.read s q = c.read s0 q :=
  c.read_local hq (ctx.preserves_span_outside hq hd1 hd2 hd3 hd4)

end FrameCtx4

/-! #### 2.4 `TxSlotBundle` Constructors for `StructFrame2..4` -/

section BundleFrames

open LeanSVM.Verify.FrameAuto

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat}

private theorem bundle_data_within {b : TxSlotBundle c metas signers ix progId n} {i : Fin n}
    (hi : b.nonDup i = true) {sz : UInt64}
    (hFit : sz.toNat ≤ (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    WithinSlot b i (b.dataPtr i.val) sz :=
  slot_data_span hi hFit

theorem StructFrame2.of_bundle {α₁ α₂ : Type}
    (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    {b : TxSlotBundle c metas signers ix progId n} {i1 i2 : Fin n}
    (h1 : b.nonDup i1 = true) (h2 : b.nonDup i2 = true) (hne : i1 ≠ i2)
    (hFit1 : c1.size.toNat ≤ (b.acct i1).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hFit2 : c2.size.toNat ≤ (b.acct i2).data.size + ABI.maxPermittedDataIncrease.toNat) :
    StructFrame2 c1 c2 (b.dataPtr i1.val) (b.dataPtr i2.val) :=
  let w1 := bundle_data_within h1 hFit1
  let w2 := bundle_data_within h2 hFit2
  ⟨slot_spanValid w1 h1, slot_spanValid w2 h2, slots_disjoint w1 w2 hne h1 h2⟩

theorem StructFrame3.of_bundle {α₁ α₂ α₃ : Type}
    (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂) (c3 : TypedStructCodec α₃)
    {b : TxSlotBundle c metas signers ix progId n} {i1 i2 i3 : Fin n}
    (h1 : b.nonDup i1 = true) (h2 : b.nonDup i2 = true) (h3 : b.nonDup i3 = true)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (hFit1 : c1.size.toNat ≤ (b.acct i1).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hFit2 : c2.size.toNat ≤ (b.acct i2).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hFit3 : c3.size.toNat ≤ (b.acct i3).data.size + ABI.maxPermittedDataIncrease.toNat) :
    StructFrame3 c1 c2 c3 (b.dataPtr i1.val) (b.dataPtr i2.val) (b.dataPtr i3.val) :=
  let f12 := StructFrame2.of_bundle c1 c2 h1 h2 h12 hFit1 hFit2
  let f13 := StructFrame2.of_bundle c1 c3 h1 h3 h13 hFit1 hFit3
  let f23 := StructFrame2.of_bundle c2 c3 h2 h3 h23 hFit2 hFit3
  ⟨f12.v1, f12.v2, f13.v2, f12.d12, f13.d12, f23.d12⟩

theorem StructFrame4.of_bundle {α₁ α₂ α₃ α₄ : Type}
    (c1 : TypedStructCodec α₁) (c2 : TypedStructCodec α₂)
    (c3 : TypedStructCodec α₃) (c4 : TypedStructCodec α₄)
    {b : TxSlotBundle c metas signers ix progId n} {i1 i2 i3 i4 : Fin n}
    (h1 : b.nonDup i1 = true) (h2 : b.nonDup i2 = true)
    (h3 : b.nonDup i3 = true) (h4 : b.nonDup i4 = true)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4)
    (hFit1 : c1.size.toNat ≤ (b.acct i1).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hFit2 : c2.size.toNat ≤ (b.acct i2).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hFit3 : c3.size.toNat ≤ (b.acct i3).data.size + ABI.maxPermittedDataIncrease.toNat)
    (hFit4 : c4.size.toNat ≤ (b.acct i4).data.size + ABI.maxPermittedDataIncrease.toNat) :
    StructFrame4 c1 c2 c3 c4
      (b.dataPtr i1.val) (b.dataPtr i2.val) (b.dataPtr i3.val) (b.dataPtr i4.val) :=
  let f123 := StructFrame3.of_bundle c1 c2 c3 h1 h2 h3 h12 h13 h23 hFit1 hFit2 hFit3
  let f14 := StructFrame2.of_bundle c1 c4 h1 h4 h14 hFit1 hFit4
  let f24 := StructFrame2.of_bundle c2 c4 h2 h4 h24 hFit2 hFit4
  let f34 := StructFrame2.of_bundle c3 c4 h3 h4 h34 hFit3 hFit4
  ⟨f123.v1, f123.v2, f123.v3, f14.v2, f123.d12, f123.d13, f14.d12, f123.d23, f24.d12, f34.d12⟩

end BundleFrames

/-! ### 3. Composable `StackStep` / `StackRoom` Lemmas & `pubkeyCopy` / `zeroWords` Framing -/

abbrev StackRoom := LeanSVM.Verify.MathSpecs.StackRoom
abbrev StackStep := LeanSVM.Verify.MathSpecs.StackStep

namespace StackRoom

theorem mono {s : SvmState} {n1 n2 : Nat} (h : StackRoom s n2) (hle : n1 ≤ n2) :
    StackRoom s n1 :=
  MathSpecs.StackRoom.mono h hle

theorem of_sp_eq {s s' : SvmState} {need : Nat} (hr : StackRoom s need)
    (h : s'.stackSp = s.stackSp) : StackRoom s' need := by
  unfold StackRoom MathSpecs.StackRoom at *; rw [h]; exact hr

end StackRoom

namespace StackStep

theorem refl (s : SvmState) (cost : Nat) : StackStep s s cost :=
  MathSpecs.StackStep.refl s cost

theorem trans {s1 s2 s3 : SvmState} {k1 k2 : Nat}
    (h1 : StackStep s1 s2 k1) (h2 : StackStep s2 s3 k2) : StackStep s1 s3 (k1 + k2) :=
  MathSpecs.StackStep.trans h1 h2

theorem mono {s s' : SvmState} {k1 k2 : Nat} (h : StackStep s s' k1) (hle : k1 ≤ k2) :
    StackStep s s' k2 :=
  ⟨Nat.le_trans (Nat.sub_le_sub_left hle s.stackSp.toNat) h.1, h.2⟩

theorem of_sp_eq {s s' : SvmState} (cost : Nat) (h : s'.stackSp = s.stackSp) :
    StackStep s s' cost := by
  unfold StackStep MathSpecs.StackStep; rw [h]; exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem trans_sp_eq {s s1 s2 : SvmState} {k : Nat} (h : StackStep s s1 k)
    (e : s2.stackSp = s1.stackSp) : StackStep s s2 k := by
  unfold StackStep MathSpecs.StackStep at *; rw [e]; exact h

theorem room_after {s1 s2 : SvmState} {need k : Nat}
    (hr : StackRoom s1 (need + k)) (hs : StackStep s1 s2 k) : StackRoom s2 need :=
  MathSpecs.StackStep.room_after hr hs

theorem of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) (cost : Nat)
    {s s' : SvmState} {r : α} (h : m s = .ok r s') : StackStep s s' cost := by
  rw [hp s r s' h]; exact refl s cost

end StackStep

/-! #### Outside-Write Framing for `pubkeyCopy` & `CPI.zeroWords` -/

theorem pubkeyCopy_memStackOr {dst src : Ptr} {s s' : SvmState}
    (hNW : dst.toNat + 32 ≤ 2 ^ 64) (h : LeanSVM.pubkeyCopy dst src s = .ok () s') :
    MemStackOr s s' (inSpan dst 32) :=
  MemStackOr.of_acc_writesWithin (WritesWithin.pubkeyCopy dst src hNW) h

theorem pubkeyCopy_memStackOr_sub {dst src : Ptr} {W : Ptr → Prop} {s s' : SvmState}
    (hSub : ∀ x, inSpan dst 32 x → W x) (hNW : dst.toNat + 32 ≤ 2 ^ 64)
    (h : LeanSVM.pubkeyCopy dst src s = .ok () s') : MemStackOr s s' W :=
  (pubkeyCopy_memStackOr hNW h).weaken hSub

theorem pubkeyCopy_stackSp {dst src : Ptr} {s s' : SvmState}
    (h : LeanSVM.pubkeyCopy dst src s = .ok () s') : s'.stackSp = s.stackSp := by
  unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h
  cases h
  rfl

theorem pubkeyCopy_stackStep {dst src : Ptr} {s s' : SvmState} (cost : Nat)
    (h : LeanSVM.pubkeyCopy dst src s = .ok () s') : StackStep s s' cost :=
  StackStep.of_sp_eq cost (pubkeyCopy_stackSp h)

theorem pubkeyCopy_preserves_outside {dst src : Ptr} {s s' : SvmState}
    (hNW : dst.toNat + 32 ≤ 2 ^ 64) (h : LeanSVM.pubkeyCopy dst src s = .ok () s')
    {x : Ptr} (hx : ¬ inSpan dst 32 x) : s'.mem x = s.mem x :=
  WritesWithin.pubkeyCopy dst src hNW s () s' h x hx

theorem zeroWords_memStackOr {base off nWords : UInt64} {s s' : SvmState}
    (hNoWrap : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNoWrap : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (h : CPI.zeroWords base off nWords s = .ok () s') :
    MemStackOr s s' (inSpanNat (base + off) (nWords.toNat * 8)) :=
  MemStackOr.of_acc_writesWithin (WritesWithin.zeroWords base off nWords hNoWrap hOffNoWrap) h

theorem zeroWords_memStackOr_span {base sz off nWords : UInt64} {s s' : SvmState}
    (hv : SpanValid base sz) (hFit : off.toNat + nWords.toNat * 8 ≤ sz.toNat)
    (h : CPI.zeroWords base off nWords s = .ok () s') : MemStackOr s s' (inSpan base sz) := by
  have h1 : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64 := (hv.field_noWrap hFit).2.1
  have h2 : off.toNat + nWords.toNat * 8 < 2 ^ 64 := by have := hv.2; omega
  exact (zeroWords_memStackOr h1 h2 h).weaken fun _ hx => hv.inSpanNat_sub hFit hx

theorem zeroWords_stackSp {base off nWords : UInt64} {s s' : SvmState}
    (h : CPI.zeroWords base off nWords s = .ok () s') : s'.stackSp = s.stackSp := by
  suffices ∀ n : Nat, ∀ (o nw : UInt64) (st st' : SvmState), nw.toNat = n →
      CPI.zeroWords base o nw st = .ok () st' → st'.stackSp = st.stackSp from
    this nWords.toNat off nWords s s' rfl h
  intro n
  induction n with
  | zero =>
    intro o nw st st' hnw hok
    have h0 : nw = 0 := UInt64.toNat_inj.mp hnw
    subst h0; rw [CPI.zeroWords.eq_def] at hok
    simp only [beq_self_eq_true, ↓reduceDIte, Pure.pure, SolanaM.pure] at hok
    cases hok; rfl
  | succ k ih =>
    intro o nw st st' hnw hok
    have hne : (nw == 0) = false := beq_false_of_ne (fun h0 => by subst h0; simp at hnw)
    rw [CPI.zeroWords.eq_def] at hok
    simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hok
    rcases (bind_ok_iff _ _ () st st').mp hok with ⟨u, s1, hst, hrec⟩
    cases u
    have hs1 : s1 = st.writeU64 (base + o) 0 := (storeU64_ok_iff base o 0 () st s1).mp hst
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hsub : (nw - 1).toNat = k := by
      rw [u64_sub_toNat_noWrap (by rw [h1, hnw]; omega), h1, hnw]; omega
    exact (ih (o + 8) (nw - 1) s1 st' hsub hrec).trans (by rw [hs1]; rfl)

theorem zeroWords_stackStep {base off nWords : UInt64} {s s' : SvmState} (cost : Nat)
    (h : CPI.zeroWords base off nWords s = .ok () s') : StackStep s s' cost :=
  StackStep.of_sp_eq cost (zeroWords_stackSp h)

theorem zeroWords_preserves_outside {base off nWords : UInt64} {s s' : SvmState}
    (hNoWrap : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNoWrap : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (h : CPI.zeroWords base off nWords s = .ok () s')
    {x : Ptr} (hx : ¬ inSpanNat (base + off) (nWords.toNat * 8) x) :
    s'.mem x = s.mem x :=
  WritesWithin.zeroWords base off nWords hNoWrap hOffNoWrap s () s' h x hx

/-! ### 4. Self-Tests & Hygiene Audit -/

namespace SelfTests

svm_struct TestDex where
  | magic : u32 @ 0
  | feeBps : u64 @ 8
  | admin : pubkey @ 16

svm_struct TestPool where
  | liquidity : u64 @ 0
  | vaultAuth : pubkey @ 8

svm_struct TestUser where
  | deposited : u64 @ 0
  | owner : pubkey @ 8

private abbrev dexCodec : TypedStructCodec TestDex := svm_codec TestDex
private abbrev poolCodec : TypedStructCodec TestPool := svm_codec TestPool
private abbrev userCodec : TypedStructCodec TestUser := svm_codec TestUser

private def samplePeelHandler (input : Ptr) (sAuth sOwner : Ptr) : SolanaM UInt64 := do
  let (a0, a1, a2, ix, prog) ← Input.parseStrict3 input
  checkSigner a0
  checkWritable a1
  checkOwned a1 prog 40
  checkMagic a1 0xCAFE
  CPI.checkTokenProg a2
  requireKeyEq (AccountView.keyPtr a0) sAuth
  requireKeyNe (AccountView.keyPtr a1) sOwner
  let z ← pubkeyIsZero (AccountView.keyPtr a0)
  SolanaM.require (!z) 10
  let pk ← loadPubkeyAt (AccountView.dataPtr a1) 8
  let tag ← readIxTag ix
  let amt ← readIxU64 ix 1
  let cur ← AccountView.readDataU64 a1 0
  SolanaM.require (tag == 1 && pk != Pubkey.zero) 11
  checkedAdd64 cur amt

private theorem samplePeelHandler_peel_test (input sAuth sOwner : Ptr)
    (s s' : SvmState) (r : UInt64)
    (h : samplePeelHandler input sAuth sOwner s = .ok r s') :
    s' = s ∧ ∃ a0 a1 a2 ix prog,
      Input.parseStrict3 input Err.invalidAccountData s = .ok (a0, a1, a2, ix, prog) s ∧
      readPubkey s (AccountView.keyPtr a0) ≠ Pubkey.zero ∧
      r = s.readU64 (a1 + (ABI.accDataOffset + 0)) + s.readU64 (ByteSlice.ptr ix + 1) := by
  unfold samplePeelHandler at h
  obtain ⟨⟨a0, a1, a2, ix, prog⟩, hp, h⟩ := SvmPeel.bind_pureM_ok h
  dsimp only at h
  svm_peel_ext_all h
  obtain ⟨_, hr, _, hs'⟩ := (checkedAdd64_ok_iff _ _ r s s').mp h
  refine ⟨hs', a0, a1, a2, ix, prog, hp, ?_, hr⟩
  assumption

private def sampleSvmPeelAllHandler (input p : Ptr) : SolanaM Unit := do
  let (_, a0, _, _) ← Input.parseIxOnly input
  checkSigner a0
  checkWritable a0
  checkUninit a0
  checkUninitErr a0 7
  checkOwned a0 p 40
  checkMagic a0 0x1234
  checkOwnedMagic a0 p 40 0x1234
  CPI.checkSystemProg a0
  CPI.checkTokenProg a0
  CPI.checkTokenOr2022Prog a0
  requireKeyEq (AccountView.keyPtr a0) p
  requireKeyNe (AccountView.keyPtr a0) p
  let _ ← pubkeyIsZero (AccountView.keyPtr a0)
  return ()

private theorem sampleSvmPeelAll_test (input p : Ptr) (s s' : SvmState)
    (h : sampleSvmPeelAllHandler input p s = .ok () s') : s' = s := by
  unfold sampleSvmPeelAllHandler at h
  svm_peel_all h
  exact ((pure_ok_iff () () s s').mp h).2

private def sampleExtraPureOpHandler (input : Ptr) : SolanaM Unit := do
  let (_, a0, ix, _) ← Input.parseIxOnly input
  checkUninit a0
  checkUninitErr a0 42
  checkOwnedMagic a0 a0 40 0x1234
  CPI.checkTokenOr2022Prog a0
  let _ ← readIxU8 ix 0
  let _ ← Input.parseStrict1 input
  let _ ← Input.parseStrict2 input
  let _ ← Input.parseStrict4 input
  let _ ← Input.parseStrict5 input
  let _ ← Input.parseStrict6 input
  let _ ← Input.parseStrict7 input
  let _ ← Input.parseStrict8 input
  return ()

private theorem sampleExtraPureOp_peel_test (input : Ptr) (s s' : SvmState)
    (h : sampleExtraPureOpHandler input s = .ok () s') : s' = s := by
  unfold sampleExtraPureOpHandler at h
  svm_peel_ext_all h
  exact ((pure_ok_iff () () s s').mp h).2

private theorem frameCtx3_update_test {d p u other : Ptr} {s0 s1 s2 s3 s4 : SvmState}
    {newFee newLiq q : UInt64} {srcPk : Ptr}
    (f : StructFrame3 dexCodec poolCodec userCodec d p u)
    (hOtherV : SpanValid other 8)
    (hD : spansDisjoint other 8 d dexCodec.size)
    (hP : spansDisjoint other 8 p poolCodec.size)
    (hU : spansDisjoint other 8 u userCodec.size)
    (hSp : StackRoom s0 8)
    (h1 : TestDex.set_feeBps d newFee s0 = .ok () s1)
    (h2 : Math.mulDiv64 newFee newLiq 100 s1 = .ok q s2)
    (h3 : TestPool.set_liquidity p q s2 = .ok () s3)
    (h4 : TestUser.copy_owner u srcPk s3 = .ok () s4)
    (hSrcDisj : spansDisjoint (u + TestUser.ownerOff) 32 srcPk 32)
    (hSrcNW : srcPk.toNat + 32 ≤ 2 ^ 64) :
    FrameCtx3 dexCodec poolCodec userCodec s0 s4 d p u
        { dexCodec.read s0 d with feeBps := newFee }
        { poolCodec.read s0 p with liquidity := q }
        { userCodec.read s0 u with owner := readPubkey s3 srcPk } ∧
      s4.readU64 other = s0.readU64 other ∧
      StackStep s0 s4 8 ∧
      StackRoom s4 0 := by
  have ⟨hr1, hw1⟩ := TestDex.read_after_set_feeBps d newFee s0 s1 f.v1 h1
  have c1 := (FrameCtx3.refl dexCodec poolCodec userCodec s0 d p u).upd1_field f
    (sp := ⟨TestDex.feeBpsOff, 8⟩) (by decide) hr1 hw1
  have hSp1 : s1.stackSp = s0.stackSp := TestDex.set_feeBps_stackSp d newFee s0 s1 h1
  have hStep01 : StackStep s0 s1 0 := StackStep.of_sp_eq 0 hSp1
  have hRoom1 : StackRoom s1 8 := hSp.of_sp_eq hSp1
  have ⟨_, _, _, _, hStep12, hMem12, _, _⟩ :=
    mulDiv64_full_spec newFee newLiq 100 q s1 s2 hRoom1 h2
  have c2 := c1.stackOnly_mem f hMem12
  have ⟨hr3, hw3⟩ := TestPool.read_after_set_liquidity p q s2 s3 f.v2 h3
  have hR2 : TestPool.read s2 p = poolCodec.read s0 p := c2.r2
  rw [hR2] at hr3
  have c3 := c2.upd2_field f (sp := ⟨TestPool.liquidityOff, 8⟩) (by decide) hr3 hw3
  have hSp3 : s3.stackSp = s2.stackSp := TestPool.set_liquidity_stackSp p q s2 s3 h3
  have ⟨hr4, hw4⟩ := TestUser.read_after_copy_owner u srcPk s3 s4 f.v3 hSrcDisj hSrcNW h4
  have hR3 : TestUser.read s3 u = userCodec.read s0 u := c3.r3
  rw [hR3] at hr4
  have c4 := c3.upd3_field f (sp := ⟨TestUser.ownerOff, 32⟩) (by decide) hr4 hw4
  have hSp4 : s4.stackSp = s3.stackSp := pubkeyCopy_stackSp h4
  have hStep04 : StackStep s0 s4 8 :=
    ((hStep01.trans hStep12).trans_sp_eq (hSp4.trans hSp3)).mono (by omega)
  have hRoom4 : StackRoom s4 0 := hStep04.room_after (hSp.mono (by omega))
  have hUnch := c4.preserves_span_outside hOtherV hD hP hU
  have hReadOther : s4.readU64 other = s0.readU64 other := by
    simpa [u64_add_0] using (hUnch.readU64 hOtherV (off := 0) (by decide)).symm
  exact ⟨c4, hReadOther, hStep04, hRoom4⟩

private theorem zeroWords_frame_test {base : Ptr} {s s' : SvmState}
    (hv : SpanValid base TestPool.size)
    (h : CPI.zeroWords base 0 1 s = .ok () s') :
    MemStackOr s s' (inSpan base TestPool.size) ∧ s'.stackSp = s.stackSp :=
  ⟨zeroWords_memStackOr_span hv (by decide) h, zeroWords_stackSp h⟩

/-- Grok Round 7 L1: `svm_peel_ext_all` keeps the `checkExecutable` guard payload. -/
private example (acc : AccountView) (s s' : SvmState)
    (h : (do checkExecutable acc 7; storeU8 acc 0 1 : SolanaM Unit) s = .ok () s') :
    s.readU8 (acc + ABI.accIsExecutableOffset) ≠ 0 := by
  svm_peel_ext_all h
  exact hg

/-- `parse1` peeling keeps its result equation `hp`. -/
private example (input : Ptr) (s s' : SvmState)
    (h : (do let _a ← Input.parse1 input; storeU8 input 0 1 : SolanaM Unit) s = .ok () s') :
    ∃ a, Input.parse1 input s = .ok a s := by
  svm_peel_ext_all h
  exact ⟨_, hp⟩

end SelfTests

#eval Hygiene.auditNamespace "LeanSVM.Verify.PeelFrameAuto."

end LeanSVM.Verify.PeelFrameAuto

namespace LeanSVM.Verify.MathSpecs.StackStep

export LeanSVM.Verify.PeelFrameAuto.StackStep (mono of_sp_eq trans_sp_eq of_pureM)

end LeanSVM.Verify.MathSpecs.StackStep

namespace LeanSVM.Verify.MathSpecs.StackRoom

export LeanSVM.Verify.PeelFrameAuto.StackRoom (of_sp_eq)

end LeanSVM.Verify.MathSpecs.StackRoom

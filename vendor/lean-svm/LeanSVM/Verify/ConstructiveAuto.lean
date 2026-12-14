import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.HandlerAuto
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.Hygiene

/-!
# Constructive Solana execution

Forward rules certify the next state of real SDK actions. Transaction constructors
lift an execution to the Agave account database and use the existing commit frame.
-/

namespace LeanSVM.Verify.ConstructiveAuto

open LeanSVM Input ExecAuto FrameAuto MathSpecs TxForward TxBuilderAuto WireAuto
open WireAuto.CpiBufAuto
open HandlerAuto

private theorem bind_step {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    {s t u : SvmState} {r : α} {q : β} (h : m s = .ok r t) (next : k r t = .ok q u) :
    (m >>= k) s = .ok q u :=
  (bind_ok_iff ..).mpr ⟨r, t, h, next⟩

private theorem readbackAbove {s t : SvmState} {lo : UInt64} (h : ∀ x, lo.toNat ≤ x.toNat → t.mem x = s.mem x) :
    MemBelowBoundOr lo.toNat s t (fun _ => False) :=
  fun x hx => h x (Nat.le_of_not_gt (not_or.mp hx).1)
private theorem readU32_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 4 ≤ 2 ^ 64) : s2.readU32 p = s1.readU32 p :=
  (readbackAbove hEq).readU32_eq_of_disj hpLo hpNW (fun _ _ h => h)
private theorem readU64_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 8 ≤ 2 ^ 64) : s2.readU64 p = s1.readU64 p :=
  (readbackAbove hEq).readU64_eq_of_disj hpLo hpNW (fun _ _ h => h)
private theorem readPubkey_of_eqHi {s1 s2 : SvmState} {lo p : UInt64}
    (hEq : ∀ x : UInt64, lo.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hpLo : lo.toNat ≤ p.toNat) (hpNW : p.toNat + 32 ≤ 2 ^ 64) : readPubkey s2 p = readPubkey s1 p :=
  (readbackAbove hEq).readPubkey_eq_of_disj hpLo hpNW (fun _ _ h => h)
/-! SPL Token v1 PDA-signed transfer liveness. -/
theorem accountHeaderAbove {s t : SvmState} {a : AccountView}
    (h : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x)
    (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 < 2 ^ 64) :
    t.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
    t.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) ∧
    t.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) := by
  have offset (off : UInt64) (fit : off.toNat + 1 ≤ 88) :
      (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have lenOff : ABI.accDataLenOffset.toNat = 80 := rfl
  have len := offset ABI.accDataLenOffset (by decide)
  have signer := offset ABI.accIsSignerOffset (by decide)
  have writable := offset ABI.accIsWritableOffset (by decide)
  exact ⟨readU64_of_eqHi h (by omega) (by omega), h _ (by omega), h _ (by omega)⟩
private theorem offsetNat (base off : UInt64) (n : Nat) (val : off.toNat = n)
    (fit : base.toNat + n < 2 ^ 64) : (base + off).toNat = base.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), val]
private theorem offsetsNat (base a b : UInt64) (m n : Nat) (ha : a.toNat = m) (hb : b.toNat = n)
    (fit : base.toNat + (m + n) < 2 ^ 64) : (base + a + b).toNat = base.toNat + (m + n) := by
  have first := offsetNat base a m ha (by omega)
  rw [offsetNat (base + a) b n hb (by omega), first]
  omega
private theorem inSpanNat_sub_of_le {p q x : Ptr} {width len : Nat}
    (lo : q.toNat ≤ p.toNat) (hi : p.toNat + width ≤ q.toNat + len)
    (h : inSpanNat p width x) : inSpanNat q len x :=
  ⟨Nat.le_trans lo h.1, Nat.lt_of_lt_of_le h.2 hi⟩

private theorem inSpanNat_disjoint_left {p q x : Ptr} {width len : Nat}
    (endBefore : p.toNat + width ≤ q.toNat) (h : inSpanNat q len x) : ¬ inSpanNat p width x :=
  fun hp => Nat.not_lt_of_le (Nat.le_trans endBefore h.1) hp.2

private theorem inSpanNat_disjoint_right {p q x : Ptr} {width len : Nat}
    (endBefore : p.toNat + width ≤ q.toNat) (h : inSpanNat p width x) : ¬ inSpanNat q len x :=
  fun hq => Nat.not_lt_of_le (Nat.le_trans endBefore hq.1) h.2

private def pda3Buffer {α : Type} (src mint dst auth : AccountView) (tag : UInt32)
    (key : Ptr) (bump : UInt8) (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let p ← stackAlloc 104
  storeU64 p 0 src
  storeU64 p 8 mint
  storeU64 p 16 dst
  storeU64 p 24 auth
  let seed := p + 32
  let signers := p + 88
  let _ ← CPI.writePdaSigner3 seed tag key bump
  k p signers
/-- Modular spec for the 104-byte PDA-3 signer-seeds + `accs4` stack buffer written by
  `CPI.tokenTransferCheckedSigned`. -/
theorem writePda3Sbuf_spec
    (s : SvmState) (src mint dst auth : AccountView) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (hSpLo : 104 ≤ s.stackSp.toNat) :
    let sbuf := s.stackSp - 104
    let seedBuf := sbuf + 32
    let seedsArr := sbuf + 40
    let signersArr := sbuf + 88
    ∃ stSbuf : SvmState, (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState),
        k sbuf signersArr stSbuf = .ok r sEnd → pda3Buffer src mint dst auth tagU32 keySeedPtr bump k s = .ok r sEnd) ∧
      stSbuf.slot = s.slot ∧ stSbuf.unixTimestamp = s.unixTimestamp ∧ stSbuf.epoch = s.epoch ∧
      stSbuf.stackSp = sbuf ∧ stSbuf.cpiHandler = s.cpiHandler ∧
      stSbuf.callerProgramId = s.callerProgramId ∧ stSbuf.txDataAllocated = s.txDataAllocated ∧
      stSbuf.readU64 (sbuf + 0) = src ∧ stSbuf.readU64 (sbuf + 8) = mint ∧
      stSbuf.readU64 (sbuf + 16) = dst ∧ stSbuf.readU64 (sbuf + 24) = auth ∧
      stSbuf.readU32 seedBuf = tagU32 ∧ stSbuf.readU8 (seedBuf + 4) = bump ∧
      stSbuf.readU64 (seedsArr + 0) = seedBuf ∧ stSbuf.readU64 (seedsArr + 8) = 4 ∧
      stSbuf.readU64 (seedsArr + 16) = keySeedPtr ∧ stSbuf.readU64 (seedsArr + 24) = 32 ∧
      stSbuf.readU64 (seedsArr + 32) = seedBuf + 4 ∧ stSbuf.readU64 (seedsArr + 40) = 1 ∧
      stSbuf.readU64 (signersArr + 0) = seedsArr ∧ stSbuf.readU64 (signersArr + 8) = 3 ∧
      SymExec.MemBelowSpOr s stSbuf (fun _ => False) := by
  intro sbuf seedBuf seedsArr signersArr
  obtain ⟨t, run⟩ : ∃ t, pda3Buffer src mint dst auth tagU32 keySeedPtr bump
      (fun _ _ => pure ()) s = .ok () t := ⟨_, rfl⟩
  have metadata : t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp ∧ t.epoch = s.epoch ∧
      t.stackSp = sbuf ∧ t.cpiHandler = s.cpiHandler ∧
      t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated := by
    unfold pda3Buffer CPI.writePdaSigner3 at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨slot, stamp, epoch, sp, cpi, cid, alloc⟩ := metadata
  have extend {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (u : SvmState) (hk : k sbuf signersArr t = .ok r u) :
      pda3Buffer src mint dst auth tagU32 keySeedPtr bump k s = .ok r u := by
    unfold pda3Buffer CPI.writePdaSigner3 at run ⊢
    cases run
    exact hk
  unfold pda3Buffer CPI.writePdaSigner3 at run
  have hSpLt := s.stackSp.toNat_lt
  svm_symexec run
  have baseEq : sbuf = p := hp.symm
  have allocMem : s₁.mem = s.mem := by
    rw [hs₁]
    rfl
  simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0] at *
  refine ⟨t, extend, slot, stamp, epoch, sp, cpi, cid, alloc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [baseEq]
    try simp only [seedBuf, seedsArr, signersArr, u64_add_assoc, UInt64.reduceAdd, u64_add_0]
    svm_frame_close
private theorem writeInfosBelowStack (accounts : List AccountView) (p : Ptr) (s0 s t : SvmState)
    (fit : p.toNat + 56 * accounts.length ≤ STACK_MEM_HI.toNat)
    (above : ∀ a ∈ accounts, STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 < 2 ^ 64)
    (same : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x) (run : writeInfosList p accounts s = .ok () t) :
    t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧ t.txDataAllocated = s.txDataAllocated ∧
      decodeCpiInfos t.mem p accounts.length = expectedCpiInfosList s0 p accounts ∧
      memEqOutside t.mem s.mem (inSpanNat p (56 * accounts.length)) := by
  induction accounts generalizing p s t with
  | nil =>
    have h : SvmStep.ok () s = .ok () t := run
    cases h
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    change (CPI.writeAccountInfo p a >>= fun _ => writeInfosList (p + 56) rest) s = _ at run
    obtain ⟨_, u, headRun, tailRun⟩ := (bind_ok_iff ..).mp run
    simp only [List.length_cons, Nat.mul_succ] at fit ⊢
    have limit := STACK_MEM_HI.toNat_lt
    have width : (56 : UInt64).toNat = 56 := rfl
    have next : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    obtain ⟨_, hc, hp, ha, k, l, len, d, o, sg, wr, frame⟩ :=
      writeAccountInfo_ok_spec p a s u (by omega) headRun
    have base := above a (by simp)
    have hdr := accountHeaderAbove same base.1 base.2
    obtain ⟨tc, tp, ta, decoded, tailFrame⟩ := ih (p + 56) u t (by omega)
      (fun b hb => above b (List.mem_cons_of_mem _ hb))
      (fun x hx => (frame x (fun h => by have := h.2; omega)).trans (same x hx)) tailRun
    refine ⟨tc.trans hc, tp.trans hp, ta.trans ha, ?_, ?_⟩
    · rw [decodeCpiInfos, expectedCpiInfosList, decoded]
      have eq (off : UInt64) (hfit : off.toNat + 8 ≤ 56) :
          memReadU64 t.mem (p + off) = u.readU64 (p + off) := by
        have addr : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        rw [memReadU64_eq_readU64]
        exact readU64_eq_of_memEqRange (by omega) fun x hx => tailFrame x fun ⟨lo, _⟩ => by
          have width : (8 : UInt64).toNat = 8 := rfl
          have hi := hx.2
          omega
      have byte (off : UInt64) (hfit : off.toNat < 56) : t.mem (p + off) = u.mem (p + off) := by
        have addr : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        exact tailFrame _ (fun h => by have := h.1; omega)
      have firstWord := eq 0 (by decide)
      rw [u64_add_0] at firstWord
      simp only [expectedCpiInfo, firstWord, eq 8 (by decide), eq 16 (by decide), eq 24 (by decide),
        eq 32 (by decide), byte 48 (by decide), byte 49 (by decide), k, l, len, d, o, sg, wr, hdr.1, hdr.2.1, hdr.2.2]
    · intro x hx
      exact (tailFrame x fun h => hx ⟨by have := h.1; omega, by have := h.2; omega⟩).trans
        (frame x fun h => hx ⟨h.1, by have := h.2; omega⟩)
private def transferCheckedData (p amount : UInt64) (dec : UInt8) : SolanaM Unit := do
  storeU8 p 0 12
  storeU64 p 1 amount
  storeU8 p 9 dec
private def transferCheckedBuffer {α : Type} (tokProg src mint dst auth : AccountView)
    (amount : UInt64) (dec : UInt8) (k : Ptr → Ptr → SolanaM α) : SolanaM α := do
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  transferCheckedData data amount dec
  writeMetasList metas [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  writeInfosList infos [src, mint, dst, auth]
  CPI.writeInstruction buf tokProg.keyPtr metas 4 data 10
  k buf infos
private def SameClockStack (s t : SvmState) : Prop :=
  t.stackSp = s.stackSp ∧ t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp ∧ t.epoch = s.epoch

private theorem SameClockStack.trans {s t u : SvmState} (h : SameClockStack s t) (k : SameClockStack t u) :
    SameClockStack s u :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.trans h.2.2.2⟩

private theorem metaListClock (entries : List (AccountView × UInt8 × UInt8)) (p : Ptr)
    {s t : SvmState} (run : writeMetasList p entries s = .ok () t) : SameClockStack s t := by
  induction entries generalizing p s t with
  | nil => cases run; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same : SameClockStack s u := by cases head; exact ⟨rfl, rfl, rfl, rfl⟩
    exact same.trans (ih (p + 16) tail)

private theorem infoListClock (accounts : List AccountView) (p : Ptr)
    {s t : SvmState} (run : writeInfosList p accounts s = .ok () t) : SameClockStack s t := by
  induction accounts generalizing p s t with
  | nil => cases run; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons acc rest ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same : SameClockStack s u := by cases head; exact ⟨rfl, rfl, rfl, rfl⟩
    exact same.trans (ih (p + 56) tail)

/-- Modular spec for the 344-byte `TransferChecked` CPI stack frame inside `CPI.cpiExecTransferChecked`. -/
theorem writeTransferCheckedBuf_spec
    (st : SvmState) (tokProg src mint dst auth : AccountView) (amount : UInt64) (dec : UInt8)
    (hSpLo : 344 ≤ st.stackSp.toNat) (hSpHi : st.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSrcHi : STACK_MEM_HI.toNat ≤ src.toNat) (hSrcNW : src.toNat + 88 < 2 ^ 64)
    (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat) (hMintNW : mint.toNat + 88 < 2 ^ 64)
    (hDstHi : STACK_MEM_HI.toNat ≤ dst.toNat) (hDstNW : dst.toNat + 88 < 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ auth.toNat) (hAuthNW : auth.toNat + 88 < 2 ^ 64) :
    let buf := st.stackSp - 344
    let metas := buf + 40
    let infos := buf + 104
    let data := buf + 328
    ∃ sPre : SvmState,
      (∀ {α : Type} (k : Ptr → Ptr → SolanaM α) (r : α) (sEnd : SvmState), k buf infos sPre = .ok r sEnd →
        transferCheckedBuffer tokProg src mint dst auth amount dec k st = .ok r sEnd) ∧
      sPre.stackSp = buf ∧ sPre.slot = st.slot ∧
      sPre.unixTimestamp = st.unixTimestamp ∧ sPre.epoch = st.epoch ∧
      sPre.cpiHandler = st.cpiHandler ∧ sPre.callerProgramId = st.callerProgramId ∧ sPre.txDataAllocated =
        st.txDataAllocated ∧
      memReadU64 sPre.mem buf = AccountView.keyPtr tokProg ∧ memReadU64 sPre.mem (buf + 8) = metas ∧
      memReadU64 sPre.mem (buf + 16) = 4 ∧ memReadU64 sPre.mem (buf + 24) = data ∧ memReadU64 sPre.mem (buf + 32)
        = 10 ∧ sPre.mem data = 12 ∧ memReadU64 sPre.mem (data + 1) = amount ∧ sPre.mem (data + 9) = dec ∧
      decodeCpiMetas sPre.mem metas 4 =
        [ { pubkeyPtr := AccountView.keyPtr src,  isWritable := true,  isSigner := false },
          { pubkeyPtr := AccountView.keyPtr mint, isWritable := false, isSigner := false },
          { pubkeyPtr := AccountView.keyPtr dst,  isWritable := true,  isSigner := false },
          { pubkeyPtr := AccountView.keyPtr auth, isWritable := false, isSigner := true  } ] ∧
      decodeCpiInfos sPre.mem infos 4 = expectedCpiInfosList st infos [src, mint, dst, auth] ∧
      (∀ x : UInt64, ¬ inSpanNat buf 344 x → sPre.mem x = st.mem x) := by
  intro buf metas infos data
  have hBuf : buf.toNat = st.stackSp.toNat - 344 := u64_sub_toNat_noWrap hSpLo
  have metaAddr : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have infoAddr : infos.toNat = buf.toNat + 104 := offsetNat buf 104 104 rfl (by omega)
  have dataAddr : data.toNat = buf.toNat + 328 := offsetNat buf 328 328 rfl (by omega)
  have amountAddr := offsetsNat buf 328 1 328 1 rfl rfl (by omega)
  have decimalsAddr := offsetsNat buf 328 9 328 9 rfl rfl (by omega)
  change (data + 1).toNat = _ at amountAddr
  change (data + 9).toNat = _ at decimalsAddr
  have word : (8 : UInt64).toNat = 8 := rfl
  have byte : (1 : UInt64).toNat = 1 := rfl
  let alloc := { st with stackSp := buf }
  obtain ⟨sd, ds⟩ : ∃ sd, transferCheckedData data amount dec alloc = .ok () sd := by
    unfold transferCheckedData
    svm_fwd
  have dataSpec := ds
  unfold transferCheckedData at dataSpec
  svm_symexec dataSpec
  have dataOutside : memEqOutside sd.mem st.mem (inSpanNat data 10) := by
    intro x h
    have outside (p : Ptr) (w : Nat) (lo : data.toNat ≤ p.toNat)
        (hi : p.toNat + w ≤ data.toNat + 10) : ¬ SymExec.WSpan p w x :=
      fun hw => h (inSpanNat_sub_of_le lo hi ((SymExec.WSpan.iff_inSpanNat (by omega)).mp hw))
    rw [halloc₃, SymExec.mem_writeU8_of_not_wspan _ _ (outside _ _ (by omega) (by omega)),
      halloc₂, SymExec.mem_writeU64_of_not_wspan _ _ (outside _ _ (by omega) (by omega)), halloc₁, u64_add_0,
      SymExec.mem_writeU8_of_not_wspan _ _ (outside _ _ (by omega) (by omega))]
  let entries : List (AccountView × UInt8 × UInt8) := [(src, 1, 0), (mint, 0, 0), (dst, 1, 0), (auth, 0, 1)]
  let accounts := [src, mint, dst, auth]
  obtain ⟨sm, ms⟩ : ∃ sm, writeMetasList metas entries sd = .ok () sm := ⟨_, rfl⟩
  have metaFit : metas.toNat + 64 < 2 ^ 64 := by omega
  obtain ⟨_, mc, mi, ma, _, metaRead, metaOutside⟩ := writeMetasList_ok_spec entries metas sd sm metaFit ms
  change memEqOutside sm.mem sd.mem (inSpanNat metas 64) at metaOutside
  obtain ⟨si, is⟩ : ∃ si, writeInfosList infos accounts sm = .ok () si := ⟨_, rfl⟩
  have infoFit : infos.toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨ic, ii, ia, infoRead, infoOutside⟩ :=
    writeInfosBelowStack accounts infos st sm si infoFit (fun a ha => by
        simp only [accounts, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩)
      (fun x hx => (metaOutside x (fun ⟨_, upper⟩ => by omega)).trans (dataOutside x (fun ⟨_, upper⟩ => by omega))) is
  change memEqOutside si.mem sm.mem (inSpanNat infos 224) at infoOutside
  obtain ⟨t, instr⟩ : ∃ t, CPI.writeInstruction buf tokProg.keyPtr metas 4 data 10 si = .ok () t := ⟨_, rfl⟩
  obtain ⟨_, tc, ti, ta, pk, mp, nm, dp, dl, instrOutside⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) instr
  have afterData : ∀ x, inSpanNat data 10 x → t.mem x = sd.mem x := fun x hx =>
    (instrOutside x (inSpanNat_disjoint_left (by omega) hx)).trans
      ((infoOutside x (inSpanNat_disjoint_left (by omega) hx)).trans
        (metaOutside x (inSpanNat_disjoint_left (by omega) hx)))
  have afterMetas : ∀ x, inSpanNat metas 64 x → t.mem x = sm.mem x := fun x hx =>
    (instrOutside x (inSpanNat_disjoint_left (by omega) hx)).trans
      (infoOutside x (inSpanNat_disjoint_right (by omega) hx))
  have sdMeta : sd.cpiHandler = st.cpiHandler ∧ sd.callerProgramId = st.callerProgramId ∧
      sd.txDataAllocated = st.txDataAllocated := by
    rw [halloc₃, halloc₂, halloc₁]
    exact ⟨rfl, rfl, rfl⟩
  have afterD : SameClockStack alloc sd := by
    rw [halloc₃, halloc₂, halloc₁]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have afterIx : SameClockStack si t := by
    cases instr
    exact ⟨rfl, rfl, rfl, rfl⟩
  have bufMeta := afterD.trans ((metaListClock _ _ ms).trans ((infoListClock _ _ is).trans afterIx))
  refine ⟨t, ?_, bufMeta.1, bufMeta.2.1, bufMeta.2.2.1, bufMeta.2.2.2,
    tc.trans (ic.trans (mc.trans sdMeta.1)), ti.trans (ii.trans (mi.trans sdMeta.2.1)),
    ta.trans (ia.trans (ma.trans sdMeta.2.2)), pk, mp, nm, dp, dl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α k r u hk
    unfold transferCheckedBuffer
    exact bind_step (show stackAlloc 344 st = .ok buf alloc from rfl)
      (bind_step ds (bind_step ms (bind_step is (bind_step instr hk))))
  · have addressNe : data ≠ data + 9 := fun e => by
      have := congrArg UInt64.toNat e
      omega
    rw [afterData _ ⟨Nat.le_refl _, by omega⟩, halloc₃, mem_writeU8_ne _ _ _ _ addressNe, halloc₂,
      mem_writeU64_outside_span _ _ _ _ (by omega) (fun ⟨lo, _⟩ => by omega), halloc₁, u64_add_0]
    exact mem_writeU8_same _ _ _
  · rw [memReadU64_eq_readU64]
    have read := readU64_eq_of_memEqRange (s1 := t) (s2 := sd) (a := data + 1)
      (by omega) (fun x ⟨lo, hi⟩ => afterData x ⟨by omega, by omega⟩)
    rw [read]
    svm_frame_close
  · rw [afterData _ ⟨by omega, by omega⟩]
    change sd.readU8 (data + 9) = dec
    svm_frame_close
  · exact (decodeCpiMetas_congr metas 4 (by omega) afterMetas).trans metaRead
  · rw [decodeCpiInfos_congr infos 4 (by omega) (fun x hx =>
      instrOutside x (inSpanNat_disjoint_left (by omega) hx))]
    exact infoRead
  · intro x hx
    have fit (base : Ptr) (width : Nat) (lo : buf.toNat ≤ base.toNat)
        (hi : base.toNat + width ≤ buf.toNat + 344) : ¬ inSpanNat base width x :=
      fun h => hx (inSpanNat_sub_of_le lo hi h)
    rw [instrOutside x (fit _ _ (by omega) (by omega)), infoOutside x (fit _ _ (by omega) (by omega)),
      metaOutside x (fit _ _ (by omega) (by omega)), dataOutside x (fit _ _ (by omega) (by omega))]
/-- Prove `cpiSignedBySeeds` for a 3-seed PDA buffer written by `writePda3Sbuf_spec`. -/
theorem pda3_signedBySeeds_ok
    (s stSbuf sPre : SvmState) (seed : Ptr) (authority : AccountView) (tagU32 : UInt32) (bump : UInt8) (sbuf : Ptr)
    (hCallerL : s.callerProgramId.length = 32) (hCidPre : sPre.callerProgramId = s.callerProgramId)
    (hSbufLo : 0 < sbuf.toNat) (hSbufHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (hSeedHi : STACK_MEM_HI.toNat ≤ seed.toNat) (hSeedNW : seed.toNat + 32 ≤ 2 ^ 64)
    (hAuthHi : STACK_MEM_HI.toNat ≤ authority.toNat) (hAuthNW : authority.toNat + 88 < 2 ^ 64)
    (hPreSbuf : ∀ x : UInt64, inSpanNat sbuf 104 x → sPre.mem x = stSbuf.mem x)
    (hPreAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sPre.mem x = s.mem x)
    (hSbufTag : stSbuf.readU32 (sbuf + 32) = tagU32) (hSbufBump : stSbuf.mem (sbuf + 32 + 4) = bump)
    (hSbufSeed0 : stSbuf.readU64 (sbuf + 40 + 0) = sbuf + 32) (hSbufSeed1 : stSbuf.readU64 (sbuf + 40 + 8) = 4)
    (hSbufSeed2 : stSbuf.readU64 (sbuf + 40 + 16) = seed) (hSbufSeed3 : stSbuf.readU64 (sbuf + 40 +
      24) = 32)
    (hSbufSeed4 : stSbuf.readU64 (sbuf + 40 + 32) = sbuf + 32 + 4) (hSbufSeed5 : stSbuf.readU64 (sbuf + 40 + 40) = 1)
    (hSbufSig0 : stSbuf.readU64 (sbuf + 88 + 0) = sbuf + 40) (hSbufSig1 : stSbuf.readU64 (sbuf + 88 + 8) = 3)
    (hPda : pdaDerive (pda3SeedsBytes tagU32 (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s authority))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s authority)) :
    cpiSignedBySeeds sPre.mem sPre.callerProgramId (AccountView.keyPtr authority) (sbuf + 88) 1 = true := by
  have hStackHiN : STACK_MEM_HI.toNat = 0x300000000 := by decide
  let seedBuf := sbuf + 32
  let seedsArr := sbuf + 40
  let signersArr := sbuf + 88
  have hSeedN  : seedBuf.toNat = sbuf.toNat + 32 := offsetNat sbuf 32 32 rfl (by omega)
  have hSeed4N : (seedBuf + 4).toNat = sbuf.toNat + 36 := offsetsNat sbuf 32 4 32 4 rfl rfl (by omega)
  have hSeedsN : seedsArr.toNat = sbuf.toNat + 40 := offsetNat sbuf 40 40 rfl (by omega)
  have hSigN   : signersArr.toNat = sbuf.toNat + 88 := offsetNat sbuf 88 88 rfl (by omega)
  have hSig8N  : (signersArr + 8).toNat = sbuf.toNat + 96 := offsetsNat sbuf 88 8 88 8 rfl rfl (by omega)
  have hSa8N   : (seedsArr + 8).toNat = sbuf.toNat + 48 := offsetsNat sbuf 40 8 40 8 rfl rfl (by omega)
  have hSa16N  : (seedsArr + 16).toNat = sbuf.toNat + 56 := offsetsNat sbuf 40 16 40 16 rfl rfl (by omega)
  have hSa24N  : (seedsArr + 24).toNat = sbuf.toNat + 64 := offsetsNat sbuf 40 24 40 24 rfl rfl (by omega)
  have hSa32N  : (seedsArr + 32).toNat = sbuf.toNat + 72 := offsetsNat sbuf 40 32 40 32 rfl rfl (by omega)
  have hSa40N  : (seedsArr + 40).toNat = sbuf.toNat + 80 := offsetsNat sbuf 40 40 40 40 rfl rfl (by omega)
  have hRead : ∀ p : UInt64, sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 104 →
      memReadU64 sPre.mem p = stSbuf.readU64 p := fun p h1 h2 => by
    rw [memReadU64_eq_readU64]
    have width : (8 : UInt64).toNat = 8 := rfl
    exact readU64_eq_of_memEqRange (by omega) (fun x ⟨lo, hi⟩ => hPreSbuf x ⟨by omega, by omega⟩)
  have hNe0 (p : UInt64) (hp : 0 < p.toNat) : p ≠ 0 := by
    rintro rfl
    exact (Nat.lt_irrefl 0) hp
  have hSignersNe0 := hNe0 signersArr (by omega)
  have hSeedsNe0 := hNe0 seedsArr (by omega)
  have hSeedBufNe0 := hNe0 seedBuf (by omega)
  have hSeedBuf4Ne0 := hNe0 (seedBuf + 4) (by omega)
  have hKeyNe0 := hNe0 seed (by omega)
  unfold cpiSignedBySeeds
  have hG1 : ((1 : UInt64) == 0 || (1 : UInt64) > MAX_CPI_SIGNERS || signersArr == 0) = false := by
    simp [beq_eq_false_iff_ne.mpr hSignersNe0, show ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) by decide]
  rw [hG1, show (1 : UInt64).toNat = 1 from rfl]; unfold cpiSignedBySeedsLoop
  have hS0 : memReadU64 sPre.mem signersArr = seedsArr := by
    simpa [u64_add_0] using (hRead signersArr (by omega) (by omega)).trans (by rw [← u64_add_0 signersArr]; exact
      hSbufSig0)
  rw [hS0, (hRead (signersArr + 8) (by omega) (by omega)).trans hSbufSig1, hCidPre]
  have hG2 : ((3 : UInt64) > MAX_PDA_SEEDS || ((3 : UInt64) != 0 && seedsArr == 0) || s.callerProgramId.length != 32)
    = false := by
    simp [beq_eq_false_iff_ne.mpr hSeedsNe0, hCallerL, show ¬ ((3 : UInt64) > MAX_PDA_SEEDS) by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, hG2, show (3 : UInt64).toNat = 3 from rfl]
  have hDecGroup : decodeSignerSeedGroup sPre.mem seedsArr 3 =
      some (pda3SeedsBytes tagU32 (readPubkey s seed) bump) := by
    unfold decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup
    have hE1 : memReadU64 sPre.mem (seedsArr + 8) = 4 := (hRead (seedsArr + 8) (by omega) (by omega)).trans hSbufSeed1
    have hE2 : memReadU64 sPre.mem (seedsArr + 16) = seed := (hRead (seedsArr + 16) (by omega) (by
      omega)).trans hSbufSeed2
    have hE3 : memReadU64 sPre.mem (seedsArr + 24) = 32 := (hRead (seedsArr + 24) (by omega) (by omega)).trans
      hSbufSeed3
    have hE4 : memReadU64 sPre.mem (seedsArr + 32) = seedBuf + 4 := (hRead (seedsArr + 32) (by omega) (by
      omega)).trans hSbufSeed4
    have hE5 : memReadU64 sPre.mem (seedsArr + 40) = 1 := (hRead (seedsArr + 40) (by omega) (by omega)).trans hSbufSeed5
    have seedPtr : memReadU64 sPre.mem seedsArr = seedBuf :=
      (hRead seedsArr (by omega) (by omega)).trans (by simpa only [u64_add_0] using hSbufSeed0)
    rw [show seedsArr + 16 + 16 = seedsArr + 32 from u64_add_assoc _ _ _,
      show seedsArr + 16 + 8 = seedsArr + 24 from u64_add_assoc _ _ _,
      show seedsArr + 32 + 8 = seedsArr + 40 from u64_add_assoc _ _ _, seedPtr, hE1, hE2, hE3, hE4, hE5]
    have g1 : ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && seedBuf == 0)) = false := by simp
      [beq_eq_false_iff_ne.mpr hSeedBufNe0, show ¬ ((4 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g2 : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && seed == 0)) = false := by
      simp [beq_eq_false_iff_ne.mpr hKeyNe0, show ¬ ((32 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    have g3 : ((1 : UInt64) > MAX_PDA_SEED_LEN || ((1 : UInt64) != 0 && seedBuf + 4 == 0)) = false := by simp
      [beq_eq_false_iff_ne.mpr hSeedBuf4Ne0, show ¬ ((1 : UInt64) > MAX_PDA_SEED_LEN) by decide]
    simp only [g1, g2, g3, Bool.false_eq_true, ↓reduceIte, show (4 : UInt64).toNat = 4 from rfl, show (32 :
      UInt64).toNat = 32 from rfl, show (1 : UInt64).toNat = 1 from rfl]
    have hb0 : memReadBytes sPre.mem seedBuf 4 = u32ToLeBytes tagU32 := by
      have width : (4 : UInt64).toNat = 4 := rfl
      rw [memReadBytes_4_eq_u32ToLeBytes, memReadU32_eq_readU32,
        readU32_eq_of_memEqRange (s2 := stSbuf) (by omega) (fun x ⟨lo, hi⟩ =>
          hPreSbuf x ⟨by omega, by omega⟩), hSbufTag]
    have hb1 : memReadBytes sPre.mem (seed) 32 = pubkeyToBytes (readPubkey s seed) := by
      rw [memReadBytes_32_eq_pubkeyToBytes, readPubkey_of_eqHi hPreAcc (by omega) (by omega)]
    have hb2 : memReadBytes sPre.mem (seedBuf + 4) 1 = [bump] := by
      unfold memReadBytes memReadBytes; rw [hPreSbuf (seedBuf + 4) ⟨by omega, by omega⟩, hSbufBump]
    rw [hb0, hb1, hb2]; simp [pda3SeedsBytes, List.append_assoc]
  rw [hDecGroup]
  have hvk := keyPtr_toNat_of_lt (a := authority) (by omega)
  have hVk : memReadBytes sPre.mem (AccountView.keyPtr authority) 32 = pubkeyToBytes (accKey s authority) := by
    rw [memReadBytes_32_eq_pubkeyToBytes, readPubkey_of_eqHi hPreAcc (by omega) (by omega)]
    rfl
  have hOff : LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes (accKey s authority)) = true :=
    (concreteIsOffCurvePda_iff_isOffCurveBytes (accKey s authority)).mp hPdaOffCurve
  have hHash : Sha256.hash (pda3SeedsBytes tagU32 (readPubkey s seed) bump ++ (s.callerProgramId ++ pdaMarkerBytes)) =
      pubkeyToBytes (accKey s authority) := by
    simpa [pdaDerive, List.append_assoc] using hPda
  rw [hVk, ← hPda]; simp [pdaDerive, hHash, hOff]
private def transferCheckedBody (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source ← loadU64 accs4Ptr 0
  let mint ← loadU64 accs4Ptr 8
  let dest ← loadU64 accs4Ptr 16
  let auth ← loadU64 accs4Ptr 24
  transferCheckedBuffer tokProg source mint dest auth amount decimals fun buf infos => do
    let rc ← sysInvokeSignedC buf infos 4 signersPtr (if signersPtr == 0 then 0 else 1)
    SolanaM.require (rc == 0) rc
open Lean Elab Tactic in
local elab "unfoldTransferChecked" : tactic => do
  let name := mkPrivateNameCore `LeanSVM.CPI `LeanSVM.CPI.cpiExecTransferChecked
  evalTactic (← `(tactic| unfold $(mkIdent name):ident))
theorem tokenTransferCheckedSigned_eq_body
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8)
    (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst auth amt dec tag seed bump =
      pda3Buffer src mint dst auth tag seed bump
        (fun sbuf signers => transferCheckedBody tokProg sbuf amt dec signers) := by
  unfold CPI.tokenTransferCheckedSigned
  unfoldTransferChecked
  simp only [pda3Buffer, CPI.writePdaSigner3, transferCheckedBody, transferCheckedBuffer,
    transferCheckedData, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

private def accountBuffer {α : Type} (src mint dst auth : AccountView) (k : Ptr → SolanaM α) :
    SolanaM α := do
  let p ← stackAlloc 32
  storeU64 p 0 src
  storeU64 p 8 mint
  storeU64 p 16 dst
  storeU64 p 24 auth
  k p

private theorem tokenTransferChecked_eq_body
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) :
    CPI.tokenTransferChecked tokProg src mint dst auth amt dec =
      accountBuffer src mint dst auth (fun p => transferCheckedBody tokProg p amt dec 0) := by
  unfold CPI.tokenTransferChecked
  unfoldTransferChecked
  simp only [accountBuffer, transferCheckedBody, transferCheckedBuffer, transferCheckedData,
    writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]

theorem decodedDataLen (mem : UInt64 → UInt8) (p : Ptr) (n : Nat)
    {info : CpiAccountInfo} (member : info ∈ decodeCpiInfos mem p n) :
    memReadU64 mem (info.infoPtr + 16) = info.dataLen := by
  induction n generalizing p with
  | zero => cases member
  | succ n ih =>
    rw [decodeCpiInfos, List.mem_cons] at member
    exact member.elim (fun h => h ▸ rfl) (ih (p + 56))
theorem cpiNoGrowth (mem next : UInt64 → UInt8) (inv : CpiInvocation) (infos : List CpiAccountInfo)
    (sizes : ∀ info ∈ infos, memReadU64 next (info.infoPtr + 16) = info.dataLen) :
    cpiTotalDataIncrease mem next inv infos = 0 := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    simp [cpiTotalDataIncrease, sizes info List.mem_cons_self,
      ih (fun i hi => sizes i (List.mem_cons_of_mem _ hi)), UInt64.lt_irrefl]

/-- The two balance words written by a distinct-account, non-native SPL Token transfer. -/
def transferBalanceWrites (src dst : AccountView) (x : Ptr) : Prop :=
  inSpan (src.dataPtr + 64) 8 x ∨ inSpan (dst.dataPtr + 64) 8 x

/-- Input facts for the classic SPL Token owner-authorized transfer path. Equal account keys
    among the supplied views identify the same serialized account, including authority aliases. -/
structure TransferInputs (s : SvmState) (token src mint dst auth : AccountView)
    (amount : UInt64) (decimals : UInt8) : Prop where
  handler : s.cpiHandler = defaultCpiHandler
  budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  tokenSpan : inAccMem token 88
  sourceSpan : inAccMem src 253
  mintSpan : inAccMem mint 170
  destSpan : inAccMem dst 253
  authoritySpan : inAccMem auth 88
  tokenKey : accKey s token = splTokenProgId
  sourceOwner : accOwner s src = splTokenProgId
  mintOwner : accOwner s mint = splTokenProgId
  destOwner : accOwner s dst = splTokenProgId
  sourceSize : s.readU64 (src + ABI.accDataLenOffset) = 165
  mintSize : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSize : s.readU64 (dst + ABI.accDataLenOffset) = 165
  sourceWritable : s.mem (src + ABI.accIsWritableOffset) ≠ 0
  destWritable : s.mem (dst + ABI.accIsWritableOffset) ≠ 0
  mintInitialized : s.mem (mint.dataPtr + 45) = 1
  mintDecimals : s.mem (mint.dataPtr + 44) = decimals
  sourceInitialized : s.mem (src.dataPtr + 108) = 1
  destInitialized : s.mem (dst.dataPtr + 108) = 1
  sourceMint : readPubkey s src.dataPtr = accKey s mint
  destMint : readPubkey s dst.dataPtr = accKey s mint
  sourceNonNative : s.readU32 (src.dataPtr + 109) = 0
  destNonNative : s.readU32 (dst.dataPtr + 109) = 0
  sourceAuthority : readPubkey s (src.dataPtr + 32) = accKey s auth
  distinct : accKey s src ≠ accKey s dst
  canonical : ∀ a ∈ [src, mint, dst, auth], ∀ b ∈ [src, mint, dst, auth],
    accKey s a = accKey s b → a = b
  balanceDisjoint : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8
  debit : amount.toNat ≤ (splBalance s src).toNat
  credit : (splBalance s dst).toNat + amount.toNat < 2 ^ 64

/-- Input facts for a PDA-signed classic SPL Token transfer without a global canonical-key
    requirement on the four `AccountInfo` slots. The `src` and `mint` keys stay distinct, an
    `auth` alias is legal only as the very same view, and the `src`/`dst` slots stay disjoint
    from the whole `mint` slot, so no legal-alias shape can corrupt a neighbour slot. -/
structure TransferInputsGeneral (s : SvmState) (token src mint dst auth : AccountView)
    (amount : UInt64) (decimals : UInt8) : Prop where
  handler : s.cpiHandler = defaultCpiHandler
  budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC
  tokenSpan : inAccMem token 88
  sourceSpan : inAccMem src 253
  mintSpan : inAccMem mint 170
  destSpan : inAccMem dst 253
  authoritySpan : inAccMem auth 88
  tokenKey : accKey s token = splTokenProgId
  sourceOwner : accOwner s src = splTokenProgId
  mintOwner : accOwner s mint = splTokenProgId
  destOwner : accOwner s dst = splTokenProgId
  sourceSize : s.readU64 (src + ABI.accDataLenOffset) = 165
  mintSize : s.readU64 (mint + ABI.accDataLenOffset) = 82
  destSize : s.readU64 (dst + ABI.accDataLenOffset) = 165
  sourceWritable : s.mem (src + ABI.accIsWritableOffset) ≠ 0
  destWritable : s.mem (dst + ABI.accIsWritableOffset) ≠ 0
  mintInitialized : s.mem (mint.dataPtr + 45) = 1
  mintDecimals : s.mem (mint.dataPtr + 44) = decimals
  sourceInitialized : s.mem (src.dataPtr + 108) = 1
  destInitialized : s.mem (dst.dataPtr + 108) = 1
  sourceMint : readPubkey s src.dataPtr = accKey s mint
  destMint : readPubkey s dst.dataPtr = accKey s mint
  sourceNonNative : s.readU32 (src.dataPtr + 109) = 0
  destNonNative : s.readU32 (dst.dataPtr + 109) = 0
  sourceAuthority : readPubkey s (src.dataPtr + 32) = accKey s auth
  distinct : accKey s src ≠ accKey s dst
  mintDistinct : accKey s mint ≠ accKey s dst
  srcMintDistinct : accKey s src ≠ accKey s mint
  authCanonical : (accKey s auth = accKey s src → auth = src) ∧
    (accKey s auth = accKey s dst → auth = dst) ∧ (accKey s auth = accKey s mint → auth = mint)
  balanceDisjoint : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8
  srcMintDisjoint : spansDisjoint src 253 mint 170
  dstMintDisjoint : spansDisjoint dst 253 mint 170
  debit : amount.toNat ≤ (splBalance s src).toNat
  credit : (splBalance s dst).toNat + amount.toNat < 2 ^ 64

/-- Lift canonical `TransferInputs` to `TransferInputsGeneral`. The key-separation fields follow
    from `canonical` plus the 165 vs 82 data lengths. The cross-slot disjointness against `mint`
    is an extra premise, because `canonical` never forbade two distinct keys in overlapping
    slots. -/
theorem TransferInputs.toGeneral {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (input : TransferInputs s token src mint dst auth amount decimals)
    (hSrcMintDisj : spansDisjoint src 253 mint 170)
    (hDstMintDisj : spansDisjoint dst 253 mint 170) :
    TransferInputsGeneral s token src mint dst auth amount decimals := by
  refine {
    handler := input.handler
    budget := input.budget
    tokenSpan := input.tokenSpan
    sourceSpan := input.sourceSpan
    mintSpan := input.mintSpan
    destSpan := input.destSpan
    authoritySpan := input.authoritySpan
    tokenKey := input.tokenKey
    sourceOwner := input.sourceOwner
    mintOwner := input.mintOwner
    destOwner := input.destOwner
    sourceSize := input.sourceSize
    mintSize := input.mintSize
    destSize := input.destSize
    sourceWritable := input.sourceWritable
    destWritable := input.destWritable
    mintInitialized := input.mintInitialized
    mintDecimals := input.mintDecimals
    sourceInitialized := input.sourceInitialized
    destInitialized := input.destInitialized
    sourceMint := input.sourceMint
    destMint := input.destMint
    sourceNonNative := input.sourceNonNative
    destNonNative := input.destNonNative
    sourceAuthority := input.sourceAuthority
    distinct := input.distinct
    balanceDisjoint := input.balanceDisjoint
    srcMintDisjoint := hSrcMintDisj
    dstMintDisjoint := hDstMintDisj
    debit := input.debit
    credit := input.credit
    mintDistinct := ?_
    srcMintDistinct := ?_
    authCanonical := ?_
  }
  · intro hEq
    have hViewEq := input.canonical mint (by simp) dst (by simp) hEq
    have hSizes := input.mintSize
    rw [hViewEq, input.destSize] at hSizes
    contradiction
  · intro hEq
    have hViewEq := input.canonical src (by simp) mint (by simp) hEq
    have hSizes := input.sourceSize
    rw [hViewEq, input.mintSize] at hSizes
    contradiction
  · exact ⟨fun h => input.canonical auth (by simp) src (by simp) h,
      fun h => input.canonical auth (by simp) dst (by simp) h,
      fun h => input.canonical auth (by simp) mint (by simp) h⟩

private theorem nonzeroPtr {p : Ptr} (h : 0 < p.toNat) : p ≠ 0 := by
  rintro rfl
  exact Nat.lt_irrefl 0 h

private theorem findPrivilege (mem : Ptr → UInt8) (key : Ptr) (infos : List CpiAccountInfo)
    (test : CpiAccountInfo → Bool)
    (present : ∃ info ∈ infos, info.keyPtr = key)
    (allowed : ∀ info ∈ infos, memEq32 mem info.keyPtr key = true → test info = true) :
    ((infos.find? fun info => memEq32 mem info.keyPtr key).map test).getD false = true := by
  induction infos with
  | nil => simp at present
  | cons info rest ih =>
    cases h : memEq32 mem info.keyPtr key with
    | true =>
      rw [List.find?_cons, h]
      exact allowed info List.mem_cons_self h
    | false =>
      rw [List.find?_cons, h]
      apply ih
      · obtain ⟨other, member, eq⟩ := present
        rcases List.mem_cons.mp member with rfl | tail
        · rw [eq, memEq32_self] at h
          contradiction
        · exact ⟨other, tail, eq⟩
      · exact fun other member => allowed other (List.mem_cons_of_mem _ member)

private theorem cpiSignedBySeedsLoop_congr_key {mem : Ptr → UInt8}
    {callerProgramId : List UInt8} {key1 key2 signersPtr : Ptr}
    (hKey : memReadBytes mem key1 32 = memReadBytes mem key2 32) :
    ∀ n,
      cpiSignedBySeedsLoop mem callerProgramId key1 signersPtr n =
        cpiSignedBySeedsLoop mem callerProgramId key2 signersPtr n
  | 0 => rfl
  | n + 1 => by
    simp [cpiSignedBySeedsLoop, hKey, cpiSignedBySeedsLoop_congr_key hKey n]

private theorem cpiSignedBySeeds_congr_key {mem : Ptr → UInt8} {callerProgramId : List UInt8}
    {key1 key2 signersPtr seedsLen : Ptr} (hKey : memEq32 mem key1 key2 = true) :
    cpiSignedBySeeds mem callerProgramId key1 signersPtr seedsLen =
      cpiSignedBySeeds mem callerProgramId key2 signersPtr seedsLen := by
  have hPub : memReadPubkey mem key1 = memReadPubkey mem key2 :=
    (memEq32_iff_memReadPubkey mem key1 key2).mp hKey
  have hBytes : memReadBytes mem key1 32 = memReadBytes mem key2 32 := by
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, hPub]
  unfold cpiSignedBySeeds
  split
  · rfl
  · simp [cpiSignedBySeedsLoop_congr_key hBytes]

theorem balanceWriteAllowed {s : SvmState} {inv : CpiInvocation} {proposed : Ptr → UInt8}
    {i : CpiAccountInfo} {idx : Nat} {x : Ptr}
    (member : i ∈ inv.infos) (wr : cpiCalleeIsWritable s.mem inv idx i = true)
    (own : memEq32 s.mem i.ownerPtr inv.progKeyPtr = true) (size : i.dataLen = 165)
    (addr : (i.dataPtr + 64).toNat = i.dataPtr.toNat + 64) (within : inSpan (i.dataPtr + 64) 8 x) :
    cpiAddrWritable s.mem proposed inv x = true := by
  have lower := within.1
  have upper := within.2
  have width : (8 : UInt64).toNat = 8 := rfl
  apply cpiAddrWritable_of_owned_data _ _ _ _ _ member (cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ wr) own
  · rw [size]; decide
  · rw [size, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by omega)]
    change x.toNat - i.dataPtr.toNat < 165
    omega

private theorem readBalanceOfMemory {t : SvmState} {proposed : Ptr → UInt8}
    {a : AccountView} {v : UInt64} (frame : ∀ x, t.mem x = proposed x)
    (fit : (a.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (read : memReadU64 proposed (a.dataPtr + 64) = v) : splBalance t a = v := by
  change t.readU64 (a.dataPtr + 64) = v
  exact (readU64_eq_of_memEqRange (s2 := { t with mem := proposed }) fit (fun x _ => frame x)).trans read

private theorem transferInvoke {s st : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8} {signers : Ptr}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom st 345)
    (prior : MemStackOr s st (fun _ => False))
    (hc : st.cpiHandler = s.cpiHandler) (budget : st.txDataAllocated = s.txDataAllocated)
    (sign : ∀ (pre : SvmState),
      (∀ x, ¬ inSpanNat (st.stackSp - 344) 344 x → pre.mem x = st.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x) →
      pre.callerProgramId = st.callerProgramId →
      (s.mem (auth + ABI.accIsSignerOffset) != 0 ||
        cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers
          (if signers == 0 then 0 else 1)) = true) :
    TxExecution (transferBalanceWrites src dst)
      (transferCheckedBuffer token src mint dst auth amount dec fun b infos => do
        let rc ← sysInvokeSignedC b infos 4 signers (if signers == 0 then 0 else 1)
        SolanaM.require (rc == 0) rc) st (fun _ t =>
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount) := by
  let buf := st.stackSp - 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have lo := room.1
  have hi := room.2
  have natBuf : buf.toNat = st.stackSp.toNat - 344 := by
    exact u64_sub_toNat_noWrap (by
      change 344 ≤ st.stackSp.toNat
      omega)
  have bufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  have metaN : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have infoN : infos.toNat = buf.toNat + 104 := offsetNat buf 104 104 rfl (by omega)
  have sourceH := input.sourceSpan
  have mintH := input.mintSpan
  have destH := input.destSpan
  have authH := input.authoritySpan
  have hdr : ∀ a ∈ [src, mint, dst, auth], inAccMem a 88 := by
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact sourceH.mono (by decide)
    · exact mintH.mono (by decide)
    · exact destH.mono (by decide)
    · exact authH
  obtain ⟨pre, runBuf, stackPre, slotPre, timePre, epochPre, handPre, pidPre, usagePre,
      ixKey, ixMetas, ixCount, ixData, ixLen, opcode, amt, decimals, metaList, infoList, bufFrame⟩ :=
    writeTransferCheckedBuf_spec st token src mint dst auth amount dec (by omega) hi
      sourceH.1
      (by
        have h := sourceH.2
        omega)
      mintH.1
      (by
        have h := mintH.2
        omega)
      destH.1
      (by
        have h := destH.2
        omega)
      authH.1 authH.2
  have above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x := fun x hx =>
    (bufFrame x fun h => by
      have upper : x.toNat < buf.toNat + 344 := h.2
      omega).trans
      (prior x fun h => h.elim (Nat.not_lt.mpr hx) id)
  let count : UInt64 := if signers == 0 then 0 else 1
  let inv := decodeCpiInvocation pre.mem buf infos 4 signers count pre.callerProgramId pre.txDataAllocated
  have invKey : inv.progKeyPtr = token.keyPtr := ixKey
  have invData : inv.dataPtr = data := ixData
  have invLen : inv.dataLen = 10 := ixLen
  have invMetas : inv.metasPtr = metas := ixMetas
  have invCount : inv.metasLen = 4 := ixCount
  have actualMetas : decodeCpiMetas pre.mem inv.metasPtr inv.metasLen.toNat =
      [⟨src.keyPtr, true, false⟩, ⟨mint.keyPtr, false, false⟩,
        ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩] := by
    rw [invMetas, invCount]
    exact metaList
  have sameHdr (a : AccountView) (h : inAccMem a 88) :
      st.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
      st.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) ∧
      st.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) :=
    accountHeaderAbove (fun x hx => prior x (fun h => h.elim (Nat.not_lt.mpr hx) id)) h.1 h.2
  have sameInfo (p a : Ptr) (h : inAccMem a 88) : expectedCpiInfo st p a = expectedCpiInfo s p a := by
    obtain ⟨len, sig, wr⟩ := sameHdr a h
    simp only [expectedCpiInfo, len, sig, wr]
  let si := expectedCpiInfo s infos src
  let mi := expectedCpiInfo s (infos + 56) mint
  let di := expectedCpiInfo s (infos + 112) dst
  let ai := expectedCpiInfo s (infos + 168) auth
  have siSize : si.dataLen = 165 := input.sourceSize
  have miSize : mi.dataLen = 82 := input.mintSize
  have diSize : di.dataLen = 165 := input.destSize
  have sw : si.isWritable = true := bne_iff_ne.mpr input.sourceWritable
  have dw : di.isWritable = true := bne_iff_ne.mpr input.destWritable
  have actualInfos : inv.infos = [si, mi, di, ai] := by
    change decodeCpiInfos pre.mem infos 4 = _
    rw [infoList]
    change [expectedCpiInfo st infos src, expectedCpiInfo st (infos + 56) mint,
      expectedCpiInfo st (infos + 56 + 56) dst, expectedCpiInfo st (infos + 56 + 56 + 56) auth] = _
    simp only [sameInfo _ _ (sourceH.mono (by decide : 88 ≤ 253)),
      sameInfo _ _ (mintH.mono (by decide : 88 ≤ 170)), sameInfo _ _ (destH.mono (by decide : 88 ≤ 253)),
      sameInfo _ _ authH, si, mi, di, ai, u64_add_assoc, UInt64.reduceAdd]
  have pk (p : Ptr) (h : inAccMem p 32) : readPubkey pre p = readPubkey s p :=
    readPubkey_of_eqHi above h.1 h.noWrap
  have sameKey (a : AccountView) (h : inAccMem a 88) : readPubkey pre a.keyPtr = accKey s a :=
    pk _ (inAccMem_hdr_key h)
  have keyEq (a b : AccountView) (ha : inAccMem a 88) (hb : inAccMem b 88) :
      memEq32 pre.mem a.keyPtr b.keyPtr = true ↔ accKey s a = accKey s b := by
    rw [memEq32_iff_readPubkey, sameKey a ha, sameKey b hb]
  have srcDst : memEq32 pre.mem src.keyPtr dst.keyPtr = false :=
    Bool.eq_false_iff.mpr fun e => input.distinct ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp e)
  have mintDst : memEq32 pre.mem mint.keyPtr dst.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have eq := input.canonical mint (by simp) dst (by simp)
      ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp h)
    have size := input.mintSize
    rw [eq, input.destSize] at size
    contradiction
  have authOk := sign pre bufFrame above pidPre
  have metaPtr : metas ≠ 0 := nonzeroPtr (by omega)
  have noMeta : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    simp [invCount, invMetas, metaPtr]
  have w0 : cpiCalleeIsWritable pre.mem inv 0 si = true := by
    unfold cpiCalleeIsWritable
    simp only [sw, Bool.not_true, Bool.false_or, noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas]
    exact memEq32_self ..
  have w2 : cpiCalleeIsWritable pre.mem inv 2 di = true := by
    unfold cpiCalleeIsWritable
    simp only [dw, Bool.not_true, Bool.false_or, noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas]
    exact memEq32_self ..
  have s3 : cpiCalleeIsSigner pre.mem inv 3 ai = true := by
    unfold cpiCalleeIsSigner
    simp only [noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ai, expectedCpiInfo, memEq32_self, Bool.and_self, Bool.true_and]
    exact authOk
  have seedsGuard : (inv.seedsLen > MAX_CPI_SIGNERS ||
      (inv.seedsLen != 0 && inv.seedsPtr == 0)) = false := by
    change (count > MAX_CPI_SIGNERS || (count != 0 && signers == 0)) = false
    by_cases h : signers = 0
    · simp [count, h]
    · have hMax : ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) := by decide
      simp [count, h, hMax]
  have authFind : (([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr).map
      (fun i => i.isSigner || cpiSignedBySeeds pre.mem pre.callerProgramId i.keyPtr signers count)).getD
        false = true := by
    apply findPrivilege
    · exact ⟨ai, by simp, rfl⟩
    intro info mem eq
    have matchAuth (a : AccountView) (p : Ptr) (ha : a ∈ [src, mint, dst, auth])
        (e : memEq32 pre.mem a.keyPtr auth.keyPtr = true) :
        ((expectedCpiInfo s p a).isSigner ||
          cpiSignedBySeeds pre.mem pre.callerProgramId a.keyPtr signers count) = true := by
      have same := input.canonical a ha auth (by simp) ((keyEq _ _ (hdr _ ha) authH).mp e)
      subst a
      exact authOk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact matchAuth src _ (by simp) eq
    · exact matchAuth mint _ (by simp) eq
    · exact matchAuth dst _ (by simp) eq
    · exact authOk
  have mintFind : (([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr mint.keyPtr).map
      (fun _ => true)).getD false = true :=
    findPrivilege _ _ _ _ ⟨mi, by simp, rfl⟩ (fun _ _ _ => rfl)
  have priv : cpiPrivilegesValid pre.mem inv = true := by
    have guard : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
      simp [invCount, invMetas, metaPtr]
    have findTest (key : Ptr) (test : CpiAccountInfo → Bool) :
        (match ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr key) with
          | none => false
          | some i => test i) =
        (([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr key).map test).getD false := by
      cases hFind : List.find? (fun i => memEq32 pre.mem i.keyPtr key) [si, mi, di, ai]
      · rfl
      · rfl
    unfold cpiPrivilegesValid
    change _ = true
    simp only [seedsGuard, guard, show (inv.metasLen == 0) = false by
      rw [invCount]
      decide,
      Bool.false_eq_true, ↓reduceIte, actualMetas, actualInfos, List.all_cons, List.all_nil]
    change (_ && (_ && (_ && (_ && true)))) = true
    simp only [show inv.callerProgramId = pre.callerProgramId from rfl,
      show inv.seedsPtr = signers from rfl, show inv.seedsLen = count from rfl, Bool.not_true,
      Bool.not_false, Bool.false_or, Bool.true_or, Bool.true_and, Bool.and_true]
    have srcFind : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr src.keyPtr) = some si := by
      simp [show si.keyPtr = src.keyPtr from rfl, memEq32_self]
    have dstFind : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr dst.keyPtr) = some di := by
      simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
        show di.keyPtr = dst.keyPtr from rfl, memEq32_self, srcDst, mintDst]
    simp only [srcFind, dstFind, sw, dw, Bool.true_and, Bool.and_eq_true]
    exact ⟨(findTest mint.keyPtr (fun _ => true)).trans mintFind, (findTest auth.keyPtr _).trans authFind⟩
  have own (a : AccountView) (h : inAccMem a 88) (owner : accOwner s a = splTokenProgId) :
      memEq32 pre.mem a.ownerPtr inv.progKeyPtr = true := by
    rw [invKey, memEq32_iff_readPubkey, pk _ (inAccMem_hdr_owner h), sameKey _ input.tokenSpan]
    exact owner.trans input.tokenKey.symm
  have sourceOwn := own src (hdr _ (by simp)) input.sourceOwner
  have destOwn := own dst (hdr _ (by simp)) input.destOwner
  have sourceField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 165) : inAccMem (src.dataPtr + off) w :=
    inAccMem_data_field sourceH fit
  have destField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 165) : inAccMem (dst.dataPtr + off) w :=
    inAccMem_data_field destH fit
  have mintField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 82) : inAccMem (mint.dataPtr + off) w :=
    inAccMem_data_field mintH fit
  have sb := sourceField 64 8 (by decide)
  have db := destField 64 8 (by decide)
  have read32 (p : Ptr) (h : inAccMem p 4) : memReadU32 pre.mem p = s.readU32 p := by
    rw [memReadU32_eq_readU32, readU32_of_eqHi above h.1 h.noWrap]
  have read64 (p : Ptr) (h : inAccMem p 8) : memReadU64 pre.mem p = s.readU64 p := by
    rw [memReadU64_eq_readU64, readU64_of_eqHi above h.1 h.noWrap]
  have sourceBal : memReadU64 pre.mem (src.dataPtr + 64) = splBalance s src := read64 _ sb
  have destBal : memReadU64 pre.mem (dst.dataPtr + 64) = splBalance s dst := read64 _ db
  have callee := defaultCpiHandler_splTransferChecked_succeeds pre.mem inv si mi di ai []
    (by
      rw [isSplTokenV1Inv_iff_readPubkey, invKey, sameKey _ input.tokenSpan]
      exact input.tokenKey)
    (by
      rw [invLen]
      decide)
    (invData ▸ opcode) actualInfos w0 w2 s3 sourceOwn
    (own mint (hdr _ (by simp)) input.mintOwner) destOwn siSize diSize miSize
    ((above _ (mintField 45 1 (by decide)).1).trans input.mintInitialized)
    (by
      change pre.mem (mint.dataPtr + 44) = pre.mem (inv.dataPtr + 9)
      rw [invData, decimals, above _ (mintField 44 1 (by decide)).1]
      exact input.mintDecimals)
    ((above _ (sourceField 108 1 (by decide)).1).trans input.sourceInitialized)
    ((above _ (destField 108 1 (by decide)).1).trans input.destInitialized)
    (by change memEq32 pre.mem src.dataPtr mint.keyPtr = true
        rw [memEq32_iff_readPubkey, pk _ (inAccMem_data_sub0 sourceH (by decide)), sameKey _ (hdr _ (by simp))]
        exact input.sourceMint)
    (by change memEq32 pre.mem src.dataPtr dst.dataPtr = true
        rw [memEq32_iff_readPubkey, pk _ (inAccMem_data_sub0 sourceH (by decide)),
          pk _ (inAccMem_data_sub0 destH (by decide))]
        exact input.sourceMint.trans input.destMint.symm)
    ((read32 _ (sourceField 109 4 (by decide))).trans input.sourceNonNative)
    ((read32 _ (destField 109 4 (by decide))).trans input.destNonNative)
    (by change memEq32 pre.mem (src.dataPtr + 32) auth.keyPtr = true
        rw [memEq32_iff_readPubkey, pk _ (sourceField 32 32 (by decide)), sameKey _ authH]
        exact input.sourceAuthority)
    srcDst input.balanceDisjoint sb.noWrap db.noWrap
    (by
      change (memReadU64 pre.mem (inv.dataPtr + 1)).toNat ≤ _
      rw [invData, amt]
      exact (sourceBal ▸ input.debit))
    (by
      change _ + (memReadU64 pre.mem (inv.dataPtr + 1)).toNat < _
      rw [invData, amt]
      exact (destBal ▸ input.credit))
  dsimp only [si, di, expectedCpiInfo] at callee
  rw [invData, amt, sourceBal, destBal] at callee
  let proposed := memWriteU64 (memWriteU64 pre.mem (src.dataPtr + 64) (splBalance s src - amount))
    (dst.dataPtr + 64) (splBalance s dst + amount)
  have outside (x : Ptr) (h : ¬ transferBalanceWrites src dst x) : proposed x = pre.mem x := by
    dsimp only [proposed]
    rw [memWriteU64_outside _ _ _ _ db.noWrap (fun hx => h (.inr hx)),
      memWriteU64_outside _ _ _ _ sb.noWrap (fun hx => h (.inl hx))]
  have growth : cpiTotalDataIncrease pre.mem proposed inv inv.infos = 0 := by
    have lenEq (p : Ptr) (fit : p.toNat + 24 ≤ STACK_MEM_HI.toNat) :
        memReadU64 proposed (p + 16) = memReadU64 pre.mem (p + 16) := by
      have hp := offsetNat p 16 16 rfl (by omega)
      simp only [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange (s1 := { pre with mem := proposed }) (s2 := pre) (by omega)
        fun x hx => outside x fun h => by
          have upper := hx.2
          have width : (8 : UInt64).toNat = 8 := rfl
          rcases h with h | h
          · have hx1 := h.1
            have hs1 := sb.1
            omega
          · have hx1 := h.1
            have hd1 := db.1
            omega
    apply cpiNoGrowth
    intro info member
    rw [← decodedDataLen pre.mem infos 4 member]
    rw [actualInfos] at member
    have i56 : (infos + 56).toNat = buf.toNat + 160 := offsetsNat buf 104 56 104 56 rfl rfl (by omega)
    have i112 : (infos + 112).toNat = buf.toNat + 216 := offsetsNat buf 104 112 104 112 rfl rfl (by omega)
    have i168 : (infos + 168).toNat = buf.toNat + 272 := offsetsNat buf 104 168 104 168 rfl rfl (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
  have handler : pre.cpiHandler pre.mem inv = (0, proposed) := by
    rw [handPre, hc, input.handler]
    exact callee.1
  obtain ⟨post, run⟩ := AgaveAuto.invoke_ok (al := 4) (sp := signers) (sl := count)
    (nonzeroPtr (p := buf) (by omega)) (fun _ => nonzeroPtr (p := infos) (by omega)) (by decide)
    priv handler (by
      change pre.txDataAllocated ≤ pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv inv.infos ∧
        pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv inv.infos ≤ MAX_TX_DATA_ALLOC
      rw [growth, u64_add_0, usagePre, budget]
      exact ⟨UInt64.le_refl _, input.budget⟩)
  obtain ⟨_, _, _, mem, eq, postSp, _, _, postSlot, postMem⟩ :=
    sysInvokeSignedC_ok0_elim buf infos 4 signers count pre post run
  change pre.cpiHandler pre.mem inv = _ at eq
  rw [handler] at eq
  injection eq with memEq
  subst mem
  have postEq (x : Ptr) : post.mem x = proposed x := by
    rw [postMem]
    by_cases h : transferBalanceWrites src dst x
    · have allow : cpiAddrWritable pre.mem proposed inv x = true := by
        rcases h with hs | hd
        · exact balanceWriteAllowed
            (by
              rw [actualInfos]
              simp)
            w0 sourceOwn siSize
            ((inAccMem_data (len := 165) sourceH).add_toNat (by decide)) hs
        · exact balanceWriteAllowed
            (by
              rw [actualInfos]
              simp)
            w2 destOwn diSize
            ((inAccMem_data (len := 165) destH).add_toNat (by decide)) hd
      rw [show decodeCpiInvocation pre.mem buf infos 4 signers count pre.callerProgramId
        pre.txDataAllocated = inv from rfl, allow]
      rfl
    · rw [outside x h]
      split
      · rfl
      · rfl
  have memFrame : MemStackOr st post (transferBalanceWrites src dst) := by
    intro x hx
    rw [postEq, outside x (fun h => hx (.inr h))]
    exact bufFrame x fun h => hx (.inl (Nat.lt_of_lt_of_le h.2 bufHi))
  have invokeMeta := sysInvokeSignedC_preservesMeta buf infos 4 signers count pre 0 post run
  have spent : post.stackSp.toNat ≤ st.stackSp.toNat := by
    rw [postSp, stackPre, natBuf]
    omega
  have execution := runBuf (fun b inf => do
    let rc ← sysInvokeSignedC b inf 4 signers count
    SolanaM.require (rc == 0) rc) () post (bind_step run rfl)
  exact ⟨(), post, ⟨execution, memFrame, spent, postSlot.trans slotPre,
    invokeMeta.2.2.2.2.1.trans timePre, invokeMeta.2.2.1.trans epochPre⟩,
    readBalanceOfMemory postEq sb.noWrap callee.2.1,
    readBalanceOfMemory postEq db.noWrap callee.2.2⟩

private theorem transferInvokeSignedGeneral {s st : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8} {signers : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec) (room : StackRoom st 345)
    (prior : MemStackOr s st (fun _ => False))
    (hc : st.cpiHandler = s.cpiHandler) (budget : st.txDataAllocated = s.txDataAllocated)
    (sign : ∀ (pre : SvmState),
      (∀ x, ¬ inSpanNat (st.stackSp - 344) 344 x → pre.mem x = st.mem x) →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x) →
      pre.callerProgramId = st.callerProgramId →
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers
        (if signers == 0 then 0 else 1) = true) :
    TxExecution (transferBalanceWrites src dst)
      (transferCheckedBuffer token src mint dst auth amount dec fun b infos => do
        let rc ← sysInvokeSignedC b infos 4 signers (if signers == 0 then 0 else 1)
        SolanaM.require (rc == 0) rc) st (fun _ t =>
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount) := by
  let buf := st.stackSp - 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  have hStackHi : STACK_MEM_HI.toNat = 0x300000000 := by decide
  have lo := room.1
  have hi := room.2
  have natBuf : buf.toNat = st.stackSp.toNat - 344 := by
    exact u64_sub_toNat_noWrap (by
      change 344 ≤ st.stackSp.toNat
      omega)
  have bufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  have metaN : metas.toNat = buf.toNat + 40 := offsetNat buf 40 40 rfl (by omega)
  have infoN : infos.toNat = buf.toNat + 104 := offsetNat buf 104 104 rfl (by omega)
  have sourceH := input.sourceSpan
  have mintH := input.mintSpan
  have destH := input.destSpan
  have authH := input.authoritySpan
  have hdr : ∀ a ∈ [src, mint, dst, auth], inAccMem a 88 := by
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact sourceH.mono (by decide)
    · exact mintH.mono (by decide)
    · exact destH.mono (by decide)
    · exact authH
  obtain ⟨pre, runBuf, stackPre, slotPre, timePre, epochPre, handPre, pidPre, usagePre,
      ixKey, ixMetas, ixCount, ixData, ixLen, opcode, amt, decimals, metaList, infoList, bufFrame⟩ :=
    writeTransferCheckedBuf_spec st token src mint dst auth amount dec (by omega) hi
      sourceH.1
      (by
        have h := sourceH.2
        omega)
      mintH.1
      (by
        have h := mintH.2
        omega)
      destH.1
      (by
        have h := destH.2
        omega)
      authH.1 authH.2
  have above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x := fun x hx =>
    (bufFrame x fun h => by
      have upper : x.toNat < buf.toNat + 344 := h.2
      omega).trans
      (prior x fun h => h.elim (Nat.not_lt.mpr hx) id)
  let count : UInt64 := if signers == 0 then 0 else 1
  let inv := decodeCpiInvocation pre.mem buf infos 4 signers count pre.callerProgramId pre.txDataAllocated
  have invKey : inv.progKeyPtr = token.keyPtr := ixKey
  have invData : inv.dataPtr = data := ixData
  have invLen : inv.dataLen = 10 := ixLen
  have invMetas : inv.metasPtr = metas := ixMetas
  have invCount : inv.metasLen = 4 := ixCount
  have actualMetas : decodeCpiMetas pre.mem inv.metasPtr inv.metasLen.toNat =
      [⟨src.keyPtr, true, false⟩, ⟨mint.keyPtr, false, false⟩,
        ⟨dst.keyPtr, true, false⟩, ⟨auth.keyPtr, false, true⟩] := by
    rw [invMetas, invCount]
    exact metaList
  have sameHdr (a : AccountView) (h : inAccMem a 88) :
      st.readU64 (a + ABI.accDataLenOffset) = s.readU64 (a + ABI.accDataLenOffset) ∧
      st.mem (a + ABI.accIsSignerOffset) = s.mem (a + ABI.accIsSignerOffset) ∧
      st.mem (a + ABI.accIsWritableOffset) = s.mem (a + ABI.accIsWritableOffset) :=
    accountHeaderAbove (fun x hx => prior x (fun h => h.elim (Nat.not_lt.mpr hx) id)) h.1 h.2
  have sameInfo (p a : Ptr) (h : inAccMem a 88) : expectedCpiInfo st p a = expectedCpiInfo s p a := by
    obtain ⟨len, sig, wr⟩ := sameHdr a h
    simp only [expectedCpiInfo, len, sig, wr]
  let si := expectedCpiInfo s infos src
  let mi := expectedCpiInfo s (infos + 56) mint
  let di := expectedCpiInfo s (infos + 112) dst
  let ai := expectedCpiInfo s (infos + 168) auth
  have siSize : si.dataLen = 165 := input.sourceSize
  have miSize : mi.dataLen = 82 := input.mintSize
  have diSize : di.dataLen = 165 := input.destSize
  have sw : si.isWritable = true := bne_iff_ne.mpr input.sourceWritable
  have dw : di.isWritable = true := bne_iff_ne.mpr input.destWritable
  have actualInfos : inv.infos = [si, mi, di, ai] := by
    change decodeCpiInfos pre.mem infos 4 = _
    rw [infoList]
    change [expectedCpiInfo st infos src, expectedCpiInfo st (infos + 56) mint,
      expectedCpiInfo st (infos + 56 + 56) dst, expectedCpiInfo st (infos + 56 + 56 + 56) auth] = _
    simp only [sameInfo _ _ (sourceH.mono (by decide : 88 ≤ 253)),
      sameInfo _ _ (mintH.mono (by decide : 88 ≤ 170)), sameInfo _ _ (destH.mono (by decide : 88 ≤ 253)),
      sameInfo _ _ authH, si, mi, di, ai, u64_add_assoc, UInt64.reduceAdd]
  have pk (p : Ptr) (h : inAccMem p 32) : readPubkey pre p = readPubkey s p :=
    readPubkey_of_eqHi above h.1 h.noWrap
  have sameKey (a : AccountView) (h : inAccMem a 88) : readPubkey pre a.keyPtr = accKey s a :=
    pk _ (inAccMem_hdr_key h)
  have keyEq (a b : AccountView) (ha : inAccMem a 88) (hb : inAccMem b 88) :
      memEq32 pre.mem a.keyPtr b.keyPtr = true ↔ accKey s a = accKey s b := by
    rw [memEq32_iff_readPubkey, sameKey a ha, sameKey b hb]
  have srcDst : memEq32 pre.mem src.keyPtr dst.keyPtr = false :=
    Bool.eq_false_iff.mpr fun e => input.distinct ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp e)
  have mintDst : memEq32 pre.mem mint.keyPtr dst.keyPtr = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact input.mintDistinct ((keyEq _ _ (hdr _ (by simp)) (hdr _ (by simp))).mp h)
  have authOk := sign pre bufFrame above pidPre
  have authOkCount :
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers count = true := by
    simpa [count] using authOk
  have metaPtr : metas ≠ 0 := nonzeroPtr (by omega)
  have noMeta : (inv.metasLen == 0 || inv.metasPtr == 0) = false := by
    simp [invCount, invMetas, metaPtr]
  have w0 : cpiCalleeIsWritable pre.mem inv 0 si = true := by
    unfold cpiCalleeIsWritable
    simp only [sw, Bool.not_true, Bool.false_or, noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas]
    exact memEq32_self ..
  have w2 : cpiCalleeIsWritable pre.mem inv 2 di = true := by
    unfold cpiCalleeIsWritable
    simp only [dw, Bool.not_true, Bool.false_or, noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas]
    exact memEq32_self ..
  have s3 : cpiCalleeIsSigner pre.mem inv 3 ai = true := by
    unfold cpiCalleeIsSigner
    simp only [noMeta, Bool.false_eq_true, ↓reduceIte, actualMetas, List.getElem?_cons_succ,
      List.getElem?_cons_zero, ai, expectedCpiInfo, memEq32_self, Bool.and_self, Bool.true_and]
    change (s.mem (auth + ABI.accIsSignerOffset) != 0 ||
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr signers count) = true
    simp [authOkCount]
  have seedsGuard : (inv.seedsLen > MAX_CPI_SIGNERS ||
      (inv.seedsLen != 0 && inv.seedsPtr == 0)) = false := by
    change (count > MAX_CPI_SIGNERS || (count != 0 && signers == 0)) = false
    by_cases h : signers = 0
    · simp [count, h]
    · have hMax : ¬ ((1 : UInt64) > MAX_CPI_SIGNERS) := by decide
      simp [count, h, hMax]
  have authFind : (([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr auth.keyPtr).map
      (fun i => i.isSigner || cpiSignedBySeeds pre.mem pre.callerProgramId i.keyPtr signers count)).getD
        false = true := by
    apply findPrivilege
    · exact ⟨ai, by simp, rfl⟩
    intro info mem eq
    have matchAuth (a : AccountView) (p : Ptr) (ha : a ∈ [src, mint, dst, auth])
        (e : memEq32 pre.mem a.keyPtr auth.keyPtr = true) :
        ((expectedCpiInfo s p a).isSigner ||
          cpiSignedBySeeds pre.mem pre.callerProgramId a.keyPtr signers count) = true := by
      have hSigned := cpiSignedBySeeds_congr_key
        (callerProgramId := pre.callerProgramId) (key1 := a.keyPtr) (key2 := auth.keyPtr)
        (signersPtr := signers) (seedsLen := count) e
      simp [hSigned, authOkCount]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact matchAuth src _ (by simp) eq
    · exact matchAuth mint _ (by simp) eq
    · exact matchAuth dst _ (by simp) eq
    · exact matchAuth auth _ (by simp) eq
  have mintFind : (([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr mint.keyPtr).map
      (fun _ => true)).getD false = true :=
    findPrivilege _ _ _ _ ⟨mi, by simp, rfl⟩ (fun _ _ _ => rfl)
  have priv : cpiPrivilegesValid pre.mem inv = true := by
    have guard : (inv.metasLen > 255 || (inv.metasLen != 0 && inv.metasPtr == 0)) = false := by
      simp [invCount, invMetas, metaPtr]
    have findTest (key : Ptr) (test : CpiAccountInfo → Bool) :
        (match ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr key) with
          | none => false
          | some i => test i) =
        (([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr key).map test).getD false := by
      cases hFind : List.find? (fun i => memEq32 pre.mem i.keyPtr key) [si, mi, di, ai]
      · rfl
      · rfl
    unfold cpiPrivilegesValid
    change _ = true
    simp only [seedsGuard, guard, show (inv.metasLen == 0) = false by
      rw [invCount]
      decide,
      Bool.false_eq_true, ↓reduceIte, actualMetas, actualInfos, List.all_cons, List.all_nil]
    change (_ && (_ && (_ && (_ && true)))) = true
    simp only [show inv.callerProgramId = pre.callerProgramId from rfl,
      show inv.seedsPtr = signers from rfl, show inv.seedsLen = count from rfl, Bool.not_true,
      Bool.not_false, Bool.false_or, Bool.true_or, Bool.true_and, Bool.and_true]
    have srcFind : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr src.keyPtr) = some si := by
      simp [show si.keyPtr = src.keyPtr from rfl, memEq32_self]
    have dstFind : ([si, mi, di, ai].find? fun i => memEq32 pre.mem i.keyPtr dst.keyPtr) = some di := by
      simp [show si.keyPtr = src.keyPtr from rfl, show mi.keyPtr = mint.keyPtr from rfl,
        show di.keyPtr = dst.keyPtr from rfl, memEq32_self, srcDst, mintDst]
    simp only [srcFind, dstFind, sw, dw, Bool.true_and, Bool.and_eq_true]
    exact ⟨(findTest mint.keyPtr (fun _ => true)).trans mintFind, (findTest auth.keyPtr _).trans authFind⟩
  have own (a : AccountView) (h : inAccMem a 88) (owner : accOwner s a = splTokenProgId) :
      memEq32 pre.mem a.ownerPtr inv.progKeyPtr = true := by
    rw [invKey, memEq32_iff_readPubkey, pk _ (inAccMem_hdr_owner h), sameKey _ input.tokenSpan]
    exact owner.trans input.tokenKey.symm
  have sourceOwn := own src (hdr _ (by simp)) input.sourceOwner
  have destOwn := own dst (hdr _ (by simp)) input.destOwner
  have sourceField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 165) : inAccMem (src.dataPtr + off) w :=
    inAccMem_data_field sourceH fit
  have destField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 165) : inAccMem (dst.dataPtr + off) w :=
    inAccMem_data_field destH fit
  have mintField (off : Ptr) (w : Nat) (fit : off.toNat + w ≤ 82) : inAccMem (mint.dataPtr + off) w :=
    inAccMem_data_field mintH fit
  have sb := sourceField 64 8 (by decide)
  have db := destField 64 8 (by decide)
  have read32 (p : Ptr) (h : inAccMem p 4) : memReadU32 pre.mem p = s.readU32 p := by
    rw [memReadU32_eq_readU32, readU32_of_eqHi above h.1 h.noWrap]
  have read64 (p : Ptr) (h : inAccMem p 8) : memReadU64 pre.mem p = s.readU64 p := by
    rw [memReadU64_eq_readU64, readU64_of_eqHi above h.1 h.noWrap]
  have sourceBal : memReadU64 pre.mem (src.dataPtr + 64) = splBalance s src := read64 _ sb
  have destBal : memReadU64 pre.mem (dst.dataPtr + 64) = splBalance s dst := read64 _ db
  have callee := defaultCpiHandler_splTransferChecked_succeeds pre.mem inv si mi di ai []
    (by
      rw [isSplTokenV1Inv_iff_readPubkey, invKey, sameKey _ input.tokenSpan]
      exact input.tokenKey)
    (by
      rw [invLen]
      decide)
    (invData ▸ opcode) actualInfos w0 w2 s3 sourceOwn
    (own mint (hdr _ (by simp)) input.mintOwner) destOwn siSize diSize miSize
    ((above _ (mintField 45 1 (by decide)).1).trans input.mintInitialized)
    (by
      change pre.mem (mint.dataPtr + 44) = pre.mem (inv.dataPtr + 9)
      rw [invData, decimals, above _ (mintField 44 1 (by decide)).1]
      exact input.mintDecimals)
    ((above _ (sourceField 108 1 (by decide)).1).trans input.sourceInitialized)
    ((above _ (destField 108 1 (by decide)).1).trans input.destInitialized)
    (by change memEq32 pre.mem src.dataPtr mint.keyPtr = true
        rw [memEq32_iff_readPubkey, pk _ (inAccMem_data_sub0 sourceH (by decide)), sameKey _ (hdr _ (by simp))]
        exact input.sourceMint)
    (by change memEq32 pre.mem src.dataPtr dst.dataPtr = true
        rw [memEq32_iff_readPubkey, pk _ (inAccMem_data_sub0 sourceH (by decide)),
          pk _ (inAccMem_data_sub0 destH (by decide))]
        exact input.sourceMint.trans input.destMint.symm)
    ((read32 _ (sourceField 109 4 (by decide))).trans input.sourceNonNative)
    ((read32 _ (destField 109 4 (by decide))).trans input.destNonNative)
    (by change memEq32 pre.mem (src.dataPtr + 32) auth.keyPtr = true
        rw [memEq32_iff_readPubkey, pk _ (sourceField 32 32 (by decide)), sameKey _ authH]
        exact input.sourceAuthority)
    srcDst input.balanceDisjoint sb.noWrap db.noWrap
    (by
      change (memReadU64 pre.mem (inv.dataPtr + 1)).toNat ≤ _
      rw [invData, amt]
      exact (sourceBal ▸ input.debit))
    (by
      change _ + (memReadU64 pre.mem (inv.dataPtr + 1)).toNat < _
      rw [invData, amt]
      exact (destBal ▸ input.credit))
  dsimp only [si, di, expectedCpiInfo] at callee
  rw [invData, amt, sourceBal, destBal] at callee
  let proposed := memWriteU64 (memWriteU64 pre.mem (src.dataPtr + 64) (splBalance s src - amount))
    (dst.dataPtr + 64) (splBalance s dst + amount)
  have outside (x : Ptr) (h : ¬ transferBalanceWrites src dst x) : proposed x = pre.mem x := by
    dsimp only [proposed]
    rw [memWriteU64_outside _ _ _ _ db.noWrap (fun hx => h (.inr hx)),
      memWriteU64_outside _ _ _ _ sb.noWrap (fun hx => h (.inl hx))]
  have growth : cpiTotalDataIncrease pre.mem proposed inv inv.infos = 0 := by
    have lenEq (p : Ptr) (fit : p.toNat + 24 ≤ STACK_MEM_HI.toNat) :
        memReadU64 proposed (p + 16) = memReadU64 pre.mem (p + 16) := by
      have hp := offsetNat p 16 16 rfl (by omega)
      simp only [memReadU64_eq_readU64]
      exact readU64_eq_of_memEqRange (s1 := { pre with mem := proposed }) (s2 := pre) (by omega)
        fun x hx => outside x fun h => by
          have upper := hx.2
          have width : (8 : UInt64).toNat = 8 := rfl
          rcases h with h | h
          · have hx1 := h.1
            have hs1 := sb.1
            omega
          · have hx1 := h.1
            have hd1 := db.1
            omega
    apply cpiNoGrowth
    intro info member
    rw [← decodedDataLen pre.mem infos 4 member]
    rw [actualInfos] at member
    have i56 : (infos + 56).toNat = buf.toNat + 160 := offsetsNat buf 104 56 104 56 rfl rfl (by omega)
    have i112 : (infos + 112).toNat = buf.toNat + 216 := offsetsNat buf 104 112 104 112 rfl rfl (by omega)
    have i168 : (infos + 168).toNat = buf.toNat + 272 := offsetsNat buf 104 168 104 168 rfl rfl (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
    · apply lenEq
      dsimp only [si, mi, di, ai, expectedCpiInfo]
      omega
  have handler : pre.cpiHandler pre.mem inv = (0, proposed) := by
    rw [handPre, hc, input.handler]
    exact callee.1
  obtain ⟨post, run⟩ := AgaveAuto.invoke_ok (al := 4) (sp := signers) (sl := count)
    (nonzeroPtr (p := buf) (by omega)) (fun _ => nonzeroPtr (p := infos) (by omega)) (by decide)
    priv handler (by
      change pre.txDataAllocated ≤ pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv inv.infos ∧
        pre.txDataAllocated + cpiTotalDataIncrease pre.mem proposed inv inv.infos ≤ MAX_TX_DATA_ALLOC
      rw [growth, u64_add_0, usagePre, budget]
      exact ⟨UInt64.le_refl _, input.budget⟩)
  obtain ⟨_, _, _, mem, eq, postSp, _, _, postSlot, postMem⟩ :=
    sysInvokeSignedC_ok0_elim buf infos 4 signers count pre post run
  change pre.cpiHandler pre.mem inv = _ at eq
  rw [handler] at eq
  injection eq with memEq
  subst mem
  have postEq (x : Ptr) : post.mem x = proposed x := by
    rw [postMem]
    by_cases h : transferBalanceWrites src dst x
    · have allow : cpiAddrWritable pre.mem proposed inv x = true := by
        rcases h with hs | hd
        · exact balanceWriteAllowed
            (by
              rw [actualInfos]
              simp)
            w0 sourceOwn siSize
            ((inAccMem_data (len := 165) sourceH).add_toNat (by decide)) hs
        · exact balanceWriteAllowed
            (by
              rw [actualInfos]
              simp)
            w2 destOwn diSize
            ((inAccMem_data (len := 165) destH).add_toNat (by decide)) hd
      rw [show decodeCpiInvocation pre.mem buf infos 4 signers count pre.callerProgramId
        pre.txDataAllocated = inv from rfl, allow]
      rfl
    · rw [outside x h]
      split
      · rfl
      · rfl
  have memFrame : MemStackOr st post (transferBalanceWrites src dst) := by
    intro x hx
    rw [postEq, outside x (fun h => hx (.inr h))]
    exact bufFrame x fun h => hx (.inl (Nat.lt_of_lt_of_le h.2 bufHi))
  have invokeMeta := sysInvokeSignedC_preservesMeta buf infos 4 signers count pre 0 post run
  have spent : post.stackSp.toNat ≤ st.stackSp.toNat := by
    rw [postSp, stackPre, natBuf]
    omega
  have execution := runBuf (fun b inf => do
    let rc ← sysInvokeSignedC b inf 4 signers count
    SolanaM.require (rc == 0) rc) () post (bind_step run rfl)
  exact ⟨(), post, ⟨execution, memFrame, spent, postSlot.trans slotPre,
    invokeMeta.2.2.2.2.1.trans timePre, invokeMeta.2.2.1.trans epochPre⟩,
    readBalanceOfMemory postEq sb.noWrap callee.2.1,
    readBalanceOfMemory postEq db.noWrap callee.2.2⟩

theorem transferBodyRun {st t : SvmState} {token src mint dst auth : AccountView}
    {p signers amount : Ptr} {dec : UInt8}
    (h0 : st.readU64 (p + 0) = src) (h1 : st.readU64 (p + 8) = mint)
    (h2 : st.readU64 (p + 16) = dst) (h3 : st.readU64 (p + 24) = auth)
    (run : (transferCheckedBuffer token src mint dst auth amount dec fun b infos => do
      let rc ← sysInvokeSignedC b infos 4 signers (if signers == 0 then 0 else 1)
      SolanaM.require (rc == 0) rc) st = .ok () t) :
    transferCheckedBody token p amount dec signers st = .ok () t := by
  unfold transferCheckedBody
  exact bind_step ((loadU64_ok_iff ..).mpr ⟨h0.symm, rfl⟩)
    (bind_step ((loadU64_ok_iff ..).mpr ⟨h1.symm, rfl⟩)
      (bind_step ((loadU64_ok_iff ..).mpr ⟨h2.symm, rfl⟩)
        (bind_step ((loadU64_ok_iff ..).mpr ⟨h3.symm, rfl⟩) run)))

/-- A PDA-signed classic SPL Token transfer executes with exact balances and a two-word
    account-memory footprint. The seed pointer can refer to any preserved 32-byte input. -/
@[svm_fwd_rule]
theorem tokenTransferCheckedSigned_succeeds {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 449)
    (seedSpan : inAccMem seed 32) (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    TxExecution (transferBalanceWrites src dst)
      (CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump) s (fun _ t =>
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount) := by
  have lo := room.1
  have hi := room.2
  have maxSp : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have authH := input.authoritySpan
  obtain ⟨st, extend, slot, stamp, epoch, sp, handler, caller, alloc, h0, h1, h2, h3, tTag, tBump,
    se0, se1, se2, se3, se4, se5, sg0, sg1, mem⟩ :=
    writePda3Sbuf_spec s src mint dst auth tag seed bump (by omega)
  let p := s.stackSp - 104
  have pn : p.toNat = s.stackSp.toNat - 104 := by
    exact u64_sub_toNat_noWrap (by
      change 104 ≤ s.stackSp.toNat
      omega)
  have stRoom : StackRoom st 345 := by
    have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
    exact ⟨by omega, by omega⟩
  have frame : MemStackOr s st (fun _ => False) := by
    intro x hx
    have above := Nat.le_of_not_gt (fun h => hx (.inl h))
    exact mem x (fun h => h.elim (fun hl => by omega) id)
  have signed (pre : SvmState)
      (out : ∀ x, ¬ inSpanNat (st.stackSp - 344) 344 x → pre.mem x = st.mem x)
      (above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
      (pid : pre.callerProgramId = st.callerProgramId) :
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr (p + 88) 1 = true := by
    have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
    have sub := u64_sub_toNat_noWrap (a := st.stackSp) (b := 344) (by
      change 344 ≤ st.stackSp.toNat
      omega)
    have bufN : (st.stackSp - 344).toNat = p.toNat - 344 := by
      rw [sub, stN]
      rfl
    exact pda3_signedBySeeds_ok s st pre seed auth tag bump p callerLen (pid.trans caller)
      (show 0 < p.toNat by omega) (by omega) seedSpan.1 seedSpan.noWrap authH.1 authH.2
      (fun x hx => out x fun h => by
        have upper : x.toNat < (st.stackSp - 344).toNat + 344 := h.2
        have lower : p.toNat ≤ x.toNat := hx.1
        omega)
      above tTag tBump se0 se1 se2 se3 se4 se5 sg0 sg1 pda offCurve
  have sg : (p + 88).toNat = p.toNat + 88 := offsetNat p 88 88 rfl (by omega)
  have count : (if (p + 88) == 0 then (0 : UInt64) else 1) = 1 := by
    simp [nonzeroPtr (p := p + 88) (by omega)]
  obtain ⟨⟨⟩, post, exec, balances⟩ := transferInvoke (st := st) (signers := p + 88)
    input stRoom frame handler alloc fun pre out above pid => by
      rw [count, signed pre out above pid]
      exact Bool.or_true _
  have run := transferBodyRun h0 h1 h2 h3 exec.run
  refine ⟨(), post, ⟨?_, (frame.weaken (fun _ h => h.elim)).trans_same exec.mem, ?_, exec.slotEq.trans slot,
    exec.clockUnixTs.trans stamp, exec.clockEpoch.trans epoch⟩, balances⟩
  · rw [tokenTransferCheckedSigned_eq_body]
    exact extend _ () post run
  · exact Nat.le_trans exec.spGe (by
      rw [show st.stackSp = p from sp, pn]
      omega)

theorem tokenTransferCheckedSigned_succeeds_general
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    TxExecution (transferBalanceWrites src dst)
      (CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump) s
      (fun _ t =>
        splBalance t src = splBalance s src - amount ∧
        splBalance t dst = splBalance s dst + amount) := by
  have lo := room.1
  have hi := room.2
  have maxSp : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have authH := input.authoritySpan
  obtain ⟨st, extend, slot, stamp, epoch, sp, handler, caller, alloc, h0, h1, h2, h3, tTag, tBump,
    se0, se1, se2, se3, se4, se5, sg0, sg1, mem⟩ :=
    writePda3Sbuf_spec s src mint dst auth tag seed bump (by omega)
  let p := s.stackSp - 104
  have pn : p.toNat = s.stackSp.toNat - 104 := by
    exact u64_sub_toNat_noWrap (by
      change 104 ≤ s.stackSp.toNat
      omega)
  have stRoom : StackRoom st 345 := by
    have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
    exact ⟨by omega, by omega⟩
  have frame : MemStackOr s st (fun _ => False) := by
    intro x hx
    have above := Nat.le_of_not_gt (fun h => hx (.inl h))
    exact mem x (fun h => h.elim (fun hl => by omega) id)
  have signed (pre : SvmState)
      (out : ∀ x, ¬ inSpanNat (st.stackSp - 344) 344 x → pre.mem x = st.mem x)
      (above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → pre.mem x = s.mem x)
      (pid : pre.callerProgramId = st.callerProgramId) :
      cpiSignedBySeeds pre.mem pre.callerProgramId auth.keyPtr (p + 88) 1 = true := by
    have stN : st.stackSp.toNat = p.toNat := congrArg UInt64.toNat sp
    have sub := u64_sub_toNat_noWrap (a := st.stackSp) (b := 344) (by
      change 344 ≤ st.stackSp.toNat
      omega)
    have bufN : (st.stackSp - 344).toNat = p.toNat - 344 := by
      rw [sub, stN]
      rfl
    exact pda3_signedBySeeds_ok s st pre seed auth tag bump p callerLen (pid.trans caller)
      (show 0 < p.toNat by omega) (by omega) seedSpan.1 seedSpan.noWrap authH.1 authH.2
      (fun x hx => out x fun h => by
        have upper : x.toNat < (st.stackSp - 344).toNat + 344 := h.2
        have lower : p.toNat ≤ x.toNat := hx.1
        omega)
      above tTag tBump se0 se1 se2 se3 se4 se5 sg0 sg1 pda offCurve
  have sg : (p + 88).toNat = p.toNat + 88 := offsetNat p 88 88 rfl (by omega)
  have count : (if (p + 88) == 0 then (0 : UInt64) else 1) = 1 := by
    have hNe : p + 88 ≠ 0 := by
      apply nonzeroPtr
      rw [sg]
      omega
    simp [beq_eq_false_iff_ne.mpr hNe]
  obtain ⟨⟨⟩, post, exec, balances⟩ :=
    transferInvokeSignedGeneral (st := st) (signers := p + 88) input stRoom frame handler alloc
      (fun pre out above pid => by
        have hNe : p + 88 ≠ 0 := by
          apply nonzeroPtr
          rw [sg]
          omega
        simpa [hNe] using signed pre out above pid)
  have run := transferBodyRun h0 h1 h2 h3 exec.run
  refine ⟨(), post, ⟨?_, (frame.weaken (fun _ h => h.elim)).trans_same exec.mem, ?_,
    exec.slotEq.trans slot, exec.clockUnixTs.trans stamp, exec.clockEpoch.trans epoch⟩, balances⟩
  · rw [tokenTransferCheckedSigned_eq_body]
    exact extend _ () post run
  · exact Nat.le_trans exec.spGe (by
      rw [show st.stackSp = p from sp, pn]
      omega)

private theorem accountBufferRun (s : SvmState) (src mint dst auth : AccountView) (room : StackRoom s 377) :
    let p := s.stackSp - 32
    ∃ st : SvmState,
      (∀ {α : Type} (k : Ptr → SolanaM α) (r : α) (t : SvmState),
        k p st = .ok r t → accountBuffer src mint dst auth k s = .ok r t) ∧
      st.stackSp = p ∧ st.cpiHandler = s.cpiHandler ∧ st.txDataAllocated = s.txDataAllocated ∧
      st.slot = s.slot ∧ st.unixTimestamp = s.unixTimestamp ∧ st.epoch = s.epoch ∧
      st.readU64 (p + 0) = src ∧ st.readU64 (p + 8) = mint ∧
      st.readU64 (p + 16) = dst ∧ st.readU64 (p + 24) = auth ∧
      MemStackOr s st (fun _ => False) := by
  intro buf
  have lo := room.1
  have hi := room.2
  have pn : buf.toNat = s.stackSp.toNat - 32 := u64_sub_toNat_noWrap (by change 32 ≤ s.stackSp.toNat; omega)
  obtain ⟨st, run⟩ : ∃ t, accountBuffer src mint dst auth (fun _ => pure ()) s = .ok () t := ⟨_, rfl⟩
  have metadata : st.stackSp = buf ∧ st.cpiHandler = s.cpiHandler ∧ st.txDataAllocated = s.txDataAllocated ∧
      st.slot = s.slot ∧ st.unixTimestamp = s.unixTimestamp ∧ st.epoch = s.epoch := by
    unfold accountBuffer at run
    cases run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have extend {α : Type} (k : Ptr → SolanaM α) (r : α) (t : SvmState) (h : k buf st = .ok r t) :
      accountBuffer src mint dst auth k s = .ok r t := by
    unfold accountBuffer at run ⊢
    cases run
    exact h
  unfold accountBuffer at run
  have hSpLt := s.stackSp.toNat_lt
  svm_symexec run
  have base : buf = p := hp.symm
  have pN : p.toNat = s.stackSp.toNat - 32 := (congrArg UInt64.toNat base).symm.trans pn
  have stackBound : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have word : (8 : UInt64).toNat = 8 := rfl
  have p0 : (p + 0).toNat = p.toNat := by rw [u64_add_0]
  have p8 := offsetNat p 8 8 rfl (by omega)
  have p16 := offsetNat p 16 16 rfl (by omega)
  have p24 := offsetNat p 24 24 rfl (by omega)
  have allocMem : s₁.mem = s.mem := by rw [hs₁]; rfl
  refine ⟨st, extend, metadata.1, metadata.2.1, metadata.2.2.1, metadata.2.2.2.1, metadata.2.2.2.2.1,
    metadata.2.2.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [base]
    change st.readU64 (p + 0) = src
    rw [hs₅, readU64_writeU64_disjoint_span, hs₄, readU64_writeU64_disjoint_span,
      hs₃, readU64_writeU64_disjoint_span, hs₂, SvmState.readU64_writeU64_same] <;>
      first | omega | (unfold spansDisjoint; omega)
  · rw [base]; svm_frame_close
  · rw [base]; svm_frame_close
  · rw [base]; svm_frame_close
  · intro x hx
    have above := Nat.le_of_not_gt (fun h => hx (.inl h))
    have fit : ¬ (x.toNat < s.stackSp.toNat ∨ False) := fun h => h.elim (by omega) id
    exact (show SymExec.MemBelowSpOr s st (fun _ => False) by svm_frame_close) x fit

/-- A transaction signer authorizes a classic SPL Token transfer without PDA seeds. -/
@[svm_fwd_rule]
theorem tokenTransferChecked_succeeds {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 377)
    (signer : s.mem (auth + ABI.accIsSignerOffset) ≠ 0) :
    TxExecution (transferBalanceWrites src dst)
      (CPI.tokenTransferChecked token src mint dst auth amount dec) s (fun _ t =>
      splBalance t src = splBalance s src - amount ∧ splBalance t dst = splBalance s dst + amount) := by
  have lo := room.1
  have hi := room.2
  obtain ⟨st, extend, sp, hand, budget, slot, stamp, epoch, h0, h1, h2, h3, frame⟩ :=
    accountBufferRun s src mint dst auth room
  have sn : st.stackSp.toNat = s.stackSp.toNat - 32 := by
    rw [sp, u64_sub_toNat_noWrap (by change 32 ≤ s.stackSp.toNat; omega)]
    rfl
  have stRoom : StackRoom st 345 := ⟨by omega, by omega⟩
  obtain ⟨⟨⟩, post, exec, balances⟩ := transferInvoke (signers := 0) input stRoom frame hand budget
    (fun _ _ _ _ => by
      change (s.mem (auth + ABI.accIsSignerOffset) != 0 || false) = true
      simpa using (bne_iff_ne.mpr signer))
  refine ⟨(), post, ⟨?_, ?_, Nat.le_trans exec.spGe (by omega),
    exec.slotEq.trans slot, exec.clockUnixTs.trans stamp, exec.clockEpoch.trans epoch⟩, balances⟩
  · rw [tokenTransferChecked_eq_body]
    exact extend _ () post (transferBodyRun h0 h1 h2 h3 exec.run)
  · exact (frame.weaken (fun _ h => h.elim)).trans_same exec.mem

/-- Transfer postconditions stated independently of the richer transaction execution certificate. -/
structure TransferPost (src dst : AccountView) (amount : UInt64) (s t : SvmState) : Prop where
  sourceBalance : splBalance t src = splBalance s src - amount
  destBalance : splBalance t dst = splBalance s dst + amount
  memory : MemStackOr s t (transferBalanceWrites src dst)

theorem TransferPost.unchanged {src dst : AccountView} {amount : UInt64} {s t : SvmState}
    (post : TransferPost src dst amount s t) {base size : Ptr}
    (span : SpanValid base size) (disjoint : Avoids base size (transferBalanceWrites src dst)) :
    AccMemUnchanged s t base size :=
  post.memory.accMemUnchanged span disjoint

theorem tokenTransferCheckedSigned_exec_ok {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 449)
    (seedSpan : inAccMem seed 32) (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ t, CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
      TransferPost src dst amount s t := by
  obtain ⟨⟨⟩, t, exec, debit, credit⟩ := tokenTransferCheckedSigned_succeeds input room seedSpan callerLen pda offCurve
  exact ⟨t, exec.run, ⟨debit, credit, exec.mem⟩⟩

theorem tokenTransferCheckedSigned_exec_ok_general
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ t,
      CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
      TransferPost src dst amount s t := by
  obtain ⟨⟨⟩, t, exec, debit, credit⟩ :=
    tokenTransferCheckedSigned_succeeds_general input room seedSpan callerLen pda offCurve
  exact ⟨t, exec.run, ⟨debit, credit, exec.mem⟩⟩

theorem tokenTransferCheckedSigned_exec_ok_nonCanonical
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ t,
      CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
      TransferPost src dst amount s t :=
  tokenTransferCheckedSigned_exec_ok_general input room seedSpan callerLen pda offCurve

theorem tokenTransferChecked_exec_ok {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec : UInt8}
    (input : TransferInputs s token src mint dst auth amount dec) (room : StackRoom s 377)
    (signer : s.mem (auth + ABI.accIsSignerOffset) ≠ 0) :
    ∃ t, CPI.tokenTransferChecked token src mint dst auth amount dec s = .ok () t ∧
      TransferPost src dst amount s t := by
  obtain ⟨⟨⟩, t, exec, debit, credit⟩ := tokenTransferChecked_succeeds input room signer
  exact ⟨t, exec.run, ⟨debit, credit, exec.mem⟩⟩

section Primitives

/-- Read a little-endian signed 64-bit value. -/
@[inline] def loadI64 (base off : Ptr) : SolanaM Int64 := do
  let bits ← loadU64 base off
  pure bits.toInt64

/-- Check the serialized account owner against the pubkey at `owner`. -/
@[inline] def requireOwner (a : AccountView) (owner err : UInt64) : SolanaM Unit :=
  requireKeyEq a.ownerPtr owner err

/-- Require an exact serialized account data length. -/
@[inline] def requireDataLen (a : AccountView) (size err : UInt64) : SolanaM Unit := do
  let len ← a.dataLen
  SolanaM.require (len == size) err

@[svm_fwd_rule]
theorem loadI64_exec (p off : Ptr) (s : SvmState) :
    TxExecState (fun _ => False) (loadI64 p off) s (s.readI64 (p + off)) s :=
  fwd_of_eq rfl

@[svm_fwd_rule]
theorem storeI64_exec (p off : Ptr) (v : Int64) (s : SvmState)
    (nowrap : (p + off).toNat + 8 ≤ 2 ^ 64) :
    TxExecState (inSpan (p + off) 8) (StructUpdateAuto.storeI64 p off v) s ()
      (s.writeU64 (p + off) v.toUInt64) :=
  fwd_storeU64 p off v.toUInt64 s nowrap

private theorem memsetClock (dst val len : Ptr) (n : Nat) (s : SvmState) :
    SameClockStack s (sysMemset.loop dst val len n s) := by
  induction n generalizing s with
  | zero =>
    rw [sysMemset.loop.eq_1]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    rw [sysMemset.loop.eq_2]
    exact SameClockStack.trans ⟨rfl, rfl, rfl, rfl⟩ (ih _)

@[svm_fwd_rule]
theorem zeroBytes_exec (p len : Ptr) (s : SvmState) (nowrap : p.toNat + len.toNat ≤ 2 ^ 64) :
    TxExecution (inSpan p len) (StructUpdateAuto.zeroBytes p len) s (fun _ t =>
      ∀ i, i < len.toNat → t.mem (p + UInt64.ofNat i) = 0) := by
  let t := sysMemset.loop p 0 len len.toNat s
  have run : StructUpdateAuto.zeroBytes p len s = .ok () t := rfl
  have clock := memsetClock p 0 len len.toNat s
  have writes := StructUpdateAuto.zeroBytes_writesWithin nowrap s () t run
  exact ⟨(), t, ⟨run, fun x h => writes x (fun hx => h (.inr hx)),
    Nat.le_of_eq (congrArg UInt64.toNat clock.1), clock.2.1, clock.2.2.1, clock.2.2.2⟩,
    (StructUpdateAuto.zeroBytes_step run).byte nowrap⟩

@[svm_fwd_rule]
theorem requireOwner_exec (a : AccountView) (owner err : UInt64) (s : SvmState)
    (h : accOwner s a = readPubkey s owner) :
    TxExecState (fun _ => False) (requireOwner a owner err) s () s :=
  fwd_requireKeyEq _ _ _ _ h

@[svm_fwd_rule]
theorem requireDataLen_exec (a : AccountView) (size err : UInt64) (s : SvmState)
    (h : s.readU64 (a + ABI.accDataLenOffset) = size) :
    TxExecState (fun _ => False) (requireDataLen a size err) s () s :=
  fwd_of_eq (bind_step (fwd_dataLen a s).run (require_succeeds _ _ _ (beq_iff_eq.mpr h)))

@[svm_fwd_rule]
theorem mulDiv64Ceil_exec (a b d : UInt64) (s : SvmState)
    (nonzero : d ≠ 0) (fits : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8) :
    TxExecution (fun _ => False) (Math.mulDiv64Ceil a b d) s
      (fun r _ => r.toNat = ceilMulDiv a.toNat b.toNat d.toNat) := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64Ceil_succeeds_full a b d s nonzero fits room
  exact ⟨r, t, TxExecState.of_meta run (MemStackOr.of_stack_writes _ frame) step.2
    (mulDiv64Ceil_preservesMeta a b d), val⟩

end Primitives

section Transactions

variable {c c₀ : Chain} {pid : Pubkey} {prog : SvmProgram} {metas : List TxAccMeta}
  {signers : List Pubkey} {ix : ByteArray} {t : SvmState} {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {guard : ByteArray → Prop}

local notation "Step" => ProgramAgaveStep pid prog isOffCurve isProgPda allowedSigners allowedInboundPdas guard
local notation "Trace" => ProgramAgaveTrace pid prog isOffCurve isProgPda allowedSigners allowedInboundPdas guard

/-- Lift a successful handler execution to the Agave target transaction that commits it. -/
theorem agaveStep_of_exec (bounds : AgaveTxBounds c metas signers ix)
    (signed : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (run : prog ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t) :
    Step c (commitTx c metas signers t) signers :=
  TxCommitFrame.AgaveConstructiveStep.target_of_ok
    (mkStrictBundle (k := 0) bounds (Nat.zero_le _) (fun i => Fin.elim0 i)) signed run

/-- Append a successful handler execution to an existing Agave trace. -/
theorem agaveTrace_snoc_of_exec (trace : Trace c₀ c) (bounds : AgaveTxBounds c metas signers ix)
    (signed : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (run : prog ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t) :
    Trace c₀ (commitTx c metas signers t) :=
  trace.step (agaveStep_of_exec bounds signed run)

end Transactions

/-- Execute registered actions, then try the memory, Agave and typed-record closers. -/
syntax "svm_fwd_run" (" using " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| svm_fwd_run) =>
    `(tactic| (svm_fwd; all_goals try solve
      | svm_frame_close
      | svm_agave_close
      | svm_struct_update))
  | `(tactic| svm_fwd_run using [$rules,*]) =>
    `(tactic| (svm_fwd using [$rules,*]; all_goals try solve
      | svm_frame_close
      | svm_agave_close
      | svm_struct_update))

/-- Execute and commit a target transaction, with dirty-slot or clean-account readback. -/
macro "svm_constructive_tx " b:term : tactic =>
  `(tactic| svm_tx_step $b)

macro "svm_constructive_tx " b:term " using " "[" rules:term,* "]" : tactic =>
  `(tactic| svm_tx_step $b using [$rules,*])

open Lean in
private def bundleBeforeDirty := Parser.withForbidden "dirty" Parser.termParser

macro (priority := high) "svm_constructive_tx " b:bundleBeforeDirty &" dirty " slots:term : tactic =>
  `(tactic| svm_tx_step $(⟨b.raw⟩):term dirty $slots)

macro (priority := high) "svm_constructive_tx " b:bundleBeforeDirty &" dirty " slots:term
    " using " "[" rules:term,* "]" : tactic =>
  `(tactic| svm_tx_step $(⟨b.raw⟩):term dirty $slots using [$rules,*])

/-- Assemble an Agave trace from successive certified target steps. -/
macro "svm_constructive_tx " "[" steps:term,+ "]" : tactic => do
  let steps := steps.getElems
  let mut trace ← `(ProgramAgaveTrace.single $(steps[0]!))
  for step in steps.toList.drop 1 do
    trace ← `(ProgramAgaveTrace.step $trace $step)
  `(tactic| exact $trace)

macro "svm_constructive_tx" " from " bounds:term "," signed:term "," run:term : tactic =>
  `(tactic| first
    | exact agaveStep_of_exec $bounds $signed $run
    | exact ProgramAgaveTrace.single (agaveStep_of_exec $bounds $signed $run)
    | exact agaveTrace_snoc_of_exec (by assumption) $bounds $signed $run)

namespace SelfTest

open Lean Elab Tactic in
local elab "check_forward_budget " label:str limit:num proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ limit.getNat * 1000 then
    throwError "{label.getString} used {used / 1000} heartbeats (limit {limit.getNat})"
  logInfo m!"{label.getString}: {used / 1000} heartbeats"

private def balanceHandler (owner : AccountView) (p : Ptr) : SolanaM UInt64 := do
  requireSigner owner
  let current ← loadU64 p 0
  let next ← checkedAdd64 current 1
  storeU64 p 0 next
  let _ ← loadU64 p 8
  let _ ← loadU64 p 16
  let _ ← loadU64 p 24
  let _ ← loadU64 p 32
  let _ ← loadU64 p 40
  let _ ← loadU64 p 48
  let _ ← loadU64 p 56
  let _ ← loadU64 p 64
  let _ ← loadU64 p 72
  let _ ← loadU64 p 80
  let _ ← loadU64 p 88
  let _ ← loadU64 p 96
  let _ ← loadU64 p 104
  let _ ← loadU64 p 112
  let _ ← loadU64 p 120
  let _ ← loadU64 p 128
  let _ ← loadU64 p 136
  let _ ← loadU64 p 144
  let _ ← loadU64 p 152
  let _ ← loadU64 p 160
  loadU64 p 0

private theorem twentyFiveActions (owner : AccountView) (p : Ptr) (s : SvmState)
    (signer : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0)
    (fits : (s.readU64 (p + 0)).toNat + (1 : UInt64).toNat < 2 ^ 64)
    (span : (p + 0).toNat + 8 ≤ 2 ^ 64) :
    ∃ t, balanceHandler owner p s = .ok (s.readU64 (p + 0) + 1) t ∧
      t.readU64 p = s.readU64 (p + 0) + 1 := by
  check_forward_budget "25-action constructive handler" 15000
    svm_fwd_run

private def signedTransferHandler (token src mint dst auth : AccountView)
    (amount : UInt64) (dec : UInt8) (tag : UInt32) (seed : Ptr) (bump : UInt8) : SvmProgram := fun _ => do
  requireWritable src
  requireWritable dst
  let _ ← loadU64 src.dataPtr 0
  let _ ← loadU64 src.dataPtr 8
  let _ ← loadU64 src.dataPtr 16
  let _ ← loadU64 dst.dataPtr 0
  let _ ← loadU64 dst.dataPtr 8
  let _ ← loadU64 dst.dataPtr 16
  let _ ← loadU64 mint.dataPtr 0
  let _ ← loadU64 mint.dataPtr 8
  let _ ← loadU64 mint.dataPtr 16
  let _ ← loadU8 src.dataPtr 100
  let _ ← loadU8 src.dataPtr 101
  let _ ← loadU8 src.dataPtr 102
  let _ ← loadU8 src.dataPtr 103
  let _ ← loadU8 dst.dataPtr 100
  let _ ← loadU8 dst.dataPtr 101
  let _ ← loadU8 dst.dataPtr 102
  let actual ← loadU8 mint.dataPtr 44
  SolanaM.require (actual == dec) Err.invalidAccountData
  CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump

private theorem signedTransferCommit {c : Chain} {metas : List TxAccMeta} {ix : ByteArray} {pid : Pubkey}
    {token src mint dst auth : AccountView} {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (bounds : AgaveTxBounds c metas [] ix)
    (signed : ∀ key ∈ ([] : List Pubkey), (fun _ : Pubkey => True) key ∧ ¬ (fun _ : Pubkey => False) key)
    (input : TransferInputs (serializeTx c metas [] ix pid) token src mint dst auth amount dec)
    (wSrc : (serializeTx c metas [] ix pid).readU8 (src + ABI.accIsWritableOffset) ≠ 0)
    (wDst : (serializeTx c metas [] ix pid).readU8 (dst + ABI.accIsWritableOffset) ≠ 0)
    (room : StackRoom (serializeTx c metas [] ix pid) 449) (seedSpan : inAccMem seed 32)
    (callerLen : (serializeTx c metas [] ix pid).callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey (serializeTx c metas [] ix pid) seed) bump)
      (serializeTx c metas [] ix pid).callerProgramId =
      pubkeyToBytes (accKey (serializeTx c metas [] ix pid) auth))
    (offCurve : ConcreteIsOffCurvePda (accKey (serializeTx c metas [] ix pid) auth)) :
    ∃ t, ProgramAgaveStep pid (signedTransferHandler token src mint dst auth amount dec tag seed bump)
      (fun _ => False) (fun _ => False) (fun _ => True) (fun _ => False) (fun _ => True)
      c (commitTx c metas [] t) [] ∧
      signedTransferHandler token src mint dst auth amount dec tag seed bump ACC_MEM_LO
        (serializeTx c metas [] ix pid) = .ok () t ∧
      splBalance t dst = splBalance (serializeTx c metas [] ix pid) dst + amount := by
  check_forward_budget "20 handler actions, signed SPL CPI and Agave commit" 20000
    have mintDecimals : ((serializeTx c metas [] ix pid).readU8 (mint.dataPtr + 44) == dec) = true :=
      beq_iff_eq.mpr input.mintDecimals
    have run : ∃ t, signedTransferHandler token src mint dst auth amount dec tag seed bump ACC_MEM_LO
        (serializeTx c metas [] ix pid) = .ok () t ∧
        splBalance t dst = splBalance (serializeTx c metas [] ix pid) dst + amount := by
      svm_fwd_run
    obtain ⟨t, exec, balance⟩ := run
    exact ⟨t, agaveStep_of_exec bounds signed exec, exec, balance⟩

/-- Positive regression (Grok R109 High): `auth` equal to the `src` view is a legal SPL shape,
because the authority is not size-checked, so the general success theorem still applies and
`authCanonical` confirms the alias really is the same view. Arbitrary trailing accounts are
extra state slots outside the fixed four-account CPI, so they cannot enter the premises. -/
private theorem signedTransferGeneral_srcAuthAlias
    {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (alias : auth = src) (trailers : List AccountView)
    (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) :
    ∃ t,
      CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
      TransferPost src dst amount s t := by
  have _ : auth = src := input.authCanonical.1 (congrArg (accKey s) alias)
  have _ := trailers
  exact tokenTransferCheckedSigned_exec_ok_general input room seedSpan callerLen pda offCurve

/-- Negative regression (Grok R109 High): `TransferInputsGeneral` rejects a `src`/`mint` key
alias. The alias cannot serve as the structure's own `srcMintDistinct` witness, and the field
refutes the aliased configuration outright. -/
example {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (input : TransferInputsGeneral s token src mint dst auth amount decimals)
    (alias : accKey s src = accKey s mint) : False := by
  fail_if_success
    have rebuilt : TransferInputsGeneral s token src mint dst auth amount decimals :=
      { input with srcMintDistinct := alias }
  exact input.srcMintDistinct alias

/-- Negative regression (Grok R109 Medium): an overlapping `mint = src + 8` is rejected. The
overlap equation cannot serve as the structure's `srcMintDisjoint` witness, and the
disjointness field refutes the overlap arithmetically (the `src` slot fits without wrapping). -/
example {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {decimals : UInt8}
    (input : TransferInputsGeneral s token src mint dst auth amount decimals)
    (hOvl : mint = src + 8) : False := by
  fail_if_success
    have rebuilt : TransferInputsGeneral s token src mint dst auth amount decimals :=
      { input with srcMintDisjoint := hOvl }
  have hd := input.srcMintDisjoint
  rw [hOvl] at hd
  simp only [spansDisjoint] at hd
  have noWrap : (src + 8).toNat = src.toNat + 8 :=
    u64_add_toNat_noWrap (by
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hSpan := input.sourceSpan.2
      omega)
  rw [noWrap] at hd
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h170 : (170 : UInt64).toNat = 170 := rfl
  rw [h253, h170] at hd
  have contra : False := by
    rcases hd with hLeft | hRight
    · omega
    · omega
  exact contra

example {s : SvmState} {token src mint dst auth : AccountView}
    {amount : UInt64} {dec bump : UInt8} {tag : UInt32} {seed : Ptr}
    (input : TransferInputsGeneral s token src mint dst auth amount dec)
    (_alias : accKey s src = accKey s mint) (room : StackRoom s 449) (seedSpan : inAccMem seed 32)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (pda3SeedsBytes tag (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (offCurve : ConcreteIsOffCurvePda (accKey s auth)) : True := by
  have _ := input
  have _ := room
  have _ := seedSpan
  have _ := callerLen
  have _ := pda
  have _ := offCurve
  fail_if_success
    have : ∃ t,
        CPI.tokenTransferCheckedSigned token src mint dst auth amount dec tag seed bump s = .ok () t ∧
        TransferPost src dst amount s t := by
      exact tokenTransferCheckedSigned_exec_ok input room seedSpan callerLen pda offCurve
  trivial

end SelfTest

end LeanSVM.Verify.ConstructiveAuto

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ConstructiveAuto."

import LeanSVM.Verify.AccountFrameAuto
import LeanSVM.Verify.DispatchAuto
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.TypedCpiExt
import LeanSVM.Token2022

/-! Verification of the C ABI at the boundary between a caller and a CPI handler. -/

namespace LeanSVM.Verify.CpiInvokeAuto

open LeanSVM AccountFrameAuto MathSpecs DispatchAuto

abbrev MetaEntry := AccountView × UInt8 × UInt8

/-- Meta indices index the instruction. Each key selects the first matching caller info. -/
def cpiMetaInfo (mem : Ptr → UInt8) (inv : CpiInvocation) (i : Nat) : Option CpiAccountInfo :=
  (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]?.bind fun m => resolveCpiInfo mem inv m.pubkeyPtr

/-- The caller info and the two privilege checks for an instruction meta. -/
structure CpiMetaSpec (mem : Ptr → UInt8) (inv : CpiInvocation) (i : Nat)
    (m : CpiAccountMeta) (info : CpiAccountInfo) : Prop where
  resolved : cpiMetaInfo mem inv i = some info
  member : info ∈ inv.infos
  key : memReadPubkey mem info.keyPtr = memReadPubkey mem m.pubkeyPtr
  writable : m.isWritable = true → info.isWritable = true
  signer : m.isSigner = true → info.isSigner = true ∨
    cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = true
  writeAllowed : m.isWritable = true → cpiMetaAllowsWrite mem inv info = true
  signAllowed : m.isSigner = true → cpiMetaAllowsSign mem inv info = true

theorem resolveMeta {mem : Ptr → UInt8} {inv : CpiInvocation} {i : Nat} {m : CpiAccountMeta}
    (valid : cpiPrivilegesValid mem inv = true)
    (atIndex : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]? = some m) :
    ∃ info, cpiMetaInfo mem inv i = some info ∧ CpiMetaSpec mem inv i m info := by
  obtain ⟨_, _, _, nonnull, infos, resolved, priv⟩ := (cpiMetasResolveOk_eq_true_iff mem inv).mp valid
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp atIndex
  have hr : i < infos.length := by
    rwa [resolveCpiInfos_length resolved, ← decodeCpiMetas_length mem inv.metasPtr inv.metasLen.toNat]
  have found := resolveCpiInfos_getElem resolved hi hr
  have rights := priv i hi hr
  rw [eq] at found rights
  have lookup : cpiMetaInfo mem inv i = some infos[i] := by rw [cpiMetaInfo, atIndex]; exact found
  obtain ⟨member, key⟩ := cpi_find_some_mem_and_key _ _ _ _ found
  have writable (w : m.isWritable = true) : infos[i].isWritable = true := by
    simpa only [w, Bool.not_true, Bool.false_or] using rights.1
  have auth (sg : m.isSigner = true) : (infos[i].isSigner ||
      cpiSignedBySeeds mem inv.callerProgramId infos[i].keyPtr inv.seedsPtr inv.seedsLen) = true := by
    simpa only [sg, Bool.not_true, Bool.false_or] using rights.2
  have len : inv.metasLen ≠ 0 := by
    intro hz
    rw [decodeCpiMetas_length, hz] at hi
    exact Nat.not_lt_zero _ hi
  have l := beq_false_of_ne len
  have p := beq_false_of_ne (nonnull len)
  have same := (memEq32_iff_memReadPubkey ..).mpr key
  refine ⟨_, lookup, lookup, member, key, writable, fun sg => by simpa only [Bool.or_eq_true] using auth sg, ?_, ?_⟩
  · intro w
    apply cpiCalleeIsWritable_implies_cpiMetaAllowsWrite mem inv i
    simp only [cpiCalleeIsWritable, writable w, l, p, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, atIndex, w, same, Bool.and_self]
  · intro sg
    apply cpiCalleeIsSigner_implies_cpiMetaAllowsSign mem inv i
    simp only [cpiCalleeIsSigner, l, p, Bool.false_or, Bool.false_eq_true, ↓reduceIte, atIndex, sg,
      same, auth sg, Bool.and_self]

/-- The successful proposal is deterministic, even for an opaque external program. -/
abbrev proposal (call : CpiCallArgs) (s : SvmState) := (s.cpiHandler s.mem (call.inv s)).2

def writableByte (call : CpiCallArgs) (s : SvmState) (p : Ptr) : Prop :=
  cpiAddrWritable s.mem (proposal call s) (call.inv s) p = true

/-- A contract on the actual handler input and its proposed bytes. -/
def CpiContract (handler : VerifyCpiHandler) (Pre : (Ptr → UInt8) → CpiInvocation → Prop)
    (Post : (Ptr → UInt8) → (Ptr → UInt8) → CpiInvocation → Prop) : Prop :=
  ∀ mem inv next, handler mem inv = (0, next) → Pre mem inv → Post mem next inv

structure SignedCpiCallSpec (call : CpiCallArgs) (s t : SvmState) : Prop where
  run : CpiStep call 0 s t
  success : s.cpiHandler s.mem (call.inv s) = (0, proposal call s)
  privileges : cpiPrivilegesValid s.mem (call.inv s) = true
  writeback : ∀ p, t.mem p =
    if cpiAddrWritable s.mem (proposal call s) (call.inv s) p then proposal call s p else s.mem p
  frame : StepFrame (writableByte call s) 0 s t
  trace : t.cpiTrace = s.cpiTrace ++ [call.inv s]

theorem signedCall_of_run {call : CpiCallArgs} {s t : SvmState} (run : CpiStep call 0 s t) :
    SignedCpiCallSpec call s t := by
  obtain ⟨_, _, valid, next, ok, sp, _, _, slot, commit⟩ := sysInvokeSignedC_ok0_elim
    call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s t run
  have proposed : proposal call s = next := congrArg Prod.snd ok
  change s.cpiHandler s.mem (call.inv s) = (0, next) at ok
  change ∀ p, t.mem p = if cpiAddrWritable s.mem next (call.inv s) p then next p else s.mem p at commit
  rw [← proposed] at ok commit
  refine ⟨run, ok, valid, commit, ⟨?_, ?_, slot⟩, run.cpiTrace_spec.1 rfl⟩
  · intro p outside
    exact (commit p).trans (ite_eq_right fun hw => outside (Or.inr hw))
  · unfold StackStep
    rw [sp]
    exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩

theorem SignedCpiCallSpec.lift {call : CpiCallArgs} {s t : SvmState} {Pre Post}
    (h : SignedCpiCallSpec call s t) (contract : CpiContract s.cpiHandler Pre Post)
    (pre : Pre s.mem (call.inv s)) : Post s.mem (proposal call s) (call.inv s) :=
  contract _ _ _ h.success pre

/-- Every escalated signer identifies a validated group in the actual signer array. -/
theorem CpiMetaSpec.pda {s : SvmState} {call : CpiCallArgs} {i m info}
    (entry : CpiMetaSpec s.mem (call.inv s) i m info) (sg : m.isSigner = true) (ns : info.isSigner = false) :
    ∃ bytes ∈ CpiCallSpec.decodedSignerSeeds call s,
      pdaDerive bytes s.callerProgramId = pubkeyToBytes (readPubkey s info.keyPtr) ∧
      Ed25519.isOffCurveBytes (pdaDerive bytes s.callerProgramId) = true := by
  have valid := (entry.signer sg).resolve_left (by rw [ns]; decide)
  rw [CpiCallSpec.signedBySeeds_eq_any_decoded] at valid
  obtain ⟨bytes, member, checks⟩ := List.any_eq_true.mp valid
  simp only [Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨digest, curve⟩ := checks
  exact ⟨bytes, member, digest.trans (memReadBytes_32_eq_pubkeyToBytes ..), curve⟩

/-- Layout shared by the list builder and the call-site proofs. -/
def callArgs (buf : Ptr) (entries : List MetaEntry) (views : List AccountView) (groups count : Ptr) : CpiCallArgs :=
  ⟨buf, buf + UInt64.ofNat (40 + 16 * entries.length), UInt64.ofNat views.length, groups, count⟩

/-- Write caller infos first so all flags and lengths come from the caller's original headers. -/
def marshal (call : CpiCallArgs) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) : SolanaM Unit := do
  writeInfosList call.infosPtr views
  writeMetasList (call.ixPtr + 40) entries
  CPI.writeInstruction call.ixPtr program.keyPtr (call.ixPtr + 40) (UInt64.ofNat entries.length) ix.ptr ix.len

/-- Reserve a fixed stack frame for the two independent arrays and the 40-byte header. -/
@[inline] def invokeSigned (reserve : UInt64) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) (groups count : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc reserve
  let call := callArgs buf entries views groups count
  marshal call program ix entries views
  let rc ← sysInvokeSignedC buf call.infosPtr call.infosLen groups count
  SolanaM.require (rc == 0) rc

/-- Specialize the marshaler to literal account lists for the scalar sBPF backend.
The generated action is definitionally equal to `invokeSigned` with the exact reservation. -/
syntax "svm_invoke_signed " term:arg term:arg &" metas " "[" ("(" term "," term "," term ")"),* "]"
  &" infos " "[" term,* "]" &" seeds " term:arg term:arg : term

open Lean in
macro_rules
  | `(svm_invoke_signed $prog $ix metas [$[($acc, $wr, $sg)],*] infos [$views,*] seeds $groups $count) => do
    let nm := acc.size
    let nv := views.getElems.size
    let natLit := fun n => (⟨Syntax.mkNumLit (toString n)⟩ : Term)
    let mut infoWrites := #[]
    let mut ip ← `(infos)
    for view in views.getElems do
      infoWrites := infoWrites.push (← `(CPI.writeAccountInfo $ip $view))
      ip ← `($ip + 56)
    let mut metaWrites := #[]
    let mut mp ← `(metasPtr)
    for a in acc, w in wr, signer in sg do
      metaWrites := metaWrites.push (← `(CPI.writeMeta $mp $a $w $signer))
      mp ← `($mp + 16)
    let mut infosAction ← `(pure ())
    for write in infoWrites.reverse do infosAction ← `($write >>= fun _ => $infosAction)
    let mut metasAction ← `(pure ())
    for write in metaWrites.reverse do metasAction ← `($write >>= fun _ => $metasAction)
    `(do
      let buf ← stackAlloc $(natLit (40 + 16 * nm + 56 * nv))
      let infos := buf + $(natLit (40 + 16 * nm))
      let metasPtr := buf + 40
      let payload : ByteSlice := $ix
      (do
        ($infosAction)
        ($metasAction)
        CPI.writeInstruction buf (AccountView.keyPtr $prog) metasPtr $(natLit nm) payload.ptr payload.len)
      let rc ← sysInvokeSignedC buf infos $(natLit nv) $groups $count
      SolanaM.require (rc == 0) rc)

/-- The original values, the marshalled instruction, and the stack boundary for untouched input bytes. -/
structure CpiInvokeSpec (s u : SvmState) (call : CpiCallArgs) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) : Prop where
  programPtr : (call.inv u).progKeyPtr = program.keyPtr
  dataPtr : (call.inv u).dataPtr = ix.ptr
  dataLen : (call.inv u).dataLen = ix.len
  metas : decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat = expectedCpiMetasList entries
  infos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr views
  infosEnd : call.infosPtr.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat
  above : ∀ p, s.stackSp.toNat ≤ p.toNat → u.mem p = s.mem p
  handler : u.cpiHandler = s.cpiHandler
  caller : u.callerProgramId = s.callerProgramId
  trace : u.cpiTrace = s.cpiTrace

private theorem metas_trace (p : Ptr) (es : List MetaEntry) : PreservesCpiTrace (writeMetasList p es) := by
  induction es generalizing p with
  | nil => exact PreservesCpiTrace.pure ()
  | cons e es ih =>
    exact PreservesCpiTrace.bind (fun _ _ _ run => by cases run; rfl) fun _ => ih (p + 16)

private theorem infos_trace (p : Ptr) (as : List AccountView) : PreservesCpiTrace (writeInfosList p as) := by
  induction as generalizing p with
  | nil => exact PreservesCpiTrace.pure ()
  | cons a as ih =>
    exact PreservesCpiTrace.bind (fun _ _ _ run => by cases run; rfl) fun _ => ih (p + 56)

private theorem infos_stack (s : SvmState) (buf p : Ptr) (views : List AccountView) :
    expectedCpiInfosList { s with stackSp := buf } p views = expectedCpiInfosList s p views := by
  induction views generalizing p with
  | nil => rfl
  | cons a rest ih => exact congrArg (expectedCpiInfo s p a :: ·) (ih (p + 56))

private theorem marshal_spec {s u : SvmState} {buf groups count : Ptr}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (top : buf.toNat + 40 + 16 * entries.length + 56 * views.length ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (run : marshal (callArgs buf entries views groups count) program ix entries views
      { s with stackSp := buf } = .ok () u) :
    CpiInvokeSpec s u (callArgs buf entries views groups count) program ix entries views ∧
      u.stackSp = buf ∧ u.slot = s.slot := by
  obtain ⟨⟨⟩, v, infos, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, w, metas, instr⟩ := (bind_ok_iff ..).mp run
  let ap := buf + UInt64.ofNat (40 + 16 * entries.length)
  let mp := buf + 40
  have limit := s.stackSp.toNat_lt
  have lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have A : ap.toNat = buf.toNat + (40 + 16 * entries.length) := u64_add_ofNat_toNat_noWrap (by omega)
  have M : mp.toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have en : (UInt64.ofNat entries.length).toNat = entries.length := Nat.mod_eq_of_lt (by omega)
  have vn : (UInt64.ofNat views.length).toNat = views.length := Nat.mod_eq_of_lt (by omega)
  obtain ⟨vs, vh, vc, _, vt, vi, vf⟩ :=
    writeInfosList_ok_spec views ap { s with stackSp := buf } v (by omega) headers infos
  obtain ⟨ws, wh, wc, _, wt, wm, wf⟩ := writeMetasList_ok_spec entries mp v w (by omega) metas
  obtain ⟨us, uh, uc, _, pk, mptr, num, dp, dl, uf⟩ :=
    writeInstruction_ok_spec buf program.keyPtr mp _ ix.ptr ix.len w u (by omega) instr
  have slot : u.slot = w.slot := by cases instr; rfl
  have tr : u.cpiTrace = w.cpiTrace := by cases instr; rfl
  have vu := infos_trace ap views _ _ _ infos
  have preserve (p : Ptr) (h : s.stackSp.toNat ≤ p.toNat) : u.mem p = s.mem p :=
    (uf p fun hx => by unfold inSpanNat at hx; omega).trans
      ((wf p fun hx => by unfold inSpanNat at hx; omega).trans (vf p fun hx => by unfold inSpanNat at hx; omega))
  refine ⟨⟨pk, dp, dl, ?_, ?_, (by change ap.toNat + 56 * views.length ≤ _; omega), preserve,
    uh.trans (wh.trans vh), uc.trans (wc.trans vc), tr.trans ((metas_trace mp entries _ _ _ metas).trans vu)⟩,
    us.trans (ws.trans vs), slot.trans (wt.trans vt)⟩
  · change decodeCpiMetas u.mem (u.readU64 (buf + 8)) (u.readU64 (buf + 16)).toNat = _
    rw [mptr, num, en]
    exact (decodeCpiMetas_congr mp _ (by omega) fun x hx =>
      uf x fun hx' => by unfold inSpanNat at hx hx'; omega).trans wm
  · change decodeCpiInfos u.mem ap (UInt64.ofNat views.length).toNat = _
    rw [vn]
    apply Eq.trans _ (vi.trans (infos_stack s buf ap views))
    apply decodeCpiInfos_congr ap _ (by omega)
    intro x hx
    exact (uf x fun hx' => by unfold inSpanNat at hx hx'; omega).trans
      (wf x fun hx' => by unfold inSpanNat at hx hx'; omega)

/-- One application peels allocation, both arrays, the instruction header, the syscall, and its rc guard. -/
theorem invokeSigned_spec {reserve : UInt64} {s t : SvmState} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (headers : ∀ a ∈ views, ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64)
    (run : invokeSigned reserve program ix entries views groups count s = .ok () t) :
    let buf := s.stackSp - reserve
    let call := callArgs buf entries views groups count
    ∃ u, marshal call program ix entries views { s with stackSp := buf } = .ok () u ∧
      CpiInvokeSpec s u call program ix entries views ∧ SignedCpiCallSpec call u t ∧
      StepFrame (writableByte call u) reserve.toNat s t := by
  intro buf call
  obtain ⟨p, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, size, _, _⟩ := HandlerAuto.stackAlloc_buf aligned room.1 alloc
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [aligned] at hp
  subst p
  obtain ⟨⟨⟩, u, prep, invoke⟩ := (bind_ok_iff ..).mp run
  have sys : CpiStep call 0 u t := cpi_require_rc0_elim (err := id) invoke
  have ⟨wire, sp, slot⟩ := marshal_spec (s := s) (by omega) room.2 headers prep
  have result := signedCall_of_run sys
  refine ⟨u, prep, wire, result, ⟨?_, ?_, result.frame.slotEq.trans slot⟩⟩
  · intro x outside
    have above : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
    exact (result.frame.mem x fun h => h.elim (fun h => by rw [sp] at h; omega)
      (fun hw => outside (Or.inr hw))).trans (wire.above x above)
  · have hs := result.frame.stack
    unfold StackStep at hs ⊢
    rw [sp] at hs
    omega

/-- A subrange of the caller's instruction slice, with its byte offset checked before pointer arithmetic. -/
structure IxField (ix : ByteSlice) (off : UInt64) (width : Nat) : Prop where
  fits : off.toNat + width ≤ ix.len.toNat
  noWrap : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64

namespace CpiInvokeSpec

variable {s u : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
  {entries : List MetaEntry} {views : List AccountView} (h : CpiInvokeSpec s u call program ix entries views)
  (live : s.stackSp.toNat ≤ ix.ptr.toNat) {off : UInt64}

include h live

private theorem fieldRange {n : Nat} (f : IxField ix off n) (pos : 0 < n) :
    (ix.ptr + off).toNat + n ≤ 2 ^ 64 ∧ ∀ x, inSpanNat (ix.ptr + off) n x → u.mem x = s.mem x := by
  obtain ⟨fits, nw⟩ := f
  have addr := u64_add_toNat_noWrap (a := ix.ptr) (b := off) (by omega)
  exact ⟨by omega, fun x hx => h.above x (by unfold inSpanNat at hx; omega)⟩

theorem readU8 (f : IxField ix off 1) :
    u.readU8 ((call.inv u).dataPtr + off) = s.readU8 (ix.ptr + off) := by
  rw [h.dataPtr]
  exact readU8_eq_of_memEqRange (h.fieldRange live f (by decide)).2

theorem readU32 (f : IxField ix off 4) :
    memReadU32 u.mem ((call.inv u).dataPtr + off) = s.readU32 (ix.ptr + off) := by
  rw [h.dataPtr]
  have ⟨nw, agree⟩ := h.fieldRange live f (by decide)
  exact readU32_eq_of_memEqRange nw agree

theorem readU64 (f : IxField ix off 8) :
    memReadU64 u.mem ((call.inv u).dataPtr + off) = s.readU64 (ix.ptr + off) := by
  rw [h.dataPtr]
  have ⟨nw, agree⟩ := h.fieldRange live f (by decide)
  exact readU64_eq_of_memEqRange nw agree

theorem readPubkey (f : IxField ix off 32) :
    memReadPubkey u.mem ((call.inv u).dataPtr + off) = Verify.readPubkey s (ix.ptr + off) := by
  rw [h.dataPtr]
  have ⟨nw, agree⟩ := h.fieldRange live f (by decide)
  exact readPubkey_eq_of_memEqRange nw agree

omit h live in
private theorem bytesEq (s : SvmState) (p : Ptr) : ∀ n, memReadBytes s.mem p n = s.readBytes p n
  | 0 => rfl
  | n + 1 => congrArg (s.mem p :: ·) (bytesEq s (p + 1) n)

theorem readBytes {n : Nat} (f : IxField ix off n) :
    memReadBytes u.mem ((call.inv u).dataPtr + off) n = s.readBytes (ix.ptr + off) n := by
  rw [h.dataPtr, bytesEq]
  cases n with
  | zero => rfl
  | succ n =>
    have ⟨nw, agree⟩ := h.fieldRange live f (Nat.zero_lt_succ _)
    exact SvmState.readBytes_eq_of_mem_eq _ _ _ _ nw fun x l r => agree x ⟨l, r⟩

end CpiInvokeSpec

/-- Lookup in the original view list, in caller order, using the keys at invocation time. -/
theorem CpiInvokeSpec.metaInfo {s u call program ix entries views}
    (wire : CpiInvokeSpec s u call program ix entries views) (i : Nat) :
    cpiMetaInfo u.mem (call.inv u) i = (expectedCpiMetasList entries)[i]?.bind fun m =>
      resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s call.infosPtr views) (memReadPubkey u.mem m.pubkeyPtr) := by
  simp only [cpiMetaInfo, wire.metas, resolveCpiInfo, wire.infos]

/-- Caller-owned seed descriptors and their backing bytes survive a fresh stack allocation. -/
inductive SeedTable (s : SvmState) : Ptr → List ByteSlice → Prop where
  | nil (p) : SeedTable s p []
  | cons {p part rest} (tableLive : s.stackSp.toNat ≤ p.toNat) (tableEnd : p.toNat + 16 ≤ 2 ^ 64)
      (ptr : s.readU64 p = part.ptr) (len : s.readU64 (p + 8) = part.len)
      (live : s.stackSp.toNat ≤ part.ptr.toNat) (endPtr : part.ptr.toNat + part.len.toNat ≤ 2 ^ 64)
      (tail : SeedTable s (p + 16) rest) : SeedTable s p (part :: rest)

/-- Concatenate slices in runtime order, including any final one-byte bump. -/
def seedBytes (s : SvmState) (parts : List ByteSlice) : List UInt8 :=
  parts.flatMap fun part => s.readBytes part.ptr part.len.toNat

private theorem readAbove64 {s u : SvmState} {p : Ptr}
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (lo : s.stackSp.toNat ≤ p.toNat) (nw : p.toNat + 8 ≤ 2 ^ 64) : u.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange nw fun x hx => agree x (Nat.le_trans lo hx.1)

theorem SeedTable.decoded {s u : SvmState} {p : Ptr} {parts : List ByteSlice} {bytes}
    (table : SeedTable s p parts) (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (ok : decodeSignerSeedGroup u.mem p parts.length = some bytes) : bytes = seedBytes s parts := by
  induction table generalizing bytes with
  | nil => exact (Option.some.inj ok).symm
  | @cons p part rest lo nw ptr len live endPtr _ ih =>
    have at8 : (p + 8).toNat = p.toNat + 8 := u64_add_ofNat_toNat_noWrap (a := p) (k := 8) (by omega)
    have p0 := (readAbove64 agree lo (by omega)).trans ptr
    have p8 := (readAbove64 (p := p + 8) agree (by omega) (by omega)).trans len
    simp only [List.length_cons, decodeSignerSeedGroup, memReadU64_eq_readU64, p0, p8] at ok
    split at ok
    · contradiction
    · cases ht : decodeSignerSeedGroup u.mem (p + 16) rest.length with
      | none => rw [ht] at ok; contradiction
      | some tail =>
        rw [ht] at ok
        obtain rfl := Option.some.inj ok
        change _ = s.readBytes part.ptr part.len.toNat ++ seedBytes s rest
        rw [ih ht, CpiInvokeSpec.bytesEq]
        exact congrArg (· ++ seedBytes s rest) (SvmState.readBytes_eq_of_mem_eq _ _ _ _ endPtr
          fun x low _ => agree x (Nat.le_trans live low))

theorem seedBytes_key_bump (s : SvmState) (key bump : Ptr) :
    seedBytes s [⟨key, 32⟩, ⟨bump, 1⟩] = pubkeyToBytes (readPubkey s key) ++ [s.readU8 bump] :=
  congrArg (· ++ [s.readU8 bump]) ((CpiInvokeSpec.bytesEq s key 32).symm.trans (memReadBytes_32_eq_pubkeyToBytes ..))

/-- A single external signer-group record referencing a caller-owned seed table. -/
structure SignerGroup (s : SvmState) (group : Ptr) (parts : List ByteSlice) : Prop where
  live : s.stackSp.toNat ≤ group.toNat
  noWrap : group.toNat + 16 ≤ 2 ^ 64
  count : (s.readU64 (group + 8)).toNat = parts.length
  table : SeedTable s (s.readU64 group) parts

theorem SeedTable.derives {s u : SvmState} {group key p : Ptr} {parts} (table : SeedTable s p parts)
    (ptr : u.readU64 group = p) (count : (u.readU64 (group + 8)).toNat = parts.length)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (signed : cpiSignedBySeeds u.mem u.callerProgramId key group 1 = true) :
    pdaDerive (seedBytes s parts) u.callerProgramId = pubkeyToBytes (readPubkey u key) ∧
      ConcreteIsOffCurvePda (readPubkey u key) := by
  refine ⟨?_, cpiSignedBySeeds_implies_offCurve signed⟩
  unfold cpiSignedBySeeds at signed
  split at signed
  · contradiction
  · change cpiSignedBySeedsLoop u.mem u.callerProgramId key group (0 + 1) = true at signed
    simp only [cpiSignedBySeedsLoop, Bool.or_false] at signed
    split at signed
    · contradiction
    · split at signed
      · contradiction
      · rename_i bytes decoded
        simp only [Bool.and_eq_true, beq_iff_eq] at signed
        rw [memReadU64_eq_readU64, memReadU64_eq_readU64, ptr, count] at decoded
        rw [← table.decoded agree decoded]
        exact signed.1.trans (memReadBytes_32_eq_pubkeyToBytes ..)

theorem SignerGroup.derives {s u : SvmState} {group key : Ptr} {parts} (g : SignerGroup s group parts)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (signed : cpiSignedBySeeds u.mem u.callerProgramId key group 1 = true) :
    pdaDerive (seedBytes s parts) u.callerProgramId = pubkeyToBytes (readPubkey u key) ∧
      ConcreteIsOffCurvePda (readPubkey u key) := by
  obtain ⟨lo, nw, count, table⟩ := g
  have at8 : (group + 8).toNat = group.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  apply table.derives (readAbove64 agree lo (by omega)) _ agree signed
  rw [readAbove64 (p := group + 8) agree (by omega) (by omega), count]

namespace SystemProgram

/-- Encode the 52-byte System CreateAccount instruction, including the complete owner key. -/
@[inline] def writeCreateData (p : Ptr) (lamports space : UInt64) (owner : Ptr) : SolanaM Unit := do
  pubkeyCopy (p + 20) owner
  storeU32 p 0 0
  storeU64 p 4 lamports
  storeU64 p 12 space

@[inline] private def invokeCreate (system payer target : AccountView) (data group : Ptr) : SolanaM Unit :=
  svm_invoke_signed system ⟨data, 52⟩ metas [(payer, 1, 1), (target, 1, 1)] infos [payer, target] seeds group 1

private theorem invokeCreate_eq (system payer target : AccountView) (data group : Ptr) :
    invokeCreate system payer target data group =
      invokeSigned 184 system ⟨data, 52⟩ [(payer, 1, 1), (target, 1, 1)] [payer, target] group 1 := rfl

/-- A checked System CPI with a transaction or PDA payer and one supplied PDA signer group. -/
@[inline] def createAccount (system payer target : AccountView) (lamports space : UInt64)
    (owner group : Ptr) : SolanaM Unit := do
  CPI.checkSystemProg system
  let p ← stackAlloc 56
  writeCreateData p lamports space owner
  invokeCreate system payer target p group

end SystemProgram

private structure CreateData (s v : SvmState) (p owner : Ptr) (lamports space : UInt64) : Prop where
  opcode : v.readU32 p = 0
  amount : v.readU64 (p + 4) = lamports
  size : v.readU64 (p + 12) = space
  key : readPubkey v (p + 20) = readPubkey s owner
  outside : ∀ x, ¬ inSpanNat p 52 x → v.mem x = s.mem x
  sp : v.stackSp = s.stackSp
  slot : v.slot = s.slot
  caller : v.callerProgramId = s.callerProgramId
  handler : v.cpiHandler = s.cpiHandler
  trace : v.cpiTrace = s.cpiTrace

private theorem createData_of_run {s v : SvmState} {p owner lamports space : UInt64}
    (sep : p.toNat + 52 ≤ owner.toNat) (nw : owner.toNat + 32 ≤ 2 ^ 64)
    (run : SystemProgram.writeCreateData p lamports space owner s = .ok () v) :
    CreateData s v p owner lamports space := by
  have p4 : (p + 4).toNat = p.toNat + 4 := u64_add_ofNat_toNat_noWrap (k := 4) (by omega)
  have p12 : (p + 12).toNat = p.toNat + 12 := u64_add_ofNat_toNat_noWrap (k := 12) (by omega)
  have p20 : (p + 20).toNat = p.toNat + 20 := u64_add_ofNat_toNat_noWrap (k := 20) (by omega)
  obtain ⟨⟨⟩, a, copy, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, b, op, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, c, amt, sz⟩ := (bind_ok_iff ..).mp run
  have ha := (pubkeyCopy_ok_iff _ _ _ _ (Or.inl (by change (p + 20).toNat + 32 ≤ owner.toNat; omega))
    (by omega) nw).mp copy
  have hb := (storeU32_ok_iff ..).mp op
  rw [UInt64.add_zero] at hb
  have hc := (storeU64_ok_iff ..).mp amt
  have hv := (storeU64_ok_iff ..).mp sz
  have fa : memEqOutside a.mem s.mem (inSpan (p + 20) 32) :=
    ha ▸ fun x hx => mem_writePubkey_outside_span _ _ _ _ (by omega) hx
  have fb : memEqOutside b.mem a.mem (inSpan p 4) :=
    hb ▸ fun x hx => mem_writeU32_outside _ _ _ _ (by omega) hx
  have fc : memEqOutside c.mem b.mem (inSpan (p + 4) 8) :=
    hc ▸ fun x hx => mem_writeU64_outside_span _ _ _ _ (by omega) hx
  have fv : memEqOutside v.mem c.mem (inSpan (p + 12) 8) :=
    hv ▸ fun x hx => mem_writeU64_outside_span _ _ _ _ (by omega) hx
  have before {w r : Ptr} {wl rl : UInt64} (h : w.toNat + wl.toNat ≤ r.toNat ∨ r.toNat + rl.toNat ≤ w.toNat) :
      spansDisjoint w wl r rl := h
  have words := fun {w r : Ptr} {a b : SvmState} (fr : memEqOutside a.mem b.mem (inSpan w 8))
      (hd : spansDisjoint w 8 r 4) (bound : r.toNat + 4 ≤ 2 ^ 64) =>
    readU32_eq_of_memEqRange bound (memEqRange_of_memEqOutside_span fr hd)
  have small : (4 : UInt64).toNat = 4 := rfl
  have word : (8 : UInt64).toNat = 8 := rfl
  have key : (32 : UInt64).toNat = 32 := rfl
  refine ⟨?_, ?_, hv ▸ SvmState.readU64_writeU64_same _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [words fv (before (Or.inr (by omega))) (by omega),
      words fc (before (Or.inr (by omega))) (by omega), hb, readU32_writeU32_same]
  · exact (readU64_eq_of_memEqRange (by omega)
      (memEqRange_of_memEqOutside_span fv (before (Or.inr (by omega))))).trans
        (hc ▸ SvmState.readU64_writeU64_same _ _ _)
  · have keep {w : Ptr} {n : UInt64} {a b : SvmState} (fr : memEqOutside a.mem b.mem (inSpan w n))
        (left : w.toNat + n.toNat ≤ (p + 20).toNat) : readPubkey a (p + 20) = readPubkey b (p + 20) :=
      readPubkey_eq_of_memEqRange (by omega) (memEqRange_of_memEqOutside_span fr (Or.inl left))
    rw [keep fv (by omega), keep fc (by omega), keep fb (by omega), ha, readPubkey_writePubkey_same _ _ _ (by omega)]
  · intro x hx
    apply (fv x _).trans ((fc x _).trans ((fb x _).trans (fa x _))) <;>
      intro inside <;> apply hx <;> unfold inSpan at inside <;> unfold inSpanNat <;> omega
  all_goals rw [hv, hc, hb, ha]; rfl

abbrev AccountHeader (a : AccountView) := ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64

private theorem keyAbove {s u : SvmState} {a : AccountView} (header : AccountHeader a)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) : accKey u a = accKey s a := by
  have sep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have ⟨lo, nw⟩ := header
  have addr : a.keyPtr.toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx => agree x (by have := hx.1; omega)

/-- Identify the callee by its original caller-side program key. -/
theorem CpiInvokeSpec.programKey {s u call program ix entries views}
    (wire : CpiInvokeSpec s u call program ix entries views) (header : AccountHeader program)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) : memReadPubkey u.mem (call.inv u).progKeyPtr = accKey s program := by
  rw [wire.programPtr]
  exact keyAbove header hi wire.above

private theorem resolveViews {s u : SvmState} (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) (key : Pubkey) (ip : Ptr)
    (views : List AccountView) (headers : ∀ a ∈ views, AccountHeader a) :
    resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s ip views) key =
      resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s ip views) key := by
  induction views generalizing ip with
  | nil => rfl
  | cons a rest ih =>
    have eq := keyAbove (headers a List.mem_cons_self) hi agree
    have tail := ih (ip + 56) fun b hb => headers b (List.mem_cons_of_mem _ hb)
    unfold resolveKey at tail ⊢
    simp only [expectedCpiInfosList, List.find?_cons, tail]
    change accKey u a = accKey s a at eq
    change (match @BEq.beq Pubkey instBEqOfDecidableEq (accKey u a) key with
      | true => _ | false => _) = _
    rw [eq]
    rfl

/-- Resolve an expected meta entirely in caller memory, including duplicate and reordered infos. -/
theorem CpiInvokeSpec.lookup {s u call program ix entries views i a w sg}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ha : AccountHeader a) (headers : ∀ v ∈ views, AccountHeader v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta a w sg)) :
    cpiMetaInfo u.mem (call.inv u) i =
      resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s a) := by
  rw [wire.metaInfo, idx]
  change resolveKey _ _ (accKey u a) = _
  rw [keyAbove ha hi wire.above, resolveViews hi wire.above _ _ _ headers]

private theorem infoAbove {s u : SvmState} {a : AccountView} (p : Ptr) (header : AccountHeader a)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) :
    expectedCpiInfo u p a = expectedCpiInfo s p a := by
  have sep : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨lo, nw⟩ := header
  have field (n : Nat) (hn : n < 88) : (a + UInt64.ofNat n).toNat = a.toNat + n :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have len : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := field 80 (by decide)
  have sig : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := field 1 (by decide)
  have wr : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 := field 2 (by decide)
  unfold expectedCpiInfo
  rw [readAbove64 (p := a + ABI.accDataLenOffset) agree (by omega) (by omega),
    agree (a + ABI.accIsSignerOffset) (by omega), agree (a + ABI.accIsWritableOffset) (by omega)]

/-- Memory layout and signer-source facts needed to identify the new account as a PDA. -/
structure CreateAccountInputs (s : SvmState) (system payer target : AccountView)
    (owner group : Ptr) (parts : List ByteSlice) : Prop where
  room : StackRoom s 240
  systemHeader : AccountHeader system
  payerHeader : AccountHeader payer
  targetHeader : AccountHeader target
  ownerLive : s.stackSp.toNat ≤ owner.toNat
  ownerEnd : owner.toNat + 32 ≤ 2 ^ 64
  distinctKeys : accKey s payer ≠ accKey s target
  nonSigner : s.mem (target + ABI.accIsSignerOffset) = 0
  seeds : SignerGroup s group parts

/-- CreateAccount has a 56-byte payload allocation followed by 184 bytes of descriptors. -/
def createCall (s : SvmState) (payer target : AccountView) (group : Ptr) : CpiCallArgs :=
  callArgs (s.stackSp - 56 - 184) [(payer, 1, 1), (target, 1, 1)] [payer, target] group 1

/-- Facts about the request at the handler boundary and its actual writeback to the caller. -/
structure CreateAccountPdaSpec (s u t : SvmState) (call : CpiCallArgs) (system payer target : AccountView)
    (lamports space : UInt64) (owner : Ptr) (parts : List ByteSlice) : Prop where
  wire : CpiInvokeSpec s u call system ⟨s.stackSp - 56, 52⟩ [(payer, 1, 1), (target, 1, 1)] [payer, target]
  program : memReadPubkey u.mem (call.inv u).progKeyPtr = systemProgId
  length : (call.inv u).dataLen = 52
  opcode : memReadU32 u.mem (call.inv u).dataPtr = 0
  amount : memReadU64 u.mem ((call.inv u).dataPtr + 4) = lamports
  size : memReadU64 u.mem ((call.inv u).dataPtr + 12) = space
  ownerKey : memReadPubkey u.mem ((call.inv u).dataPtr + 20) = readPubkey s owner
  targetInfo : cpiMetaInfo u.mem (call.inv u) 1 = some (expectedCpiInfo s (call.infosPtr + 56) target)
  targetKey : memReadPubkey u.mem target.keyPtr = accKey s target
  writable : (expectedCpiInfo s (call.infosPtr + 56) target).isWritable = true
  derives : pdaDerive (seedBytes s parts) s.callerProgramId = pubkeyToBytes (accKey s target)
  offCurve : ConcreteIsOffCurvePda (accKey s target)
  invoked : SignedCpiCallSpec call u t
  trace : t.cpiTrace = s.cpiTrace ++ [call.inv u]
  frame : StepFrame (writableByte call u) 240 s t

theorem createAccount_pda_spec {s t : SvmState} {system payer target : AccountView}
    {lamports space owner group : UInt64} {parts : List ByteSlice}
    (env : CreateAccountInputs s system payer target owner group parts)
    (run : SystemProgram.createAccount system payer target lamports space owner group s = .ok () t) :
    let call := createCall s payer target group
    ∃ u, s.cpiHandler u.mem (call.inv u) = (0, proposal call u) ∧
      CreateAccountPdaSpec s u t call system payer target lamports space owner parts := by
  intro call
  obtain ⟨sysKey, run⟩ := PeelFrameAuto.bind_checkSystemProg_ok run
  obtain ⟨p, a, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  change p = s.stackSp - 56 at hp
  subst p
  let p := s.stackSp - 56
  have room := env.room.1
  have pn : p.toNat = s.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by change 56 ≤ s.stackSp.toNat; omega)
  obtain ⟨⟨⟩, v, packed, run⟩ := (bind_ok_iff ..).mp run
  have data := createData_of_run (p := p) (by have := env.ownerLive; omega) env.ownerEnd packed
  have vsp : v.stackSp = p := data.sp
  let req : ByteSlice := ⟨p, 52⟩
  rw [SystemProgram.invokeCreate_eq] at run
  have views : ∀ a ∈ [payer, target], AccountHeader a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ht
    · exact env.payerHeader
    · exact List.mem_singleton.mp ht ▸ env.targetHeader
  obtain ⟨u, _, wire, invoked, frame⟩ := invokeSigned_spec (reserve := 184) (ix := req)
    (by decide) (by change 184 ≤ 184; decide)
    (by change StackRoom v 184; unfold StackRoom; rw [vsp]; have := env.room.2; omega)
    views run
  rw [vsp] at wire invoked frame
  change CpiInvokeSpec v u call system req [(payer, 1, 1), (target, 1, 1)] [payer, target] at wire
  change SignedCpiCallSpec call u t at invoked
  change StepFrame (writableByte call u) 184 v t at frame
  have safe (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) : v.mem x = s.mem x :=
    data.outside x fun h => by unfold inSpanNat at h; omega
  have agree (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) : u.mem x = s.mem x :=
    (wire.above x (by rw [vsp]; omega)).trans (safe x hx)
  have keys (a : AccountView) (ha : AccountHeader a) : memReadPubkey u.mem a.keyPtr = accKey s a :=
    keyAbove ha env.room.2 agree
  have pk := keys payer env.payerHeader
  have tk := keys target env.targetHeader
  have base : s.cpiHandler = u.cpiHandler := (wire.handler.trans data.handler).symm
  refine ⟨u, base ▸ invoked.success, ?_⟩
  have lookup := wire.metaInfo 1
  change cpiMetaInfo u.mem (call.inv u) 1 =
    resolveKey (cpiInfoKey u.mem) [expectedCpiInfo v call.infosPtr payer, expectedCpiInfo v (call.infosPtr + 56) target]
      (memReadPubkey u.mem target.keyPtr) at lookup
  have different : @BEq.beq Pubkey instBEqOfDecidableEq (accKey s payer) (accKey s target) = false :=
    @beq_false_of_ne Pubkey instBEqOfDecidableEq _ _ _ env.distinctKeys
  simp only [resolveKey, List.find?_cons, cpiInfoKey, expectedCpiInfo, pk, tk, different, beq_self_eq_true] at lookup
  let info := expectedCpiInfo s (call.infosPtr + 56) target
  have resolved : cpiMetaInfo u.mem (call.inv u) 1 = some info :=
    lookup.trans (congrArg some (infoAbove _ env.targetHeader env.room.2 safe))
  have idx : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[1]? =
      some (expectedCpiMeta target 1 1) := by rw [wire.metas]; rfl
  obtain ⟨_, found, rights⟩ := resolveMeta invoked.privileges idx
  obtain rfl := Option.some.inj (resolved.symm.trans found)
  have ns : info.isSigner = false := by change (_ != 0) = false; rw [env.nonSigner]; rfl
  have signed := (rights.signer rfl).resolve_left (by rw [ns]; decide)
  have ⟨derive, curve⟩ := env.seeds.derives agree signed
  have caller : u.callerProgramId = s.callerProgramId := wire.caller.trans data.caller
  have originalWire : CpiInvokeSpec s u call system req [(payer, 1, 1), (target, 1, 1)] [payer, target] := by
    refine { wire with infos := ?_, above := agree, handler := base.symm, caller := caller,
                       trace := wire.trace.trans data.trace }
    rw [wire.infos]
    change expectedCpiInfo v _ payer :: [expectedCpiInfo v _ target] = _
    rw [infoAbove _ env.payerHeader env.room.2 safe, infoAbove _ env.targetHeader env.room.2 safe]
    rfl
  change pdaDerive _ _ = pubkeyToBytes (memReadPubkey u.mem target.keyPtr) at derive
  change ConcreteIsOffCurvePda (memReadPubkey u.mem target.keyPtr) at curve
  rw [caller, tk] at derive
  rw [tk] at curve
  have live : v.stackSp.toNat ≤ req.ptr.toNat := Nat.le_of_eq (congrArg UInt64.toNat vsp)
  have field {off : UInt64} {n : Nat} (fits : off.toNat + n ≤ 52) : IxField req off n :=
    ⟨fits, by change p.toNat + 52 ≤ 2 ^ 64; have := s.stackSp.toNat_lt; omega⟩
  have op := wire.readU32 live (field (off := 0) (by decide))
  rw [UInt64.add_zero, UInt64.add_zero] at op
  refine ⟨originalWire, (originalWire.programKey env.systemHeader env.room.2).trans sysKey, wire.dataLen,
    op.trans data.opcode,
    (wire.readU64 live (field (by decide))).trans data.amount, (wire.readU64 live (field (by decide))).trans data.size,
    (wire.readPubkey live (field (by decide))).trans data.key, resolved, tk, rights.writable rfl, derive, curve,
    invoked, by rw [invoked.trace, wire.trace, data.trace], ?_⟩
  have prefixFrame : StepFrame (writableByte call u) 56 s v :=
    ⟨fun x hout => safe x (Nat.le_of_not_gt fun h => hout (Or.inl h)),
      by unfold StackStep; rw [vsp]; omega, data.slot⟩
  exact prefixFrame.trans_same frame

/-- Eliminate the rc check at the end of a hand-written or typed wrapper. -/
theorem signedCall_of_checked {ip ap n groups count : Ptr} {s t : SvmState} {err : UInt64 → UInt64}
    (run : (do
      let rc ← sysInvokeSignedC ip ap n groups count
      SolanaM.require (rc == 0) (err rc)) s = .ok () t) :
    SignedCpiCallSpec ⟨ip, ap, n, groups, count⟩ s t :=
  signedCall_of_run (cpi_require_rc0_elim run)

/-- Apply a caller's contract after recovering its precondition from the marshalled wire data. -/
theorem CpiInvokeSpec.lift {s u t call program ix entries views Pre Post}
    (wire : CpiInvokeSpec s u call program ix entries views) (ok : SignedCpiCallSpec call u t)
    (contract : CpiContract s.cpiHandler Pre Post) (pre : Pre u.mem (call.inv u)) :
    Post u.mem (proposal call u) (call.inv u) :=
  ok.lift (wire.handler.symm ▸ contract) pre

/-- Prove that an entire caller span is preserved by excluding it from each decoded write window. -/
theorem CpiInvokeSpec.preserve {s u t call program ix entries views k p len}
    (wire : CpiInvokeSpec s u call program ix entries views) (frame : StepFrame (writableByte call u) k s t)
    (live : s.stackSp.toNat ≤ p.toNat)
    (outside : ∀ info ∈ expectedCpiInfosList s call.infosPtr views, ∀ x, inSpan p len x →
      cpiAccountWritable u.mem (proposal call u) (call.inv u) info x = false) :
    AccMemUnchanged s t p len := by
  apply frame.accMemUnchanged live
  intro x hx hw
  obtain ⟨info, mem, allowed⟩ := List.any_eq_true.mp hw
  rw [wire.infos] at mem
  rw [outside info mem x hx] at allowed
  contradiction

private theorem infoMember {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rcases List.mem_cons.mp member with rfl | tail
    · have addr : (p + 16).toNat = p.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
      exact ⟨a, List.mem_cons_self, rfl, by change (p + 16).toNat + 8 ≤ _; omega⟩
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
      obtain ⟨b, hb, fields⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields⟩

/-- Lift the exact syscall filter to full serialized slots, including headers and realloc space.
Only caller views that the matching metas allow to write need a dirty slot. -/
theorem CpiInvokeSpec.frameSlots {s u t call program ix entries views}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {tx : ByteArray} {pid : Pubkey} {n : Nat}
    (wire : CpiInvokeSpec s u call program ix entries views) (ok : SignedCpiCallSpec call u t)
    (b : TxSlotBundle c ms sg tx pid n) {dirty : List Nat} (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (cover : ∀ a ∈ views, ∀ p, cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p a) = true →
      ∃ j : Fin n, j.val ∈ dirty ∧ b.nonDup j = true ∧ a = b.slotPtr j.val ∧
        s.readU64 (a + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size) :
    MemStackOr s t (b.inDirtySlots dirty) := by
  have syscall := cpi_preserves_other_slots b dirty ok.run fun info mem wr => by
    change info ∈ (call.inv u).infos at mem
    rw [wire.infos] at mem
    obtain ⟨a, ha, fields, scratch⟩ := infoMember call.infosPtr views wire.infosEnd mem
    have allow := fields ▸ wr
    obtain ⟨j, dirtySlot, nd, rfl, len⟩ := cover a ha info.infoPtr allow
    refine ⟨j, dirtySlot, nd, scratch, ?_, ?_, ?_, ?_⟩
    · exact congrArg CpiAccountInfo.ownerPtr fields
    · exact congrArg CpiAccountInfo.lamportsPtr fields
    · exact congrArg CpiAccountInfo.dataPtr fields
    · exact (congrArg CpiAccountInfo.dataLen fields).trans len
  have prep : MemStackOr s u (fun _ => False) :=
    fun x hout => wire.above x (Nat.le_trans hi (Nat.le_of_not_gt fun h => hout (Or.inl h)))
  exact AgaveAuto.CpiFrame.prepend prep syscall.2.2.2.2.1

/-- Consume the terminal rc guard left by `svm_peel_cpi` in an existing CPI wrapper. -/
theorem signedCall_of_guard {call : CpiCallArgs} {s u t : SvmState} {rc err : UInt64}
    (invoke : CpiCallSpec call s u rc) (guard : SolanaM.require (rc == 0) err u = .ok () t) :
    SignedCpiCallSpec call s t := by
  obtain ⟨rc0, rfl⟩ := (require_ok_iff ..).mp guard
  exact signedCall_of_run (beq_iff_eq.mp rc0 ▸ invoke.run)

/-- Assemble one meta from its writer and the scratch bytes preserved by later writes. -/
theorem metaCons {s v u : SvmState} {p : Ptr} {a : AccountView} {w sg : UInt8} {n rest}
    (run : CPI.writeMeta p a w sg s = .ok () v) (endPtr : p.toNat + 16 ≤ STACK_MEM_HI.toNat)
    (kept : AccMemUnchanged v u p 16)
    (tail : decodeCpiMetas u.mem (p + 16) n = rest) :
    decodeCpiMetas u.mem p (n + 1) = expectedCpiMeta a w sg :: rest := by
  have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have same := decodeCpiMetas_congr (m1 := u.mem) (m2 := v.mem) p 1 (by omega) fun x hx => (kept x hx).symm
  have one := same.trans (AgaveAuto.CpiFrame.writeMeta endPtr run).1
  exact (congrArg (· :: _) (List.cons.inj one).1).trans (congrArg (_ :: ·) tail)

/-- Assemble one caller info from its writer, the caller header, and later disjoint scratch writes. -/
theorem infoCons {s v w u : SvmState} {p : Ptr} {a : AccountView} {n rest}
    (run : CPI.writeAccountInfo p a v = .ok () w) (endPtr : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (kept : AccMemUnchanged w u p 56) (orig : expectedCpiInfo v p a = expectedCpiInfo s p a)
    (tail : decodeCpiInfos u.mem (p + 56) n = rest) :
    decodeCpiInfos u.mem p (n + 1) = expectedCpiInfo s p a :: rest := by
  have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have same := decodeCpiInfos_congr (m1 := u.mem) (m2 := w.mem) p 1 (by omega) fun x hx => (kept x hx).symm
  have one := same.trans (AgaveAuto.CpiFrame.writeAccountInfo endPtr run).1
  exact (congrArg (· :: _) ((List.cons.inj one).1.trans orig)).trans (congrArg (_ :: ·) tail)

private theorem infoConsAbove {s v w u : SvmState} {p : Ptr} {a : AccountView} {n rest}
    (run : CPI.writeAccountInfo p a v = .ok () w) (endPtr : p.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (kept : AccMemUnchanged w u p 56) (header : AccountHeader a) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (prep : SymExec.MemBelowSpOr s v (fun _ => False))
    (tail : decodeCpiInfos u.mem (p + 56) n = rest) :
    decodeCpiInfos u.mem p (n + 1) = expectedCpiInfo s p a :: rest :=
  infoCons run endPtr kept (infoAbove _ header hi fun x hx => prep x fun h => h.elim (Nat.not_lt_of_le hx) id) tail

private def SameFields (s t : SvmState) := t = { s with mem := t.mem }
private theorem sameMeta {p a w sg s t} (run : CPI.writeMeta p a w sg s = .ok () t) : SameFields s t := by
  cases run; rfl
private theorem sameInfo {p a s t} (run : CPI.writeAccountInfo p a s = .ok () t) : SameFields s t := by
  cases run; rfl
private theorem sameIx {p pk mp nm dp dl s t}
    (run : CPI.writeInstruction p pk mp nm dp dl s = .ok () t) : SameFields s t := by cases run; rfl
private theorem SameFields.trans {s u t} (h : SameFields u t) (g : SameFields s u) : SameFields s t := by
  unfold SameFields at *; conv => lhs; rw [h, g]

/-- The one to three metas requested by the SDK external-call wrapper. -/
def typedEntries (n : UInt64) (a b c : AccountView) (wa wb wc : UInt8) : List MetaEntry :=
  [(a, wa, 0)] ++ (if n == 2 || n == 3 then [(b, wb, 0)] else []) ++ (if n == 3 then [(c, wc, 0)] else [])

/-- Decode the existing TypedCpiExt wrapper, whose three reserved meta slots put infos at offset 88. -/
theorem typedExternal_spec {s t : SvmState} {program a b c : AccountView} {ix : ByteSlice}
    {n : UInt64} {wa wb wc : UInt8}
    (room : StackRoom s 256) (headers : ∀ e ∈ typedEntries n a b c wa wb wc, AccountHeader e.1)
    (run : callExternalSigned program ix n a wa b wb c wc s = .ok () t) :
    let buf := s.stackSp - 256
    let call : CpiCallArgs := ⟨buf, buf + 88, n, 0, 0⟩
    ∃ u, s.cpiHandler u.mem (call.inv u) = (0, proposal call u) ∧ SignedCpiCallSpec call u t ∧
      CpiInvokeSpec s u call program ix (typedEntries n a b c wa wb wc)
        ((typedEntries n a b c wa wb wc).map Prod.fst) ∧
      StepFrame (writableByte call u) 256 s t := by
  intro buf call
  unfold callExternalSigned at run
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  simp only [Bool.or_eq_true, beq_iff_eq] at len
  rcases len with (rfl | rfl) | rfl
  all_goals simp at run
  all_goals
    svm_peel_cpi run
    have fields : SameFields s₁ cpi_pre := by
      dsimp only [cpi_pre]
      have firstPair := (sameInfo hwriteAccountInfo).trans (sameMeta hwriteMeta)
      first
      | exact (sameIx hwriteInstruction).trans firstPair
      | have two := (sameInfo hwriteAccountInfo_1).trans ((sameMeta hwriteMeta_1).trans firstPair)
        first
        | exact (sameIx hwriteInstruction).trans two
        | exact (sameIx hwriteInstruction).trans
            ((sameInfo hwriteAccountInfo_2).trans ((sameMeta hwriteMeta_2).trans two))
    have hp : cpi_pre.stackSp = buf_1 ∧ cpi_pre.cpiHandler = s.cpiHandler := by
      unfold SameFields at fields
      have sp := congrArg SvmState.stackSp fields
      have handler := congrArg SvmState.cpiHandler fields
      rw [sp, handler, hs₁]
      exact ⟨rfl, rfl⟩
    have kept : SymExec.MemBelowSpOr s cpi_pre (fun _ => False) := by
      dsimp only [cpi_pre]
      svm_frame_close
    have prep : StepFrame (fun _ => False) 256 s cpi_pre :=
      ⟨kept, by unfold StackStep; rw [hp.1]; omega, h_cpi_prep.slotEq⟩
    have bounds (off : Nat) (h : off < 256) : (buf_1 + UInt64.ofNat off).toNat = buf_1.toNat + off :=
      u64_add_ofNat_toNat_noWrap (by have := s.stackSp.toNat_lt; omega)
    have stackHi := room.2
    have m40 : (buf_1 + 40).toNat = buf_1.toNat + 40 := bounds 40 (by decide)
    have i88 : (buf_1 + 88).toNat = buf_1.toNat + 88 := bounds 88 (by decide)
    have m16 : (buf_1 + 40 + 16).toNat = buf_1.toNat + 56 := by
      rw [UInt64.add_assoc]; exact bounds 56 (by decide)
    have i56 : (buf_1 + 88 + 56).toNat = buf_1.toNat + 144 := by
      rw [UInt64.add_assoc]; exact bounds 144 (by decide)
    have m32 : (buf_1 + 40 + 32).toNat = buf_1.toNat + 72 := by
      rw [UInt64.add_assoc]; exact bounds 72 (by decide)
    have i112 : (buf_1 + 88 + 112).toNat = buf_1.toNat + 200 := by
      rw [UInt64.add_assoc]; exact bounds 200 (by decide)
    have header := hwriteInstruction_1
    have wire : CpiInvokeSpec s cpi_pre cpi_call program ix (typedEntries cpi_call.infosLen a b c wa wb wc)
        ((typedEntries cpi_call.infosLen a b c wa wb wc).map Prod.fst) := by
      refine ⟨header.program, header.data, header.length, ?_, ?_, ?_,
        fun x hx => kept x fun h => h.elim (Nat.not_lt_of_le hx) id, hp.2, ?_, ?_⟩
      · change decodeCpiMetas cpi_pre.mem (cpi_pre.readU64 (buf_1 + 8))
            (cpi_pre.readU64 (buf_1 + 16)).toNat = _
        rw [header.metas, header.count]
        dsimp only [cpi_pre]
        apply metaCons hwriteMeta (by omega) (by svm_frame_close)
        first
        | rfl
        | apply metaCons hwriteMeta_1 (by omega) (by svm_frame_close)
          first
          | rfl
          | rw [UInt64.add_assoc (buf_1 + 40) 16 16]
            exact metaCons hwriteMeta_2 (by change (buf_1 + 40 + 32).toNat + 16 ≤ _; omega) (by svm_frame_close) rfl
      · change decodeCpiInfos cpi_pre.mem (buf_1 + 88) _ = _
        dsimp only [cpi_pre]
        apply infoConsAbove hwriteAccountInfo (by omega) (by svm_frame_close)
          (headers (a, wa, 0) (by simp [typedEntries])) room.2 (by svm_frame_close)
        first
        | rfl
        | apply infoConsAbove hwriteAccountInfo_1 (by omega) (by svm_frame_close)
            (headers (b, wb, 0) (by simp [typedEntries])) room.2 (by svm_frame_close)
          first
          | rfl
          | rw [UInt64.add_assoc (buf_1 + 88) 56 56]
            exact infoConsAbove hwriteAccountInfo_2 (by change (buf_1 + 88 + 112).toNat + 56 ≤ _; omega)
              (by svm_frame_close) (headers (c, wc, 0) (by simp [typedEntries])) room.2 (by svm_frame_close) rfl
      · first
        | change (buf_1 + 88).toNat + 56 ≤ _
        | change (buf_1 + 88).toNat + 112 ≤ _
        | change (buf_1 + 88).toNat + 168 ≤ _
        omega
      · unfold SameFields at fields; rw [fields, hs₁]; rfl
      · unfold SameFields at fields; rw [fields, hs₁]; rfl
    have ok := signedCall_of_guard h_cpi run
    subst buf_1
    exact ⟨cpi_pre, hp.2 ▸ ok.success, ok, wire, (prep.weaken fun _ => False.elim).trans_same ok.frame⟩

/-- The Allocate form of PDA initialization used by the token extensions API. Its signer-group
record lives in the helper's fresh frame and its seed descriptors live in the caller. -/
theorem allocateWithSeeds_pda_spec {s t : SvmState} {system target : AccountView} {space seeds count : UInt64}
    {parts : List ByteSlice} (room : StackRoom s 144) (header : AccountHeader target)
    (nonSigner : s.mem (target + ABI.accIsSignerOffset) = 0) (table : SeedTable s seeds parts)
    (len : count.toNat = parts.length)
    (run : Token2022.systemAllocateWithSeeds system target space seeds count s = .ok () t) :
    let buf := s.stackSp - 144
    let call : CpiCallArgs := ⟨buf, buf + 56, 1, buf + 128, 1⟩
    pdaDerive (seedBytes s parts) s.callerProgramId = pubkeyToBytes (accKey s target) ∧
      ∃ u, t.cpiTrace = s.cpiTrace ++ [call.inv u] ∧ SignedCpiCallSpec call u t ∧
        (call.inv u).dataLen = 12 ∧ u.readU32 (call.inv u).dataPtr = 8 ∧
        u.readU64 ((call.inv u).dataPtr + 4) = space := by
  intro buf call
  unfold Token2022.systemAllocateWithSeeds at run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkSystemProg_ok run
  svm_peel_cpi run using [Token2022.writeSignerGroup]
  have signed := signedCall_of_guard h_cpi run
  rw [UInt64.add_zero] at hs₂ hs₄
  have fields := (sameIx hwriteInstruction).trans ((sameInfo hwriteAccountInfo).trans (sameMeta hwriteMeta))
  have traceEq := congrArg SvmState.cpiTrace fields
  have caller := congrArg SvmState.callerProgramId fields
  dsimp only at traceEq caller
  rw [hs₅, hs₄, hs₃, hs₂, hs₁] at traceEq caller
  have op : s₈.readU32 (buf_1 + 112) = 8 := by svm_frame_close
  have amount : s₈.readU64 (buf_1 + 112 + 4) = space := by svm_frame_close
  have groupPtr : s₈.readU64 (buf_1 + 128) = seeds := by svm_frame_close
  have groupLen : s₈.readU64 (buf_1 + 128 + 8) = count := by svm_frame_close
  have above : SymExec.MemBelowSpOr s s₈ (fun _ => False) := by svm_frame_close
  have agree (x : Ptr) (hx : s.stackSp.toNat ≤ x.toNat) := above x fun h => h.elim (Nat.not_lt_of_le hx) id
  have key := keyAbove header room.2 agree
  have hi := room.2
  have m40 : (buf_1 + 40).toNat = buf_1.toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by have := s.stackSp.toNat_lt; omega)
  have i56 : (buf_1 + 56).toNat = buf_1.toNat + 56 :=
    u64_add_ofNat_toNat_noWrap (k := 56) (by have := s.stackSp.toNat_lt; omega)
  have metas := metaCons (u := s₈) hwriteMeta (by omega) (by svm_frame_close) (n := 0) rfl
  have infos := infoConsAbove (u := s₈) hwriteAccountInfo (by omega) (by svm_frame_close) header hi
    (by svm_frame_close) (n := 0) rfl
  have instr := hwriteInstruction_1
  have idx : (decodeCpiMetas s₈.mem (cpi_call.inv s₈).metasPtr (cpi_call.inv s₈).metasLen.toNat)[0]? =
      some (expectedCpiMeta target 1 1) := by
    change (decodeCpiMetas _ (s₈.readU64 (buf_1 + 8)) (s₈.readU64 (buf_1 + 16)).toNat)[0]? = _
    rw [instr.metas, instr.count, show (1 : UInt64).toNat = 0 + 1 from rfl, metas]; rfl
  obtain ⟨info, _, rights⟩ := resolveMeta signed.privileges idx
  have member := rights.member
  change info ∈ decodeCpiInfos s₈.mem (buf_1 + 56) 1 at member
  rw [infos] at member
  obtain rfl := List.mem_singleton.mp member
  have ns : (expectedCpiInfo s (buf_1 + 56) target).isSigner = false := by
    change (_ != 0) = false; rw [nonSigner]; rfl
  have auth := (rights.signer rfl).resolve_left (by rw [ns]; decide)
  have derive := (table.derives groupPtr ((congrArg UInt64.toNat groupLen).trans len) agree auth).1
  change pdaDerive _ s₈.callerProgramId = pubkeyToBytes (accKey s₈ target) at derive
  rw [key, caller] at derive
  subst buf_1
  have ok : SignedCpiCallSpec call cpi_pre t := signed
  have dp : (call.inv cpi_pre).dataPtr = buf + 112 := instr.data
  exact ⟨derive, cpi_pre, ok.trace.trans (congrArg (· ++ [call.inv cpi_pre]) traceEq),
    ok, instr.length, dp ▸ op, dp ▸ amount⟩

/-! ## Generalized `STACK_MEM_HI` account windows and arbitrary stack buffer layouts -/

section StackAccountWindows

open WireAuto.CpiBufAuto (inAccMem)

/-- Account header window compatible with both `ACC_MEM_LO` inputs and `WireAuto.CpiBufAuto.inAccMem`. -/
abbrev AccWindow (a : AccountView) : Prop :=
  STACK_MEM_HI.toNat ≤ a.toNat ∧ a.toNat + 88 ≤ 2 ^ 64

theorem AccWindow.of_accountHeader {a : AccountView} (h : AccountHeader a) : AccWindow a :=
  have lo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  ⟨Nat.le_trans lo h.1, h.2⟩

theorem AccWindow.of_inAccMem {a : AccountView} {n : Nat} (h : inAccMem a n)
    (fit : 88 ≤ n := by omega) : AccWindow a := by
  have := h.2
  exact ⟨h.1, by omega⟩

theorem AccWindow.of_inAccMem88 {a : AccountView} (h : inAccMem a 88) : AccWindow a :=
  ⟨h.1, Nat.le_of_lt h.2⟩

private theorem keyAbove_window {s u : SvmState} {a : AccountView} (window : AccWindow a)
    (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x) : accKey u a = accKey s a := by
  have ⟨lo, nw⟩ := window
  have addr : a.keyPtr.toNat = a.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    agree x (Nat.le_trans lo (Nat.le_trans (Nat.le_add_right _ 8) (addr ▸ hx.1)))

private theorem resolveViews_window {s u : SvmState}
    (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x) (key : Pubkey) (ip : Ptr)
    (views : List AccountView) (windows : ∀ a ∈ views, AccWindow a) :
    resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s ip views) key =
      resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s ip views) key := by
  induction views generalizing ip with
  | nil => rfl
  | cons a rest ih =>
    have eq := keyAbove_window (windows a List.mem_cons_self) agree
    have tail := ih (ip + 56) fun b hb => windows b (List.mem_cons_of_mem _ hb)
    unfold resolveKey at tail ⊢
    simp only [expectedCpiInfosList, List.find?_cons, tail]
    change accKey u a = accKey s a at eq
    change (match @BEq.beq Pubkey instBEqOfDecidableEq (accKey u a) key with
      | true => _ | false => _) = _
    rw [eq]
    rfl

/-- An account view's serialized `CpiAccountInfo` agrees across any stack-only change below `STACK_MEM_HI`. -/
theorem expectedCpiInfo_congr_window {s₀ s : SvmState} {p : Ptr} {a : AccountView}
    (window : AccWindow a) (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s₀.mem x) :
    expectedCpiInfo s p a = expectedCpiInfo s₀ p a := by
  obtain ⟨lo, nw⟩ := window
  have field (n : Nat) (hn : n < 88) : (a + UInt64.ofNat n).toNat = a.toNat + n :=
    u64_add_ofNat_toNat_noWrap (by omega)
  have len : (a + ABI.accDataLenOffset).toNat = a.toNat + 80 := field 80 (by decide)
  have sig : (a + ABI.accIsSignerOffset).toNat = a.toNat + 1 := field 1 (by decide)
  have wr : (a + ABI.accIsWritableOffset).toNat = a.toNat + 2 := field 2 (by decide)
  unfold expectedCpiInfo
  have agreeLen : ∀ x, inSpan (a + ABI.accDataLenOffset) 8 x → s.mem x = s₀.mem x := fun x hx => by
    have hx1 := hx.1
    exact agree x (by omega)
  rw [readU64_eq_of_memEqRange (by omega) agreeLen,
    agree (a + ABI.accIsSignerOffset) (by omega), agree (a + ABI.accIsWritableOffset) (by omega)]

/-- An account list's expected `CpiAccountInfo`s agree across any stack-only change below `STACK_MEM_HI`. -/
theorem expectedCpiInfosList_congr_window {s₀ s : SvmState} {p : Ptr} {views : List AccountView}
    (windows : ∀ a ∈ views, AccWindow a)
    (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s₀.mem x) :
    expectedCpiInfosList s p views = expectedCpiInfosList s₀ p views := by
  induction views generalizing p with
  | nil => rfl
  | cons a rest ih =>
    unfold expectedCpiInfosList
    rw [expectedCpiInfo_congr_window (windows a List.mem_cons_self) agree,
      ih (fun b hb => windows b (List.mem_cons_of_mem _ hb))]

/-- Identify the callee pubkey from caller account memory at or above `STACK_MEM_HI`. -/
theorem CpiInvokeSpec.programKey_window {s u call program ix entries views}
    (wire : CpiInvokeSpec s u call program ix entries views) (window : AccWindow program)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    memReadPubkey u.mem (call.inv u).progKeyPtr = accKey s program := by
  rw [wire.programPtr]
  exact keyAbove_window window fun x hx => wire.above x (Nat.le_trans hi hx)

/-- `inAccMem` specialization of `CpiInvokeSpec.programKey_window`. -/
theorem CpiInvokeSpec.programKey_inAccMem {s u call program ix entries views}
    (wire : CpiInvokeSpec s u call program ix entries views) (memOk : inAccMem program 88)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    memReadPubkey u.mem (call.inv u).progKeyPtr = accKey s program :=
  wire.programKey_window (AccWindow.of_inAccMem memOk) hi

/-- Resolve an expected meta in caller account memory at or above `STACK_MEM_HI`. -/
theorem CpiInvokeSpec.lookup_window {s u call program ix entries views i a w sg}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wa : AccWindow a)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta a w sg)) :
    cpiMetaInfo u.mem (call.inv u) i =
      resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s a) := by
  have agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x :=
    fun x hx => wire.above x (Nat.le_trans hi hx)
  rw [wire.metaInfo, idx]
  change resolveKey _ _ (accKey u a) = _
  rw [keyAbove_window wa agree, resolveViews_window agree _ _ _ windows]

/-- `inAccMem` specialization of `CpiInvokeSpec.lookup_window`. -/
theorem CpiInvokeSpec.lookup_inAccMem {s u call program ix entries views i a w sg}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ma : inAccMem a 88)
    (mems : ∀ v ∈ views, inAccMem v 88)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta a w sg)) :
    cpiMetaInfo u.mem (call.inv u) i =
      resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s a) :=
  wire.lookup_window hi (AccWindow.of_inAccMem ma) (fun v hv => AccWindow.of_inAccMem (mems v hv)) idx

/-- Exact backward spec & footprint for `writeInfosList` below `STACK_MEM_HI` with `AccWindow` accounts. -/
theorem writeInfosList_accMem_spec {views : List AccountView} {p : Ptr} {s₀ s t : SvmState}
    (fit : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ views, AccWindow a)
    (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s₀.mem x)
    (run : writeInfosList p views s = .ok () t) :
    t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.txDataAllocated = s.txDataAllocated ∧ t.slot = s.slot ∧ t.cpiTrace = s.cpiTrace ∧
      decodeCpiInfos t.mem p views.length = expectedCpiInfosList s₀ p views ∧
      (∀ x, ¬ inSpanNat p (56 * views.length) x → t.mem x = s.mem x) := by
  induction views generalizing p s t with
  | nil =>
    cases run
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons a rest ih =>
    change (CPI.writeAccountInfo p a >>= fun _ => writeInfosList (p + 56) rest) s = _ at run
    obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    simp only [List.length_cons, Nat.mul_succ] at fit ⊢
    have p56 : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
    obtain ⟨sp1, hc1, hp1, ha1, k1, l1, len1, d1, o1, sg1, wr1, fr1⟩ :=
      writeAccountInfo_ok_spec p a s u (by omega) head
    have slot1 : u.slot = s.slot := by
      cases head
      rfl
    have tr1 : u.cpiTrace = s.cpiTrace := by
      cases head
      rfl
    have agrU : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s₀.mem x := fun x hx =>
      (fr1 x fun hin => by
        unfold inSpanNat at hin
        omega).trans (agree x hx)
    obtain ⟨sp2, hc2, hp2, ha2, sl2, tr2, dec2, fr2⟩ := ih (by omega)
      (fun b hb => windows b (List.mem_cons_of_mem _ hb)) agrU tail
    refine ⟨sp2.trans sp1, hc2.trans hc1, hp2.trans hp1, ha2.trans ha1, sl2.trans slot1,
      tr2.trans tr1, ?_, ?_⟩
    · have win := windows a List.mem_cons_self
      have hdr := expectedCpiInfo_congr_window (p := p) win agree
      have dec1 := (AgaveAuto.CpiFrame.writeAccountInfo (by omega) head).1
      rw [show decodeCpiInfos t.mem p (rest.length + 1) =
          decodeCpiInfos t.mem p 1 ++ decodeCpiInfos t.mem (p + 56) rest.length from rfl,
        dec2, decodeCpiInfos_congr p 1 (by omega) (fun x hx => fr2 x fun hin => by
          unfold inSpanNat at hx hin
          omega), dec1]
      change expectedCpiInfo s p a :: expectedCpiInfosList s₀ (p + 56) rest =
        expectedCpiInfo s₀ p a :: expectedCpiInfosList s₀ (p + 56) rest
      rw [hdr]
    · intro x hx
      refine (fr2 x fun hin => hx ?_).trans (fr1 x fun hin => hx ?_)
      · unfold inSpanNat at hin ⊢
        omega
      · unfold inSpanNat at hin ⊢
        omega

/-- `inAccMem` specialization of `writeInfosList_accMem_spec`. -/
theorem writeInfosList_inAccMem_spec {views : List AccountView} {p : Ptr} {s₀ s t : SvmState}
    (fit : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s₀.mem x)
    (run : writeInfosList p views s = .ok () t) :
    t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.txDataAllocated = s.txDataAllocated ∧ t.slot = s.slot ∧ t.cpiTrace = s.cpiTrace ∧
      decodeCpiInfos t.mem p views.length = expectedCpiInfosList s₀ p views ∧
      (∀ x, ¬ inSpanNat p (56 * views.length) x → t.mem x = s.mem x) :=
  writeInfosList_accMem_spec fit (fun a ha => AccWindow.of_inAccMem (mems a ha)) agree run

/-- Constructive forward existence for aligned `stackAlloc`. -/
theorem stackAlloc_ok (sz : UInt64) (s : SvmState) :
    stackAlloc sz s = .ok (s.stackSp - ((sz + 7) &&& 0xfffffffffffffff8))
      { s with stackSp := s.stackSp - ((sz + 7) &&& 0xfffffffffffffff8) } := rfl

/-- Constructive forward existence for `writeMetasList`. -/
theorem writeMetasList_ok (entries : List MetaEntry) (p : Ptr) (s : SvmState) :
    ∃ t, writeMetasList p entries s = .ok () t := by
  induction entries generalizing p s with
  | nil => exact ⟨s, rfl⟩
  | cons e rest ih =>
    rcases e with ⟨a, w, sg⟩
    have head : ∃ u, CPI.writeMeta p a w sg s = .ok () u := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := head
    obtain ⟨t, ht⟩ := ih (p + 16) u
    exact ⟨t, (bind_ok_iff ..).mpr ⟨(), u, hu, ht⟩⟩

/-- Constructive forward existence for `writeInfosList`. -/
theorem writeInfosList_ok (views : List AccountView) (p : Ptr) (s : SvmState) :
    ∃ t, writeInfosList p views s = .ok () t := by
  induction views generalizing p s with
  | nil => exact ⟨s, rfl⟩
  | cons a rest ih =>
    have head : ∃ u, CPI.writeAccountInfo p a s = .ok () u := ⟨_, rfl⟩
    obtain ⟨u, hu⟩ := head
    obtain ⟨t, ht⟩ := ih (p + 56) u
    exact ⟨t, (bind_ok_iff ..).mpr ⟨(), u, hu, ht⟩⟩

/-- Constructive forward existence for `CPI.writeInstruction`. -/
theorem writeInstruction_ok (ixPtr pk mp nm dp dl : UInt64) (s : SvmState) :
    ∃ t, CPI.writeInstruction ixPtr pk mp nm dp dl s = .ok () t := ⟨_, rfl⟩

/-- Constructive forward existence for `storeU8`. -/
theorem storeU8_ok (base off : Ptr) (v : UInt8) (s : SvmState) :
    ∃ t, storeU8 base off v s = .ok () t := ⟨_, rfl⟩

/-- Constructive forward existence for `storeU32`. -/
theorem storeU32_ok (base off : Ptr) (v : UInt32) (s : SvmState) :
    ∃ t, storeU32 base off v s = .ok () t := ⟨_, rfl⟩

/-- Constructive forward existence for `storeU64`. -/
theorem storeU64_ok (base off v : Ptr) (s : SvmState) :
    ∃ t, storeU64 base off v s = .ok () t := ⟨_, rfl⟩

/-- Constructive forward existence for `pubkeyCopy`. -/
theorem pubkeyCopy_ok (dst src : Ptr) (s : SvmState) :
    ∃ t, pubkeyCopy dst src s = .ok () t := ⟨_, rfl⟩

/-- Chain two forward `SolanaM` execution steps without higher-order `bind_ok_iff` backtracking. -/
theorem bind_seq_ok {α β : Type} {a : SolanaM α} {f : α → SolanaM β}
    {x : α} {r : β} {s u t : SvmState}
    (h1 : a s = .ok x u) (h2 : f x u = .ok r t) : (a >>= f) s = .ok r t :=
  (bind_ok_iff a f r s t).mpr ⟨x, u, h1, h2⟩

/-- Chain a `SolanaM Unit` step with a continuation step without higher-order pattern unification. -/
theorem bind_unit_ok {β : Type} {a : SolanaM Unit} {b : SolanaM β}
    {r : β} {s u t : SvmState}
    (h1 : a s = .ok () u) (h2 : b u = .ok r t) : (a >>= fun _ => b) s = .ok r t :=
  (bind_ok_iff a (fun _ => b) r s t).mpr ⟨(), u, h1, h2⟩

/-- Chain two `SolanaM Unit` steps and a continuation without `bind_ok_iff` backtracking. -/
theorem bind_unit2_ok {β : Type} {a1 a2 : SolanaM Unit} {b : SolanaM β}
    {r : β} {s0 s1 s2 t : SvmState}
    (h1 : a1 s0 = .ok () s1) (h2 : a2 s1 = .ok () s2) (h3 : b s2 = .ok r t) :
    (a1 >>= fun _ => a2 >>= fun _ => b) s0 = .ok r t :=
  bind_unit_ok h1 (bind_unit_ok h2 h3)

/-- Chain three `SolanaM Unit` steps and a continuation without `bind_ok_iff` backtracking. -/
theorem bind_unit3_ok {β : Type} {a1 a2 a3 : SolanaM Unit} {b : SolanaM β}
    {r : β} {s0 s1 s2 s3 t : SvmState}
    (h1 : a1 s0 = .ok () s1) (h2 : a2 s1 = .ok () s2) (h3 : a3 s2 = .ok () s3)
    (h4 : b s3 = .ok r t) :
    (a1 >>= fun _ => a2 >>= fun _ => a3 >>= fun _ => b) s0 = .ok r t :=
  bind_unit_ok h1 (bind_unit2_ok h2 h3 h4)

/-- Chain five `SolanaM Unit` steps and a continuation without `bind_ok_iff` backtracking. -/
theorem bind_unit5_ok {β : Type} {a1 a2 a3 a4 a5 : SolanaM Unit} {b : SolanaM β}
    {r : β} {s0 s1 s2 s3 s4 s5 t : SvmState}
    (h1 : a1 s0 = .ok () s1) (h2 : a2 s1 = .ok () s2) (h3 : a3 s2 = .ok () s3)
    (h4 : a4 s3 = .ok () s4) (h5 : a5 s4 = .ok () s5) (h6 : b s5 = .ok r t) :
    (a1 >>= fun _ => a2 >>= fun _ => a3 >>= fun _ => a4 >>= fun _ => a5 >>= fun _ => b) s0 = .ok r t :=
  bind_unit_ok h1 (bind_unit_ok h2 (bind_unit3_ok h3 h4 h5 h6))

/-- Chain a two-step right-associated `SolanaM Unit` prefix with a continuation cleanly. -/
theorem bind_left2_ok {β : Type} {a1 a2 : SolanaM Unit} {b : SolanaM β}
    {r : β} {s0 s2 t : SvmState}
    (h12 : (a1 >>= fun _ => a2) s0 = .ok () s2) (h3 : b s2 = .ok r t) :
    (a1 >>= fun _ => a2 >>= fun _ => b) s0 = .ok r t := by
  obtain ⟨⟨⟩, s1, h1, h2⟩ := (bind_ok_iff ..).mp h12
  exact bind_unit2_ok h1 h2 h3

/-- Chain a five-step right-associated `SolanaM Unit` prefix with a continuation cleanly. -/
theorem bind_left5_ok {β : Type} {a1 a2 a3 a4 a5 : SolanaM Unit} {b : SolanaM β}
    {r : β} {s0 s5 t : SvmState}
    (h15 : (a1 >>= fun _ => a2 >>= fun _ => a3 >>= fun _ => a4 >>= fun _ => a5) s0 = .ok () s5)
    (h6 : b s5 = .ok r t) :
    (a1 >>= fun _ => a2 >>= fun _ => a3 >>= fun _ => a4 >>= fun _ => a5 >>= fun _ => b) s0 = .ok r t := by
  obtain ⟨⟨⟩, s1, h1, r1⟩ := (bind_ok_iff ..).mp h15
  obtain ⟨⟨⟩, s2, h2, r2⟩ := (bind_ok_iff ..).mp r1
  obtain ⟨⟨⟩, s3, h3, r3⟩ := (bind_ok_iff ..).mp r2
  obtain ⟨⟨⟩, s4, h4, h5⟩ := (bind_ok_iff ..).mp r3
  exact bind_unit5_ok h1 h2 h3 h4 h5 h6

/-- Resolve the second of two expected caller infos when their caller pubkeys are distinct. -/
theorem resolveKey_second {s : SvmState} {p1 p2 : Ptr} {a b : AccountView}
    (distinct : accKey s a ≠ accKey s b) :
    resolveKey (cpiInfoKey s.mem) [expectedCpiInfo s p1 a, expectedCpiInfo s p2 b] (accKey s b) =
      some (expectedCpiInfo s p2 b) := by
  have hb1 : @BEq.beq Pubkey instBEqOfDecidableEq
      (cpiInfoKey s.mem (expectedCpiInfo s p1 a)) (accKey s b) = false :=
    @beq_false_of_ne Pubkey instBEqOfDecidableEq _ _ _ distinct
  have hb2 : @BEq.beq Pubkey instBEqOfDecidableEq
      (cpiInfoKey s.mem (expectedCpiInfo s p2 b)) (accKey s b) = true :=
    @beq_self_eq_true Pubkey instBEqOfDecidableEq _ _
  unfold resolveKey List.find?
  rw [hb1]
  dsimp only
  unfold List.find?
  rw [hb2]

end StackAccountWindows

/-! ## Order-independent CPI slice composition and arbitrary buffer layouts -/

section OrderIndependentCpi

open WireAuto.CpiBufAuto (inAccMem)

/-- Runtime invariants and `[lo, hi)` scratch confinement preserved throughout a stack CPI setup. -/
structure CpiScratchFrame (lo hi : Ptr) (s₀ s : SvmState) : Prop where
  sp : s.stackSp = lo
  handler : s.cpiHandler = s₀.cpiHandler
  caller : s.callerProgramId = s₀.callerProgramId
  txAlloc : s.txDataAllocated = s₀.txDataAllocated
  slot : s.slot = s₀.slot
  trace : s.cpiTrace = s₀.cpiTrace
  outside : ∀ x : Ptr, (x.toNat < lo.toNat ∨ hi.toNat ≤ x.toNat) → s.mem x = s₀.mem x

namespace CpiScratchFrame

theorem agreeAbove {lo hi : Ptr} {s₀ s : SvmState} (h : CpiScratchFrame lo hi s₀ s) :
    ∀ x : Ptr, hi.toNat ≤ x.toNat → s.mem x = s₀.mem x :=
  fun x hx => h.outside x (Or.inr hx)

theorem agreeAccMem {lo hi : Ptr} {s₀ s : SvmState} (h : CpiScratchFrame lo hi s₀ s)
    (hiBound : hi.toNat ≤ STACK_MEM_HI.toNat) :
    ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s₀.mem x :=
  fun x hx => h.agreeAbove x (Nat.le_trans hiBound hx)

theorem of_alloc {reserve : UInt64} {s₀ s : SvmState} {lo : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (run : stackAlloc reserve s₀ = .ok lo s) :
    CpiScratchFrame lo s₀.stackSp s₀ s := by
  obtain ⟨hl, rfl⟩ := (stackAlloc_ok_iff ..).mp run
  rw [aligned] at hl
  subst hl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem step {lo hi : Ptr} {s₀ s t : SvmState} {W : Ptr → Prop}
    (prev : CpiScratchFrame lo hi s₀ s)
    (sp : t.stackSp = s.stackSp) (handler : t.cpiHandler = s.cpiHandler)
    (caller : t.callerProgramId = s.callerProgramId) (txAlloc : t.txDataAllocated = s.txDataAllocated)
    (slot : t.slot = s.slot) (trace : t.cpiTrace = s.cpiTrace)
    (frame : memEqOutside t.mem s.mem W)
    (confined : ∀ x, W x → lo.toNat ≤ x.toNat ∧ x.toNat < hi.toNat) :
    CpiScratchFrame lo hi s₀ t :=
  ⟨sp.trans prev.sp, handler.trans prev.handler, caller.trans prev.caller,
    txAlloc.trans prev.txAlloc, slot.trans prev.slot, trace.trans prev.trace, fun x hx =>
    (frame x fun hw => by
      have ⟨hl, hh⟩ := confined x hw
      exact hx.elim (by omega) (by omega)).trans (prev.outside x hx)⟩

theorem stepSpan {lo hi p : Ptr} {w : Nat} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s) (bounds : lo.toNat ≤ p.toNat ∧ p.toNat + w ≤ hi.toNat)
    (sp : t.stackSp = s.stackSp) (handler : t.cpiHandler = s.cpiHandler)
    (caller : t.callerProgramId = s.callerProgramId) (txAlloc : t.txDataAllocated = s.txDataAllocated)
    (slot : t.slot = s.slot) (trace : t.cpiTrace = s.cpiTrace)
    (frame : ∀ x, ¬ inSpanNat p w x → t.mem x = s.mem x) :
    CpiScratchFrame lo hi s₀ t :=
  prev.step sp handler caller txAlloc slot trace frame fun _ hx => by
    unfold inSpanNat at hx
    omega

theorem stepWithin {lo hi : Ptr} {s₀ s t : SvmState} {W : Ptr → Prop} {act : SolanaM Unit}
    (prev : CpiScratchFrame lo hi s₀ s) (writes : WritesWithin W act)
    (sp : PreservesStackSp act) (metaPres : PreservesMeta act) (tracePres : PreservesCpiTrace act)
    (txPres : ∀ a b, act a = .ok () b → b.txDataAllocated = a.txDataAllocated)
    (confined : ∀ x, W x → lo.toNat ≤ x.toNat ∧ x.toNat < hi.toNat)
    (run : act s = .ok () t) : CpiScratchFrame lo hi s₀ t :=
  have mp := metaPres s () t run
  prev.step (sp s () t run) mp.2.2.2.2.2.2.2 mp.2.2.2.2.2.2.1 (txPres s t run) mp.1
    (tracePres s () t run) (writes s () t run) confined

theorem stepInSpan {lo hi p w : Ptr} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s) (bounds : lo.toNat ≤ p.toNat ∧ p.toNat + w.toNat ≤ hi.toNat)
    (sp : t.stackSp = s.stackSp) (handler : t.cpiHandler = s.cpiHandler)
    (caller : t.callerProgramId = s.callerProgramId) (txAlloc : t.txDataAllocated = s.txDataAllocated)
    (slot : t.slot = s.slot) (trace : t.cpiTrace = s.cpiTrace)
    (frame : memEqOutside t.mem s.mem (inSpan p w)) :
    CpiScratchFrame lo hi s₀ t :=
  prev.step sp handler caller txAlloc slot trace frame fun _ hx => by
    unfold inSpan at hx
    omega

theorem step_storeU8 {lo hi base off : Ptr} {v : UInt8} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s)
    (bounds : lo.toNat ≤ (base + off).toNat ∧ (base + off).toNat + 1 ≤ hi.toNat)
    (run : storeU8 base off v s = .ok () t) :
    CpiScratchFrame lo hi s₀ t := by
  have w := WritesWithin.storeU8 base off v s () t run
  cases run
  exact prev.stepInSpan bounds rfl rfl rfl rfl rfl rfl w

theorem step_storeU32 {lo hi base off : Ptr} {v : UInt32} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s)
    (bounds : lo.toNat ≤ (base + off).toNat ∧ (base + off).toNat + 4 ≤ hi.toNat)
    (run : storeU32 base off v s = .ok () t) :
    CpiScratchFrame lo hi s₀ t := by
  have hlt := hi.toNat_lt
  have w := WritesWithin.storeU32 base off v (by omega) s () t run
  cases run
  exact prev.stepInSpan bounds rfl rfl rfl rfl rfl rfl w

theorem step_storeU64 {lo hi base off v : Ptr} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s)
    (bounds : lo.toNat ≤ (base + off).toNat ∧ (base + off).toNat + 8 ≤ hi.toNat)
    (run : storeU64 base off v s = .ok () t) :
    CpiScratchFrame lo hi s₀ t := by
  have hlt := hi.toNat_lt
  have w := WritesWithin.storeU64 base off v (by omega) s () t run
  cases run
  exact prev.stepInSpan bounds rfl rfl rfl rfl rfl rfl w

theorem step_pubkeyCopy {lo hi dst src : Ptr} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s)
    (bounds : lo.toNat ≤ dst.toNat ∧ dst.toNat + 32 ≤ hi.toNat)
    (run : pubkeyCopy dst src s = .ok () t) :
    CpiScratchFrame lo hi s₀ t := by
  have hlt := hi.toNat_lt
  have w := WritesWithin.pubkeyCopy dst src (by omega) s () t run
  unfold LeanSVM.pubkeyCopy rawLoadU64 rawStoreU64 at run
  simp only [Bind.bind, SolanaM.bind] at run
  cases run
  exact prev.stepInSpan bounds rfl rfl rfl rfl rfl rfl w

theorem step_writeMetasList {lo hi p : Ptr} {entries : List MetaEntry} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s)
    (bounds : lo.toNat ≤ p.toNat ∧ p.toNat + 16 * entries.length ≤ hi.toNat)
    (run : writeMetasList p entries s = .ok () t) :
    CpiScratchFrame lo hi s₀ t := by
  have hlt := hi.toNat_lt
  have sm := writeMetasList_ok_spec entries p s t (by omega) run
  exact prev.stepSpan bounds sm.1 sm.2.1 sm.2.2.1 sm.2.2.2.1 sm.2.2.2.2.1
    (metas_trace p entries s () t run) sm.2.2.2.2.2.2

theorem step_writeInfosList {lo hi p : Ptr} {views : List AccountView} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s)
    (bounds : lo.toNat ≤ p.toNat ∧ p.toNat + 56 * views.length ≤ hi.toNat)
    (hiLim : hi.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ views, AccWindow a)
    (run : writeInfosList p views s = .ok () t) :
    CpiScratchFrame lo hi s₀ t := by
  have si := writeInfosList_accMem_spec (by omega) windows (prev.agreeAccMem hiLim) run
  exact prev.stepSpan bounds si.1 si.2.1 si.2.2.1 si.2.2.2.1 si.2.2.2.2.1 si.2.2.2.2.2.1
    si.2.2.2.2.2.2.2

theorem step_writeInstruction {lo hi p pk mp nm dp dl : Ptr} {s₀ s t : SvmState}
    (prev : CpiScratchFrame lo hi s₀ s)
    (bounds : lo.toNat ≤ p.toNat ∧ p.toNat + 40 ≤ hi.toNat)
    (run : CPI.writeInstruction p pk mp nm dp dl s = .ok () t) :
    CpiScratchFrame lo hi s₀ t := by
  have hlt := hi.toNat_lt
  have sp := writeInstruction_ok_spec p pk mp nm dp dl s t (by omega) run
  have slot : t.slot = s.slot := by
    cases run
    rfl
  have tr : t.cpiTrace = s.cpiTrace := by
    cases run
    rfl
  exact prev.stepSpan bounds sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1 slot tr sp.2.2.2.2.2.2.2.2.2

end CpiScratchFrame

/-- Decoded CPI metas slice ready in `s.mem` below `STACK_MEM_HI`. -/
def MetasReady (s : SvmState) (metasPtr : Ptr) (entries : List MetaEntry) : Prop :=
  metasPtr.toNat + 16 * entries.length ≤ STACK_MEM_HI.toNat ∧
    decodeCpiMetas s.mem metasPtr entries.length = expectedCpiMetasList entries

theorem MetasReady.of_write {s t : SvmState} {metasPtr : Ptr} {entries : List MetaEntry}
    (bound : metasPtr.toNat + 16 * entries.length ≤ STACK_MEM_HI.toNat)
    (run : writeMetasList metasPtr entries s = .ok () t) :
    MetasReady t metasPtr entries :=
  have lt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  ⟨bound, (writeMetasList_ok_spec entries metasPtr s t (by omega) run).2.2.2.2.2.1⟩

theorem MetasReady.preserve {s t : SvmState} {metasPtr : Ptr} {entries : List MetaEntry} {W : Ptr → Prop}
    (ready : MetasReady s metasPtr entries) (frame : memEqOutside t.mem s.mem W)
    (disj : ∀ x, inSpanNat metasPtr (16 * entries.length) x → ¬ W x) :
    MetasReady t metasPtr entries :=
  have hb := ready.1
  have lt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  ⟨hb, (decodeCpiMetas_congr metasPtr entries.length (by omega)
    fun x hx => frame x (disj x hx)).trans ready.2⟩

/-- Decoded CPI infos slice ready in `s.mem` below `STACK_MEM_HI`, matching `s₀`'s account headers. -/
def InfosReady (s₀ s : SvmState) (infosPtr : Ptr) (views : List AccountView) : Prop :=
  infosPtr.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat ∧
    decodeCpiInfos s.mem infosPtr views.length = expectedCpiInfosList s₀ infosPtr views

theorem InfosReady.of_write {s₀ s t : SvmState} {infosPtr : Ptr} {views : List AccountView}
    (bound : infosPtr.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ views, AccWindow a)
    (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s₀.mem x)
    (run : writeInfosList infosPtr views s = .ok () t) :
    InfosReady s₀ t infosPtr views :=
  ⟨bound, (writeInfosList_accMem_spec bound windows agree run).2.2.2.2.2.2.1⟩

theorem InfosReady.preserve {s₀ s t : SvmState} {infosPtr : Ptr} {views : List AccountView} {W : Ptr → Prop}
    (ready : InfosReady s₀ s infosPtr views) (frame : memEqOutside t.mem s.mem W)
    (disj : ∀ x, inSpanNat infosPtr (56 * views.length) x → ¬ W x) :
    InfosReady s₀ t infosPtr views :=
  have hb := ready.1
  have lt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  ⟨hb, (decodeCpiInfos_congr infosPtr views.length (by omega)
    fun x hx => frame x (disj x hx)).trans ready.2⟩

/-- Decoded `SolInstruction` 40-byte header ready in `s.mem` below `STACK_MEM_HI`. -/
def IxHdrReady (s : SvmState) (ixPtr pk mp nm dp dl : Ptr) : Prop :=
  ixPtr.toNat + 40 ≤ STACK_MEM_HI.toNat ∧
    s.readU64 ixPtr = pk ∧ s.readU64 (ixPtr + 8) = mp ∧ s.readU64 (ixPtr + 16) = nm ∧
    s.readU64 (ixPtr + 24) = dp ∧ s.readU64 (ixPtr + 32) = dl

theorem IxHdrReady.of_write {s t : SvmState} {ixPtr pk mp nm dp dl : Ptr}
    (bound : ixPtr.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (run : CPI.writeInstruction ixPtr pk mp nm dp dl s = .ok () t) :
    IxHdrReady t ixPtr pk mp nm dp dl :=
  have lt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have sp := writeInstruction_ok_spec ixPtr pk mp nm dp dl s t (by omega) run
  ⟨bound, sp.2.2.2.2.1, sp.2.2.2.2.2.1, sp.2.2.2.2.2.2.1, sp.2.2.2.2.2.2.2.1, sp.2.2.2.2.2.2.2.2.1⟩

theorem IxHdrReady.preserve {s t : SvmState} {ixPtr pk mp nm dp dl : Ptr} {W : Ptr → Prop}
    (ready : IxHdrReady s ixPtr pk mp nm dp dl) (frame : memEqOutside t.mem s.mem W)
    (disj : ∀ x, inSpanNat ixPtr 40 x → ¬ W x) :
    IxHdrReady t ixPtr pk mp nm dp dl := by
  have lt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hb := ready.1
  have w8 : (8 : UInt64).toNat = 8 := rfl
  have rd (off : Ptr) (ho : off.toNat + 8 ≤ 40) : t.readU64 (ixPtr + off) = s.readU64 (ixPtr + off) := by
    have pOff : (ixPtr + off).toNat = ixPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      frame x (disj x (by
        unfold inSpan at hx
        unfold inSpanNat
        omega))
  have r0 := rd 0 (by decide)
  rw [u64_add_0] at r0
  exact ⟨hb, r0.trans ready.2.1, (rd 8 (by decide)).trans ready.2.2.1,
    (rd 16 (by decide)).trans ready.2.2.2.1, (rd 24 (by decide)).trans ready.2.2.2.2.1,
    (rd 32 (by decide)).trans ready.2.2.2.2.2⟩

/-- Arbitrary caller/scratch byte sequence preserved across subsequent disjoint stack writes. -/
def BytesReady (s : SvmState) (p : Ptr) (bytes : List UInt8) : Prop :=
  p.toNat + bytes.length ≤ 2 ^ 64 ∧ memReadBytes s.mem p bytes.length = bytes

theorem BytesReady.of_u8 {s : SvmState} {p : Ptr} {v : UInt8} (nw : p.toNat + 1 ≤ 2 ^ 64)
    (h : s.readU8 p = v) : BytesReady s p [v] :=
  ⟨nw, congrArg (· :: []) h⟩

theorem BytesReady.of_u32 {s : SvmState} {p : Ptr} {v : UInt32} (nw : p.toNat + 4 ≤ 2 ^ 64)
    (h : s.readU32 p = v) : BytesReady s p (u32ToLeBytes v) :=
  ⟨nw, (memReadBytes_4_eq_u32ToLeBytes s.mem p).trans (congrArg u32ToLeBytes h)⟩

theorem BytesReady.of_u64 {s : SvmState} {p : Ptr} {v : UInt64} (nw : p.toNat + 8 ≤ 2 ^ 64)
    (h : s.readU64 p = v) : BytesReady s p (u64ToLeBytes v) :=
  ⟨nw, (memReadBytes_8_eq_u64ToLeBytes s.mem p).trans (congrArg u64ToLeBytes h)⟩

theorem BytesReady.of_pubkey {s : SvmState} {p : Ptr} {pk : Pubkey} (nw : p.toNat + 32 ≤ 2 ^ 64)
    (h : readPubkey s p = pk) : BytesReady s p (pubkeyToBytes pk) :=
  ⟨nw, (memReadBytes_32_eq_pubkeyToBytes s p).trans (congrArg pubkeyToBytes h)⟩

theorem BytesReady.of_storeU8 {s t : SvmState} {base off : Ptr} {v : UInt8}
    (nw : (base + off).toNat + 1 ≤ 2 ^ 64) (run : storeU8 base off v s = .ok () t) :
    BytesReady t (base + off) [v] :=
  BytesReady.of_u8 nw ((storeU8_ok_iff base off v () s t).mp run ▸ readU8_writeU8_same s (base + off) v)

theorem BytesReady.of_storeU32 {s t : SvmState} {base off : Ptr} {v : UInt32}
    (nw : (base + off).toNat + 4 ≤ 2 ^ 64) (run : storeU32 base off v s = .ok () t) :
    BytesReady t (base + off) (u32ToLeBytes v) :=
  BytesReady.of_u32 nw ((storeU32_ok_iff base off v () s t).mp run ▸ readU32_writeU32_same s (base + off) v)

theorem BytesReady.of_storeU64 {s t : SvmState} {base off v : Ptr}
    (nw : (base + off).toNat + 8 ≤ 2 ^ 64) (run : storeU64 base off v s = .ok () t) :
    BytesReady t (base + off) (u64ToLeBytes v) :=
  BytesReady.of_u64 nw ((storeU64_ok_iff base off v () s t).mp run ▸ SvmState.readU64_writeU64_same s (base + off) v)

theorem BytesReady.of_pubkeyCopy {s t : SvmState} {dst src : Ptr}
    (hDisj : spansDisjoint dst 32 src 32) (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64)
    (run : pubkeyCopy dst src s = .ok () t) :
    BytesReady t dst (pubkeyToBytes (readPubkey s src)) :=
  BytesReady.of_pubkey hd ((pubkeyCopy_ok_iff dst src s t hDisj hd hs).mp run ▸
    readPubkey_writePubkey_same s dst (readPubkey s src) hd)

theorem BytesReady.append {s : SvmState} {p : Ptr} {xs ys : List UInt8}
    (hx : BytesReady s p xs) (hy : BytesReady s (p + UInt64.ofNat xs.length) ys)
    (nw : p.toNat + (xs.length + ys.length) ≤ 2 ^ 64) : BytesReady s p (xs ++ ys) := by
  refine ⟨?_, ?_⟩
  · rw [List.length_append]
    exact nw
  · rw [List.length_append, memReadBytes_add, hx.2, hy.2]

theorem BytesReady.of_eqOn {s t : SvmState} {p : Ptr} {bytes : List UInt8}
    (ready : BytesReady s p bytes) (eqOn : ∀ x, inSpanNat p bytes.length x → t.mem x = s.mem x) :
    BytesReady t p bytes := by
  refine ⟨ready.1, ?_⟩
  rw [CpiInvokeSpec.bytesEq]
  refine (SvmState.readBytes_eq_of_mem_eq t s p bytes.length ready.1 fun x lo hi =>
    eqOn x ⟨lo, hi⟩).trans ?_
  rw [← CpiInvokeSpec.bytesEq]
  exact ready.2

theorem BytesReady.preserve {s t : SvmState} {p : Ptr} {bytes : List UInt8} {W : Ptr → Prop}
    (ready : BytesReady s p bytes) (frame : memEqOutside t.mem s.mem W)
    (disj : ∀ x, inSpanNat p bytes.length x → ¬ W x) :
    BytesReady t p bytes :=
  ready.of_eqOn fun x hx => frame x (disj x hx)

/-- Recover `s.readU64 p = v` directly from `BytesReady s p (u64ToLeBytes v)`. -/
theorem BytesReady.to_readU64 {s : SvmState} {p v : Ptr}
    (ready : BytesReady s p (u64ToLeBytes v)) : s.readU64 p = v := by
  rw [← memReadU64_eq_readU64 s p]
  exact u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes s.mem p).symm.trans ready.2)

/-- Decoded signer seed group preserved across subsequent disjoint stack writes. -/
def SeedGroupReady (s : SvmState) (seedsArr : Ptr) (n : Nat) (bytes : List UInt8) : Prop :=
  decodeSignerSeedGroup s.mem seedsArr n = some bytes

theorem SeedGroupReady.nil (s : SvmState) (seedsArr : Ptr) : SeedGroupReady s seedsArr 0 [] := rfl

theorem SeedGroupReady.cons {s : SvmState} {seedsArr : Ptr} {part : ByteSlice} {restLen : Nat}
    {tail : List UInt8}
    (ptr : s.readU64 seedsArr = part.ptr) (len : s.readU64 (seedsArr + 8) = part.len)
    (lenLe : part.len ≤ MAX_PDA_SEED_LEN) (ptrNz : part.len ≠ 0 → part.ptr ≠ 0)
    (next : SeedGroupReady s (seedsArr + 16) restLen tail) :
    SeedGroupReady s seedsArr (restLen + 1) (memReadBytes s.mem part.ptr part.len.toNat ++ tail) := by
  have bLen : decide (part.len > MAX_PDA_SEED_LEN) = false := decide_eq_false (UInt64.not_lt.mpr lenLe)
  have bNz : (part.len != 0 && part.ptr == 0) = false := by
    by_cases hl : part.len = 0
    · simp [hl]
    · simp [beq_eq_false_iff_ne.mpr (ptrNz hl)]
  unfold SeedGroupReady decodeSignerSeedGroup
  dsimp only
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, ptr, len, bLen, bNz]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  unfold SeedGroupReady at next
  rw [next]

/-- Build `SeedGroupReady` from an explicit `BytesReady` seed slice without `memReadBytes` rewriting. -/
theorem SeedGroupReady.consBytes {s : SvmState} {seedsArr : Ptr} {part : ByteSlice} {restLen : Nat}
    {bytes tail : List UInt8}
    (ptr : s.readU64 seedsArr = part.ptr) (len : s.readU64 (seedsArr + 8) = part.len)
    (lenLe : part.len ≤ MAX_PDA_SEED_LEN) (ptrNz : part.len ≠ 0 → part.ptr ≠ 0)
    (hLen : bytes.length = part.len.toNat) (ready : BytesReady s part.ptr bytes)
    (next : SeedGroupReady s (seedsArr + 16) restLen tail) :
    SeedGroupReady s seedsArr (restLen + 1) (bytes ++ tail) := by
  have h := SeedGroupReady.cons ptr len lenLe ptrNz next
  rw [← hLen, ready.2] at h
  exact h

/-- Pre-verified stack scratch budget `[buf, s.stackSp)` of size `reserve` bytes below `STACK_MEM_HI`. -/
structure CpiScratchBudget (s : SvmState) (reserve : UInt64) (buf : Ptr) : Prop where
  room : StackRoom s reserve.toNat
  bufNz : reserve < s.stackSp
  bufEq : buf = s.stackSp - reserve

namespace CpiScratchBudget

theorem of_room {s : SvmState} {reserve : UInt64} (room : StackRoom s reserve.toNat)
    (bufNz : reserve < s.stackSp) : CpiScratchBudget s reserve (s.stackSp - reserve) :=
  ⟨room, bufNz, rfl⟩

theorem alloc_frame {s : SvmState} {reserve : UInt64}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (room : StackRoom s reserve.toNat) (bufNz : reserve < s.stackSp) :
    let buf := s.stackSp - reserve
    let s0 : SvmState := { s with stackSp := buf }
    stackAlloc reserve s = .ok buf s0 ∧ CpiScratchBudget s reserve buf ∧
      CpiScratchFrame buf s.stackSp s s0 := by
  have ha := stackAlloc_ok reserve s
  rw [aligned] at ha
  exact ⟨ha, of_room room bufNz, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩

theorem alloc_frame_eq {s : SvmState} {reserve buf : UInt64}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (room : StackRoom s reserve.toNat) (bufNz : reserve < s.stackSp)
    (bufEq : s.stackSp - reserve = buf) :
    stackAlloc reserve s = .ok buf { s with stackSp := buf } ∧ CpiScratchBudget s reserve buf ∧
      CpiScratchFrame buf s.stackSp s { s with stackSp := buf } := by
  subst bufEq
  exact alloc_frame aligned room bufNz

theorem bNat {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf) :
    buf.toNat = s.stackSp.toNat - reserve.toNat :=
  b.bufEq ▸ u64_sub_toNat_noWrap b.room.1

theorem spBounds {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf) :
    s.stackSp.toNat - reserve.toNat ≤ buf.toNat ∧ buf.toNat ≤ s.stackSp.toNat := by
  rw [b.bNat]
  exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩

theorem bPos {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf) :
    0 < buf.toNat := by
  have hb := b.bNat
  have hr := b.room.1
  have hlt := UInt64.lt_iff_toNat_lt.mp b.bufNz
  omega

theorem off_toNat {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {k : Ptr} (hk : k.toNat ≤ reserve.toNat) : (buf + k).toNat = buf.toNat + k.toNat := by
  have hb := b.bNat
  have hr1 := b.room.1
  have hlt := s.stackSp.toNat_lt
  exact u64_add_toNat_noWrap (by omega)

theorem off_ne_zero {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {k : Ptr} (hk : k.toNat ≤ reserve.toNat) : buf + k ≠ 0 := by
  intro h
  have eq := congrArg UInt64.toNat h
  rw [b.off_toNat hk] at eq
  have hp := b.bPos
  change buf.toNat + k.toNat = 0 at eq
  omega

theorem nz0 {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf) : buf ≠ 0 := by
  have h := b.off_ne_zero (k := 0) (Nat.zero_le _)
  rw [u64_add_0] at h
  exact h

theorem fit {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {k : Ptr} {w : Nat} (hw : k.toNat + w ≤ reserve.toNat) :
    buf.toNat ≤ (buf + k).toNat ∧ (buf + k).toNat + w ≤ s.stackSp.toNat := by
  rw [b.off_toNat (Nat.le_trans (Nat.le_add_right _ w) hw)]
  have top : buf.toNat + reserve.toNat = s.stackSp.toNat := b.bNat.symm ▸ Nat.sub_add_cancel b.room.1
  exact ⟨Nat.le_add_right _ _, top ▸ Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left hw _⟩

theorem fit0 {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {w : Nat} (hw : w ≤ reserve.toNat) : buf.toNat ≤ buf.toNat ∧ buf.toNat + w ≤ s.stackSp.toNat := by
  have h := b.fit (k := 0) (w := w) (by simpa only [UInt64.toNat_zero, Nat.zero_add] using hw)
  rw [u64_add_0] at h
  exact h

theorem hi {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {k : Ptr} {w : Nat} (hw : k.toNat + w ≤ reserve.toNat) : (buf + k).toNat + w ≤ STACK_MEM_HI.toNat :=
  Nat.le_trans (b.fit hw).2 b.room.2

theorem hi0 {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {w : Nat} (hw : w ≤ reserve.toNat) : buf.toNat + w ≤ STACK_MEM_HI.toNat :=
  Nat.le_trans (b.fit0 hw).2 b.room.2

theorem lim {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {k : Ptr} {w : Nat} (hw : k.toNat + w ≤ reserve.toNat) : (buf + k).toNat + w < 2 ^ 64 :=
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  Nat.lt_of_le_of_lt (b.hi hw) stackLt

theorem lim0 {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {w : Nat} (hw : w ≤ reserve.toNat) : buf.toNat + w < 2 ^ 64 :=
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  Nat.lt_of_le_of_lt (b.hi0 hw) stackLt

theorem disjNat {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {k1 k2 : Ptr} {w1 w2 : Nat} (h1 : k1.toNat + w1 ≤ reserve.toNat) (h2 : k2.toNat + w2 ≤ reserve.toNat)
    (sep : k1.toNat + w1 ≤ k2.toNat ∨ k2.toNat + w2 ≤ k1.toNat) {x : Ptr}
    (hx : inSpanNat (buf + k1) w1 x) : ¬ inSpanNat (buf + k2) w2 x := by
  have o1 := b.off_toNat (Nat.le_trans (Nat.le_add_right _ w1) h1)
  have o2 := b.off_toNat (Nat.le_trans (Nat.le_add_right _ w2) h2)
  rcases sep with h | h
  · intro hy
    exact Nat.not_le_of_lt (Nat.add_assoc _ _ _ ▸ o1 ▸ hx.2)
      (Nat.le_trans (Nat.add_le_add_left h _) (o2 ▸ hy.1))
  · intro hy
    exact Nat.not_le_of_lt (Nat.add_assoc _ _ _ ▸ o2 ▸ hy.2)
      (Nat.le_trans (Nat.add_le_add_left h _) (o1 ▸ hx.1))

theorem disjSpan {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {k1 k2 w2 : Ptr} {w1 : Nat} (h1 : k1.toNat + w1 ≤ reserve.toNat) (h2 : k2.toNat + w2.toNat ≤ reserve.toNat)
    (sep : k1.toNat + w1 ≤ k2.toNat ∨ k2.toNat + w2.toNat ≤ k1.toNat) {x : Ptr}
    (hx : inSpanNat (buf + k1) w1 x) : ¬ inSpan (buf + k2) w2 x := by
  have h := b.disjNat h1 h2 sep hx
  intro hy
  exact h hy

theorem combineWrites {s : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s reserve buf)
    {k k1 k2 : Ptr} {w w1 w2 : Nat} {s0 s1 s2 : SvmState}
    (hk1 : k1.toNat + w1 ≤ reserve.toNat) (hk2 : k2.toNat + w2 ≤ reserve.toNat) (hk : k.toNat + w ≤ reserve.toNat)
    (sub1 : k.toNat ≤ k1.toNat ∧ k1.toNat + w1 ≤ k.toNat + w)
    (sub2 : k.toNat ≤ k2.toNat ∧ k2.toNat + w2 ≤ k.toNat + w)
    (m1 : ∀ x, ¬ inSpanNat (buf + k1) w1 x → s1.mem x = s0.mem x)
    (m2 : ∀ x, ¬ inSpanNat (buf + k2) w2 x → s2.mem x = s1.mem x) :
    ∀ x, ¬ inSpanNat (buf + k) w x → s2.mem x = s0.mem x := by
  have ok0 := b.off_toNat (Nat.le_trans (Nat.le_add_right _ w) hk)
  have ok1 := b.off_toNat (Nat.le_trans (Nat.le_add_right _ w1) hk1)
  have ok2 := b.off_toNat (Nat.le_trans (Nat.le_add_right _ w2) hk2)
  intro x hx
  have n2 : ¬ inSpanNat (buf + k2) w2 x := fun h => hx (by
    unfold inSpanNat at h ⊢
    omega)
  have n1 : ¬ inSpanNat (buf + k1) w1 x := fun h => hx (by
    unfold inSpanNat at h ⊢
    omega)
  exact (m2 x n2).trans (m1 x n1)

theorem storeU8_step {s₀ : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s₀ reserve buf)
    {k : Ptr} (hk : k.toNat + 1 ≤ reserve.toNat) {v : UInt8} {s t : SvmState}
    (run : storeU8 (buf + k) 0 v s = .ok () t) :
    BytesReady t (buf + k) [v] ∧ ∀ x, ¬ inSpanNat (buf + k) 1 x → t.mem x = s.mem x := by
  have nw : (buf + k + 0).toNat + 1 ≤ 2 ^ 64 := by
    rw [u64_add_0]
    exact Nat.le_of_lt (b.lim hk)
  have rd := BytesReady.of_storeU8 nw run
  rw [u64_add_0] at rd
  have w := WritesWithin.storeU8 (buf + k) 0 v s () t run
  refine ⟨rd, fun x hx => w x fun hy => hx ?_⟩
  rw [← u64_add_0 (buf + k)]
  exact hy

theorem storeU64_pair {s₀ : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s₀ reserve buf)
    {k : Ptr} (hk : k.toNat + 16 ≤ reserve.toNat) {v0 v1 : Ptr} {s0 s1 s2 : SvmState}
    (h0 : storeU64 (buf + k) 0 v0 s0 = .ok () s1) (h8 : storeU64 (buf + k) 8 v1 s1 = .ok () s2) :
    BytesReady s2 (buf + k) (u64ToLeBytes v0) ∧
      BytesReady s2 (buf + k + 8) (u64ToLeBytes v1) ∧
      ∀ x, ¬ inSpanNat (buf + k) 16 x → s2.mem x = s0.mem x := by
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hk0 : k.toNat + 8 ≤ reserve.toNat := by omega
  have hk8 : (k + 8).toNat + 8 ≤ reserve.toNat := by
    have kLt := reserve.toNat_lt
    have k8Lt : k.toNat + 8 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap k8Lt, h8n]
    omega
  have ha0 : (buf + k + 0).toNat = buf.toNat + k.toNat := by
    rw [u64_add_0]
    exact b.off_toNat (Nat.le_trans (Nat.le_add_right _ 8) hk0)
  have ha8 : buf + k + 8 = buf + (k + 8) := UInt64.add_assoc buf k 8
  have nw0 : (buf + k + 0).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_0]
    exact Nat.le_of_lt (b.lim hk0)
  have nw8 : (buf + k + 8).toNat + 8 ≤ 2 ^ 64 := by
    rw [ha8]
    exact Nat.le_of_lt (b.lim hk8)
  have r0 := BytesReady.of_storeU64 nw0 h0
  rw [u64_add_0] at r0
  have r1 := BytesReady.of_storeU64 nw8 h8
  have w0 := WritesWithin.storeU64 (buf + k) 0 v0 nw0 s0 () s1 h0
  have w1 := WritesWithin.storeU64 (buf + k) 8 v1 nw8 s1 () s2 h8
  have w1' : ∀ x, ¬ inSpanNat (buf + (k + 8)) 8 x → s2.mem x = s1.mem x := fun x hx =>
    w1 x fun hy => hx (ha8 ▸ hy)
  have w0' : ∀ x, ¬ inSpanNat (buf + k) 8 x → s1.mem x = s0.mem x := fun x hx =>
    w0 x fun hy => hx (by
      rw [← u64_add_0 (buf + k)]
      exact hy)
  have r0' := r0.preserve (W := inSpanNat (buf + (k + 8)) 8)
    (fun x hx => w1' x hx) (fun x hx => b.disjNat hk0 hk8 (Or.inl (by
      have k8Lt : k.toNat + 8 < 2 ^ 64 := by
        have := reserve.toNat_lt
        omega
      rw [u64_add_toNat_noWrap k8Lt, h8n]
      exact Nat.le_refl _)) hx)
  have wComb : ∀ x, ¬ inSpanNat (buf + k) 16 x → s2.mem x = s0.mem x := by
    have k8Lt : k.toNat + 8 < 2 ^ 64 := by
      have := reserve.toNat_lt
      omega
    have k8Eq : (k + 8).toNat = k.toNat + 8 := by
      rw [u64_add_toNat_noWrap k8Lt, h8n]
    exact b.combineWrites hk0 hk8 hk ⟨Nat.le_refl _, by omega⟩
      ⟨by omega, by
        rw [k8Eq]
        exact Nat.le_refl _⟩ w0' w1'
  exact ⟨r0', r1, wComb⟩

theorem storeU8_u64_pair {s₀ : SvmState} {reserve buf : UInt64} (b : CpiScratchBudget s₀ reserve buf)
    {k : Ptr} (hk : k.toNat + 9 ≤ reserve.toNat) {v0 : UInt8} {v1 : Ptr} {s0 s1 s2 : SvmState}
    (h0 : storeU8 (buf + k) 0 v0 s0 = .ok () s1) (h1 : storeU64 (buf + k) 1 v1 s1 = .ok () s2) :
    BytesReady s2 (buf + k) ([v0] ++ u64ToLeBytes v1) ∧
      ∀ x, ¬ inSpanNat (buf + k) 9 x → s2.mem x = s0.mem x := by
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have hk0 : k.toNat + 1 ≤ reserve.toNat := by omega
  have hk1 : (k + 1).toNat + 8 ≤ reserve.toNat := by
    have kLt := reserve.toNat_lt
    have k1Lt : k.toNat + 1 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap k1Lt, h1n]
    omega
  have ha1 : buf + k + 1 = buf + (k + 1) := UInt64.add_assoc buf k 1
  have nw1 : (buf + k + 1).toNat + 8 ≤ 2 ^ 64 := by
    rw [ha1]
    exact Nat.le_of_lt (b.lim hk1)
  obtain ⟨r0, w0⟩ := b.storeU8_step hk0 h0
  have r1 := BytesReady.of_storeU64 nw1 h1
  have w1 := WritesWithin.storeU64 (buf + k) 1 v1 nw1 s1 () s2 h1
  have w1' : ∀ x, ¬ inSpanNat (buf + (k + 1)) 8 x → s2.mem x = s1.mem x := fun x hx =>
    w1 x fun hy => hx (ha1 ▸ hy)
  have k1Eq : (k + 1).toNat = k.toNat + 1 := by
    have kLt := reserve.toNat_lt
    have k1Lt : k.toNat + 1 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap k1Lt, h1n]
  have r0' := r0.preserve (W := inSpanNat (buf + (k + 1)) 8) w1' fun x hx =>
    b.disjNat hk0 hk1 (Or.inl (k1Eq ▸ Nat.le_refl (k.toNat + 1))) hx
  have len9 : [v0].length + (u64ToLeBytes v1).length = 9 := rfl
  have wComb := b.combineWrites hk0 hk1 hk ⟨Nat.le_refl _, by omega⟩
    ⟨by omega, by
      rw [k1Eq]
      exact Nat.le_refl _⟩ w0 w1'
  exact ⟨r0'.append r1 (len9 ▸ Nat.le_of_lt (b.lim hk)), wComb⟩

theorem step_op_u64 {s₀ s0 s1 s2 : SvmState} {reserve buf k : Ptr} {v0 : UInt8} {v1 : Ptr}
    (b : CpiScratchBudget s₀ reserve buf) (scIn : CpiScratchFrame buf s₀.stackSp s₀ s0)
    (hk : k.toNat + 9 ≤ reserve.toNat)
    (h0 : storeU8 (buf + k) 0 v0 s0 = .ok () s1) (h1 : storeU64 (buf + k) 1 v1 s1 = .ok () s2) :
    CpiScratchFrame buf s₀.stackSp s₀ s2 ∧ BytesReady s2 (buf + k) ([v0] ++ u64ToLeBytes v1) ∧
      ∀ x, ¬ inSpanNat (buf + k) 9 x → s2.mem x = s0.mem x := by
  have ⟨ready, wMem⟩ := b.storeU8_u64_pair hk h0 h1
  have bnds : buf.toNat ≤ (buf + k).toNat ∧ (buf + k).toNat + 9 ≤ s₀.stackSp.toNat := by
    have hk0 : k.toNat ≤ reserve.toNat := by omega
    have ok := b.off_toNat hk0
    have bn := b.bNat
    have hr := b.room.1
    omega
  have sp1 : s1.stackSp = s0.stackSp := by
    cases h0
    rfl
  have hd1 : s1.cpiHandler = s0.cpiHandler := by
    cases h0
    rfl
  have cl1 : s1.callerProgramId = s0.callerProgramId := by
    cases h0
    rfl
  have tx1 : s1.txDataAllocated = s0.txDataAllocated := by
    cases h0
    rfl
  have sl1 : s1.slot = s0.slot := by
    cases h0
    rfl
  have tr1 : s1.cpiTrace = s0.cpiTrace := by
    cases h0
    rfl
  have sp2 : s2.stackSp = s1.stackSp := by
    cases h1
    rfl
  have hd2 : s2.cpiHandler = s1.cpiHandler := by
    cases h1
    rfl
  have cl2 : s2.callerProgramId = s1.callerProgramId := by
    cases h1
    rfl
  have tx2 : s2.txDataAllocated = s1.txDataAllocated := by
    cases h1
    rfl
  have sl2 : s2.slot = s1.slot := by
    cases h1
    rfl
  have tr2 : s2.cpiTrace = s1.cpiTrace := by
    cases h1
    rfl
  exact ⟨scIn.stepSpan bnds (sp2.trans sp1) (hd2.trans hd1) (cl2.trans cl1)
    (tx2.trans tx1) (sl2.trans sl1) (tr2.trans tr1) wMem, ready, wMem⟩

theorem op_u64_seq {s₀ s0 : SvmState} {reserve buf : Ptr}
    (b : CpiScratchBudget s₀ reserve buf) (scIn : CpiScratchFrame buf s₀.stackSp s₀ s0)
    (k : Ptr) (v0 : UInt8) (v1 : Ptr) (hk : k.toNat + 9 ≤ reserve.toNat) :
    ∃ s2, (storeU8 (buf + k) 0 v0 >>= fun _ => storeU64 (buf + k) 1 v1) s0 = .ok () s2 ∧
      CpiScratchFrame buf s₀.stackSp s₀ s2 ∧ BytesReady s2 (buf + k) ([v0] ++ u64ToLeBytes v1) ∧
      ∀ x, ¬ inSpanNat (buf + k) 9 x → s2.mem x = s0.mem x := by
  obtain ⟨s1, h0⟩ := storeU8_ok (buf + k) 0 v0 s0
  obtain ⟨s2, h1⟩ := storeU64_ok (buf + k) 1 v1 s1
  have ⟨sc2, ready, wMem⟩ := b.step_op_u64 scIn hk h0 h1
  exact ⟨s2, bind_unit_ok h0 h1, sc2, ready, wMem⟩

end CpiScratchBudget

theorem BytesReady.preserveSpan {s₀ s t : SvmState} {reserve buf k1 k2 : Ptr} {w1 w2 : Nat}
    {bytes : List UInt8}
    (ready : BytesReady s (buf + k1) bytes) (b : CpiScratchBudget s₀ reserve buf)
    (hk1 : k1.toNat + w1 ≤ reserve.toNat) (hk2 : k2.toNat + w2 ≤ reserve.toNat)
    (lenEq : bytes.length = w1) (sep : k1.toNat + w1 ≤ k2.toNat ∨ k2.toNat + w2 ≤ k1.toNat)
    (outside : ∀ x, ¬ inSpanNat (buf + k2) w2 x → t.mem x = s.mem x) :
    BytesReady t (buf + k1) bytes :=
  ready.preserve outside fun _ hx =>
    b.disjNat hk1 hk2 sep (lenEq ▸ hx)

theorem BytesReady.preserveSpan2 {s₀ s m t : SvmState} {reserve buf k1 k2 k3 : Ptr}
    {w1 w2 w3 : Nat} {bytes : List UInt8}
    (ready : BytesReady s (buf + k1) bytes) (b : CpiScratchBudget s₀ reserve buf)
    (hk1 : k1.toNat + w1 ≤ reserve.toNat) (hk2 : k2.toNat + w2 ≤ reserve.toNat)
    (hk3 : k3.toNat + w3 ≤ reserve.toNat) (lenEq : bytes.length = w1)
    (sep12 : k1.toNat + w1 ≤ k2.toNat ∨ k2.toNat + w2 ≤ k1.toNat)
    (sep13 : k1.toNat + w1 ≤ k3.toNat ∨ k3.toNat + w3 ≤ k1.toNat)
    (outM : ∀ x, ¬ inSpanNat (buf + k2) w2 x → m.mem x = s.mem x)
    (outT : ∀ x, ¬ inSpanNat (buf + k3) w3 x → t.mem x = m.mem x) :
    BytesReady t (buf + k1) bytes :=
  (ready.preserveSpan b hk1 hk2 lenEq sep12 outM).preserveSpan b hk1 hk3 lenEq sep13 outT

/-- Marshaling order for the CPI `SolAccountMeta` and `SolAccountInfo` arrays. -/
inductive CpiMarshalOrder where
  | metasFirst
  | infosFirst
  deriving DecidableEq, Repr

/-- Arbitrary placement of the three CPI stack buffers and optional PDA signer descriptors. -/
structure CpiBufLayout where
  ixPtr : Ptr
  metasPtr : Ptr
  infosPtr : Ptr
  entries : List MetaEntry
  views : List AccountView
  groups : Ptr := 0
  count : Ptr := 0

/-- Extract syscall invocation arguments for an arbitrary `CpiBufLayout`. -/
def CpiBufLayout.call (L : CpiBufLayout) : CpiCallArgs :=
  ⟨L.ixPtr, L.infosPtr, UInt64.ofNat L.views.length, L.groups, L.count⟩

/-- Canonical `metas`-before-`infos` buffer placement starting at `buf`. -/
def metasFirstLayout (buf : Ptr) (entries : List MetaEntry) (views : List AccountView)
    (groups count : Ptr := 0) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + UInt64.ofNat (40 + 16 * entries.length), entries, views, groups, count⟩

/-- Canonical `infos`-before-`metas` buffer placement starting at `buf`. -/
def infosFirstLayout (buf : Ptr) (entries : List MetaEntry) (views : List AccountView)
    (groups count : Ptr := 0) : CpiBufLayout :=
  ⟨buf, buf + UInt64.ofNat (40 + 56 * views.length), buf + 40, entries, views, groups, count⟩

/-- Mutually disjoint placement of the instruction, meta, and info spans inside `[lo, hi)` below `STACK_MEM_HI`. -/
structure CpiBufLayout.Fits (L : CpiBufLayout) (lo hi : Ptr) : Prop where
  ixBounds : lo.toNat ≤ L.ixPtr.toNat ∧ L.ixPtr.toNat + 40 ≤ hi.toNat
  metasBounds : lo.toNat ≤ L.metasPtr.toNat ∧ L.metasPtr.toNat + 16 * L.entries.length ≤ hi.toNat
  infosBounds : lo.toNat ≤ L.infosPtr.toNat ∧ L.infosPtr.toNat + 56 * L.views.length ≤ hi.toNat
  stackLimit : hi.toNat ≤ STACK_MEM_HI.toNat
  disjIxMetas : L.ixPtr.toNat + 40 ≤ L.metasPtr.toNat ∨
    L.metasPtr.toNat + 16 * L.entries.length ≤ L.ixPtr.toNat
  disjIxInfos : L.ixPtr.toNat + 40 ≤ L.infosPtr.toNat ∨
    L.infosPtr.toNat + 56 * L.views.length ≤ L.ixPtr.toNat
  disjMetasInfos : L.metasPtr.toNat + 16 * L.entries.length ≤ L.infosPtr.toNat ∨
    L.infosPtr.toNat + 56 * L.views.length ≤ L.metasPtr.toNat
  metasCount : L.entries.length ≤ 255
  viewsCount : L.views.length ≤ 255

theorem CpiBufLayout.Fits.of_metasFirst {buf lo hi : Ptr} {entries : List MetaEntry}
    {views : List AccountView} {groups count : Ptr}
    (loBound : lo.toNat ≤ buf.toNat)
    (hiBound : buf.toNat + 40 + 16 * entries.length + 56 * views.length ≤ hi.toNat)
    (limit : hi.toNat ≤ STACK_MEM_HI.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255) :
    (metasFirstLayout buf entries views groups count).Fits lo hi := by
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have mOff : (buf + 40).toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have iOff : (buf + UInt64.ofNat (40 + 16 * entries.length)).toNat = buf.toNat + (40 + 16 * entries.length) :=
    u64_add_ofNat_toNat_noWrap (by omega)
  refine ⟨⟨loBound, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, limit, Or.inl ?_, Or.inl ?_, Or.inl ?_, mc, vc⟩
  · dsimp only [metasFirstLayout]
    omega
  · dsimp only [metasFirstLayout]
    rw [mOff]
    omega
  · dsimp only [metasFirstLayout]
    rw [mOff]
    omega
  · dsimp only [metasFirstLayout]
    rw [iOff]
    omega
  · dsimp only [metasFirstLayout]
    rw [iOff]
    omega
  · dsimp only [metasFirstLayout]
    rw [mOff]
    omega
  · dsimp only [metasFirstLayout]
    rw [iOff]
    omega
  · dsimp only [metasFirstLayout]
    rw [mOff, iOff]
    omega

theorem CpiBufLayout.Fits.of_infosFirst {buf lo hi : Ptr} {entries : List MetaEntry}
    {views : List AccountView} {groups count : Ptr}
    (loBound : lo.toNat ≤ buf.toNat)
    (hiBound : buf.toNat + 40 + 56 * views.length + 16 * entries.length ≤ hi.toNat)
    (limit : hi.toNat ≤ STACK_MEM_HI.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255) :
    (infosFirstLayout buf entries views groups count).Fits lo hi := by
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have iOff : (buf + 40).toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have mOff : (buf + UInt64.ofNat (40 + 56 * views.length)).toNat = buf.toNat + (40 + 56 * views.length) :=
    u64_add_ofNat_toNat_noWrap (by omega)
  refine ⟨⟨loBound, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, limit, Or.inl ?_, Or.inl ?_, Or.inr ?_, mc, vc⟩
  · dsimp only [infosFirstLayout]
    omega
  · dsimp only [infosFirstLayout]
    rw [mOff]
    omega
  · dsimp only [infosFirstLayout]
    rw [mOff]
    omega
  · dsimp only [infosFirstLayout]
    rw [iOff]
    omega
  · dsimp only [infosFirstLayout]
    rw [iOff]
    omega
  · dsimp only [infosFirstLayout]
    rw [mOff]
    omega
  · dsimp only [infosFirstLayout]
    rw [iOff]
    omega
  · dsimp only [infosFirstLayout]
    rw [mOff, iOff]
    omega

/-- Convenience `CpiBufLayout.Fits` builder for canonical `metasFirstLayout` inside a `CpiScratchBudget`. -/
theorem CpiScratchBudget.fits_metasFirst {s : SvmState} {reserve buf : UInt64}
    (b : CpiScratchBudget s reserve buf) {entries : List MetaEntry} {views : List AccountView}
    {groups count : Ptr} (lenFit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255) :
    (metasFirstLayout buf entries views groups count).Fits buf s.stackSp := by
  have hBn : buf.toNat + 40 + 16 * entries.length + 56 * views.length ≤ s.stackSp.toNat := by
    have bn := b.bNat
    have hr := b.room.1
    omega
  exact CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) hBn b.room.2 mc vc

/-- Assemble `CpiInvokeSpec` from order-independent slice readiness certificates at syscall state `u`. -/
theorem CpiInvokeSpec.of_slices {lo : Ptr} {s₀ u : SvmState} {L : CpiBufLayout}
    {program : AccountView} {ix : ByteSlice}
    (frame : CpiScratchFrame lo s₀.stackSp s₀ u)
    (metas : MetasReady u L.metasPtr L.entries)
    (infos : InfosReady s₀ u L.infosPtr L.views)
    (hdr : IxHdrReady u L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) ix.ptr ix.len) :
    CpiInvokeSpec s₀ u L.call program ix L.entries L.views := by
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have en : (UInt64.ofNat L.entries.length).toNat = L.entries.length := by
    have hb := metas.1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have vn : (UInt64.ofNat L.views.length).toNat = L.views.length := by
    have hb := infos.1
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨hdr.2.1, hdr.2.2.2.2.1, hdr.2.2.2.2.2, ?_, ?_, infos.1, frame.agreeAbove, frame.handler,
    frame.caller, frame.trace⟩
  · change decodeCpiMetas u.mem (u.readU64 (L.ixPtr + 8)) (u.readU64 (L.ixPtr + 16)).toNat = _
    rw [hdr.2.2.1, hdr.2.2.2.1, en]
    exact metas.2
  · change decodeCpiInfos u.mem L.infosPtr (UInt64.ofNat L.views.length).toNat = _
    rw [vn]
    exact infos.2

/-- Write the three CPI descriptors in the requested order (`metasFirst` or `infosFirst`). -/
def marshalLayout (order : CpiMarshalOrder) (L : CpiBufLayout) (program : AccountView)
    (ix : ByteSlice) : SolanaM Unit := do
  match order with
  | .metasFirst =>
    writeMetasList L.metasPtr L.entries
    writeInfosList L.infosPtr L.views
  | .infosFirst =>
    writeInfosList L.infosPtr L.views
    writeMetasList L.metasPtr L.entries
  CPI.writeInstruction L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) ix.ptr ix.len

/-- Order-flexible signed CPI wrapper using an arbitrary layout function `L buf`. -/
@[inline] def invokeLayout (reserve : UInt64) (order : CpiMarshalOrder) (L : Ptr → CpiBufLayout)
    (program : AccountView) (ix : ByteSlice) : SolanaM Unit := do
  let buf ← stackAlloc reserve
  let lay := L buf
  marshalLayout order lay program ix
  let rc ← sysInvokeSignedC lay.ixPtr lay.infosPtr (UInt64.ofNat lay.views.length) lay.groups lay.count
  SolanaM.require (rc == 0) rc

/-- Signed CPI wrapper placing `SolAccountMeta` entries before `SolAccountInfo` entries. -/
@[inline] def invokeMetasFirst (reserve : UInt64) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) (groups count : Ptr) : SolanaM Unit :=
  invokeLayout reserve .metasFirst (fun buf => metasFirstLayout buf entries views groups count) program ix

/-- Canonical unsigned CPI buffer layout (`groups = 0, count = 0`) parameterized by array order. -/
def unsignedLayout (buf : Ptr) (entries : List MetaEntry) (views : List AccountView) :
    CpiMarshalOrder → CpiBufLayout
  | .metasFirst => metasFirstLayout buf entries views 0 0
  | .infosFirst => infosFirstLayout buf entries views 0 0

/-- Order-flexible unsigned CPI wrapper (`groups = 0, count = 0`). -/
@[inline] def invokeUnsigned (reserve : UInt64) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView)
    (order : CpiMarshalOrder := .metasFirst) : SolanaM Unit :=
  invokeLayout reserve order (fun buf => unsignedLayout buf entries views order) program ix

/-- Generalized marshaler theorem supporting both array orders, arbitrary disjoint placements, prior stack
writes (`CpiScratchFrame`), and `STACK_MEM_HI` account windows (`AccWindow`). -/
theorem marshalLayout_spec {lo hi : Ptr} {s₀ s u : SvmState} {order : CpiMarshalOrder}
    {L : CpiBufLayout} {program : AccountView} {ix : ByteSlice}
    (fit : L.Fits lo hi) (scratch : CpiScratchFrame lo hi s₀ s)
    (hiBound : hi.toNat ≤ s₀.stackSp.toNat) (windows : ∀ a ∈ L.views, AccWindow a)
    (run : marshalLayout order L program ix s = .ok () u) :
    CpiInvokeSpec s₀ u L.call program ix L.entries L.views ∧ CpiScratchFrame lo hi s₀ u := by
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have lim := fit.stackLimit
  have agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s₀.mem x := scratch.agreeAccMem lim
  have finishHdr : ∀ {w : SvmState}, CpiScratchFrame lo hi s₀ w → MetasReady w L.metasPtr L.entries →
      InfosReady s₀ w L.infosPtr L.views →
      CPI.writeInstruction L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) ix.ptr ix.len w =
        .ok () u →
      CpiInvokeSpec s₀ u L.call program ix L.entries L.views ∧ CpiScratchFrame lo hi s₀ u := by
    intro w scW mW iW hIx
    have ix2 := fit.ixBounds.2
    have metas2 := fit.metasBounds.2
    have infos2 := fit.infosBounds.2
    have sp := writeInstruction_ok_spec L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length)
      ix.ptr ix.len w u (by omega) hIx
    have slot : u.slot = w.slot := by
      cases hIx
      rfl
    have tr : u.cpiTrace = w.cpiTrace := by
      cases hIx
      rfl
    have scU := scW.stepSpan fit.ixBounds sp.1 sp.2.1 sp.2.2.1 sp.2.2.2.1 slot tr sp.2.2.2.2.2.2.2.2.2
    have mU := mW.preserve sp.2.2.2.2.2.2.2.2.2 fun x hm hi' => by
      unfold inSpanNat at hm hi'
      rcases fit.disjIxMetas with h | h
      · omega
      · omega
    have iU := iW.preserve sp.2.2.2.2.2.2.2.2.2 fun x hin hi' => by
      unfold inSpanNat at hin hi'
      rcases fit.disjIxInfos with h | h
      · omega
      · omega
    have hU := IxHdrReady.of_write (by omega) hIx
    exact ⟨CpiInvokeSpec.of_slices ⟨scU.sp, scU.handler, scU.caller, scU.txAlloc, scU.slot, scU.trace,
      fun x hx => scU.outside x (hx.imp id (Nat.le_trans hiBound))⟩ mU iU hU, scU⟩
  cases order with
  | metasFirst =>
    unfold marshalLayout at run
    obtain ⟨⟨⟩, v, hM, hRest⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, w, hI, hIx⟩ := (bind_ok_iff ..).mp hRest
    have metas2 := fit.metasBounds.2
    have infos2 := fit.infosBounds.2
    have sm := writeMetasList_ok_spec L.entries L.metasPtr s v (by omega) hM
    have trV : v.cpiTrace = s.cpiTrace := metas_trace L.metasPtr L.entries s () v hM
    have scV := scratch.stepSpan fit.metasBounds sm.1 sm.2.1 sm.2.2.1 sm.2.2.2.1 sm.2.2.2.2.1 trV
      sm.2.2.2.2.2.2
    have mV := MetasReady.of_write (by omega) hM
    have si := writeInfosList_accMem_spec (by omega) windows (scV.agreeAccMem lim) hI
    have scW := scV.stepSpan fit.infosBounds si.1 si.2.1 si.2.2.1 si.2.2.2.1 si.2.2.2.2.1 si.2.2.2.2.2.1
      si.2.2.2.2.2.2.2
    have mW := mV.preserve si.2.2.2.2.2.2.2 fun x hm hin => by
      unfold inSpanNat at hm hin
      rcases fit.disjMetasInfos with h | h
      · omega
      · omega
    exact finishHdr scW mW ⟨by omega, si.2.2.2.2.2.2.1⟩ hIx
  | infosFirst =>
    unfold marshalLayout at run
    obtain ⟨⟨⟩, v, hI, hRest⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, w, hM, hIx⟩ := (bind_ok_iff ..).mp hRest
    have metas2 := fit.metasBounds.2
    have infos2 := fit.infosBounds.2
    have si := writeInfosList_accMem_spec (by omega) windows agree hI
    have scV := scratch.stepSpan fit.infosBounds si.1 si.2.1 si.2.2.1 si.2.2.2.1 si.2.2.2.2.1 si.2.2.2.2.2.1
      si.2.2.2.2.2.2.2
    have iV : InfosReady s₀ v L.infosPtr L.views := ⟨by omega, si.2.2.2.2.2.2.1⟩
    have sm := writeMetasList_ok_spec L.entries L.metasPtr v w (by omega) hM
    have trW : w.cpiTrace = v.cpiTrace := metas_trace L.metasPtr L.entries v () w hM
    have scW := scV.stepSpan fit.metasBounds sm.1 sm.2.1 sm.2.2.1 sm.2.2.2.1 sm.2.2.2.2.1 trW
      sm.2.2.2.2.2.2
    have mW := MetasReady.of_write (by omega) hM
    have iW := iV.preserve sm.2.2.2.2.2.2 fun x hin hm => by
      unfold inSpanNat at hin hm
      rcases fit.disjMetasInfos with h | h
      · omega
      · omega
    exact finishHdr scW mW iW hIx

/-- Constructive forward execution of `marshalLayout`, producing `CpiInvokeSpec` in any buffer order. -/
theorem marshalLayout_ok {lo hi : Ptr} {s₀ s : SvmState} (order : CpiMarshalOrder)
    (L : CpiBufLayout) (program : AccountView) (ix : ByteSlice)
    (fit : L.Fits lo hi) (scratch : CpiScratchFrame lo hi s₀ s)
    (hiBound : hi.toNat ≤ s₀.stackSp.toNat) (windows : ∀ a ∈ L.views, AccWindow a) :
    ∃ u, marshalLayout order L program ix s = .ok () u ∧
      CpiInvokeSpec s₀ u L.call program ix L.entries L.views ∧ CpiScratchFrame lo hi s₀ u := by
  have run : ∃ u, marshalLayout order L program ix s = .ok () u := by
    cases order with
    | metasFirst =>
      obtain ⟨v, hv⟩ := writeMetasList_ok L.entries L.metasPtr s
      obtain ⟨w, hw⟩ := writeInfosList_ok L.views L.infosPtr v
      obtain ⟨u, hu⟩ := writeInstruction_ok L.ixPtr program.keyPtr L.metasPtr
        (UInt64.ofNat L.entries.length) ix.ptr ix.len w
      exact ⟨u, (bind_ok_iff ..).mpr ⟨(), v, hv, (bind_ok_iff ..).mpr ⟨(), w, hw, hu⟩⟩⟩
    | infosFirst =>
      obtain ⟨v, hv⟩ := writeInfosList_ok L.views L.infosPtr s
      obtain ⟨w, hw⟩ := writeMetasList_ok L.entries L.metasPtr v
      obtain ⟨u, hu⟩ := writeInstruction_ok L.ixPtr program.keyPtr L.metasPtr
        (UInt64.ofNat L.entries.length) ix.ptr ix.len w
      exact ⟨u, (bind_ok_iff ..).mpr ⟨(), v, hv, (bind_ok_iff ..).mpr ⟨(), w, hw, hu⟩⟩⟩
  obtain ⟨u, hu⟩ := run
  exact ⟨u, hu, marshalLayout_spec fit scratch hiBound windows hu⟩

/-- Compose `writeMetasList`, `writeInfosList`, and `CPI.writeInstruction` within `[buf, buf + wAll)` in
`metasFirst` order, producing `CpiInvokeSpec`, updated `CpiScratchFrame`, and outside-span preservation. -/
theorem CpiScratchBudget.marshal_metasFirst_within {s₀ sIn sM sI u : SvmState} {reserve buf kM kI : Ptr}
    {wM wI wAll : Nat} {L : CpiBufLayout} (program : AccountView) (ix : ByteSlice)
    (b : CpiScratchBudget s₀ reserve buf) (fit : L.Fits buf s₀.stackSp)
    (scIn : CpiScratchFrame buf s₀.stackSp s₀ sIn) (windows : ∀ a ∈ L.views, AccWindow a)
    (eqIx : L.ixPtr = buf) (eqM : L.metasPtr = buf + kM) (eqI : L.infosPtr = buf + kI)
    (hwM : wM = 16 * L.entries.length) (hwI : wI = 56 * L.views.length)
    (hkA : wAll ≤ reserve.toNat) (hkIx : 40 ≤ wAll)
    (hkM : kM.toNat + wM ≤ wAll) (hkI : kI.toNat + wI ≤ wAll)
    (hM : writeMetasList L.metasPtr L.entries sIn = .ok () sM)
    (hI : writeInfosList L.infosPtr L.views sM = .ok () sI)
    (hX : CPI.writeInstruction L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length)
      ix.ptr ix.len sI = .ok () u) :
    CpiInvokeSpec s₀ u L.call program ix L.entries L.views ∧ (L.call.inv u).metasPtr = L.metasPtr ∧
      CpiScratchFrame buf s₀.stackSp s₀ u ∧ ∀ x, ¬ inSpanNat (buf + 0) wAll x → u.mem x = sIn.mem x := by
  have hRun : marshalLayout .metasFirst L program ix sIn = .ok () u :=
    bind_unit_ok hM (bind_unit_ok hI hX)
  have ⟨wire, scU⟩ := marshalLayout_spec fit scIn (Nat.le_refl _) windows hRun
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have sl := fit.stackLimit
  have ib := fit.ixBounds.2
  have mb := fit.metasBounds.2
  have limM : L.metasPtr.toNat + 16 * L.entries.length < 2 ^ 64 := by omega
  have limI : L.infosPtr.toNat + 56 * L.views.length ≤ STACK_MEM_HI.toNat :=
    Nat.le_trans fit.infosBounds.2 sl
  have limIxHi : L.ixPtr.toNat + 40 ≤ STACK_MEM_HI.toNat := Nat.le_trans ib sl
  have limIx : L.ixPtr.toNat + 40 ≤ 2 ^ 64 := by omega
  have mPtrEq : (L.call.inv u).metasPtr = L.metasPtr :=
    (IxHdrReady.of_write limIxHi hX).2.2.1
  have sm := writeMetasList_ok_spec L.entries L.metasPtr sIn sM limM hM
  have scM := scIn.stepSpan fit.metasBounds sm.1 sm.2.1 sm.2.2.1 sm.2.2.2.1 sm.2.2.2.2.1
    (metas_trace L.metasPtr L.entries sIn () sM hM) sm.2.2.2.2.2.2
  have si := writeInfosList_accMem_spec limI windows (scM.agreeAccMem b.room.2) hI
  have sp := writeInstruction_ok_spec L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length)
    ix.ptr ix.len sI u limIx hX
  have wM' : ∀ x, ¬ inSpanNat (buf + kM) wM x → sM.mem x = sIn.mem x := fun x hx => by
    rw [← eqM, hwM] at hx
    exact sm.2.2.2.2.2.2 x hx
  have wI' : ∀ x, ¬ inSpanNat (buf + kI) wI x → sI.mem x = sM.mem x := fun x hx => by
    rw [← eqI, hwI] at hx
    exact si.2.2.2.2.2.2.2 x hx
  have wX' : ∀ x, ¬ inSpanNat (buf + 0) 40 x → u.mem x = sI.mem x := fun x hx => by
    rw [u64_add_0, ← eqIx] at hx
    exact sp.2.2.2.2.2.2.2.2.2 x hx
  have h0 : (0 : Ptr).toNat = 0 := rfl
  have wMI := b.combineWrites (k := 0) (w := wAll) (k1 := kM) (w1 := wM) (k2 := kI) (w2 := wI)
    (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ wM' wI'
  have wAllMem := b.combineWrites (k := 0) (w := wAll) (k1 := 0) (w1 := wAll) (k2 := 0) (w2 := 40)
    (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ wMI wX'
  exact ⟨wire, mPtrEq, scU, wAllMem⟩

/-- Backward soundness for `invokeLayout` across arbitrary array orderings and `STACK_MEM_HI` windows. -/
theorem invokeLayout_spec {reserve : UInt64} {order : CpiMarshalOrder} {L : Ptr → CpiBufLayout}
    {s t : SvmState} {program : AccountView} {ix : ByteSlice}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (room : StackRoom s reserve.toNat)
    (fit : (L (s.stackSp - reserve)).Fits (s.stackSp - reserve) s.stackSp)
    (windows : ∀ a ∈ (L (s.stackSp - reserve)).views, AccWindow a)
    (run : invokeLayout reserve order L program ix s = .ok () t) :
    let lay := L (s.stackSp - reserve)
    let call := lay.call
    ∃ u, marshalLayout order lay program ix { s with stackSp := s.stackSp - reserve } = .ok () u ∧
      CpiInvokeSpec s u call program ix lay.entries lay.views ∧ SignedCpiCallSpec call u t ∧
      StepFrame (writableByte call u) reserve.toNat s t := by
  intro lay call
  obtain ⟨p, v, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hp, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [aligned] at hp
  subst p
  obtain ⟨⟨⟩, u, prep, invoke⟩ := (bind_ok_iff ..).mp run
  have sys : CpiStep call 0 u t := cpi_require_rc0_elim (err := id) invoke
  have scratch : CpiScratchFrame (s.stackSp - reserve) s.stackSp s { s with stackSp := s.stackSp - reserve } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have ⟨wire, scU⟩ := marshalLayout_spec fit scratch (Nat.le_refl _) windows prep
  have hSub : (s.stackSp - reserve).toNat = s.stackSp.toNat - reserve.toNat := u64_sub_toNat_noWrap room.1
  have hr1 := room.1
  have result := signedCall_of_run sys
  refine ⟨u, prep, wire, result, ⟨?_, ?_, result.frame.slotEq.trans scU.slot⟩⟩
  · intro x outside
    have above : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
    have hSp : u.stackSp = s.stackSp - reserve := scU.sp
    exact (result.frame.mem x fun h => h.elim (fun h => by
      rw [hSp] at h
      omega) (fun hw => outside (Or.inr hw))).trans (wire.above x above)
  · have hs := result.frame.stack
    unfold StackStep at hs ⊢
    rw [scU.sp] at hs
    omega

/-- `inAccMem` specialization of `invokeLayout_spec`. -/
theorem invokeLayout_inAccMem_spec {reserve : UInt64} {order : CpiMarshalOrder} {L : Ptr → CpiBufLayout}
    {s t : SvmState} {program : AccountView} {ix : ByteSlice}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (room : StackRoom s reserve.toNat)
    (fit : (L (s.stackSp - reserve)).Fits (s.stackSp - reserve) s.stackSp)
    (mems : ∀ a ∈ (L (s.stackSp - reserve)).views, inAccMem a 88)
    (run : invokeLayout reserve order L program ix s = .ok () t) :
    let lay := L (s.stackSp - reserve)
    let call := lay.call
    ∃ u, marshalLayout order lay program ix { s with stackSp := s.stackSp - reserve } = .ok () u ∧
      CpiInvokeSpec s u call program ix lay.entries lay.views ∧ SignedCpiCallSpec call u t ∧
      StepFrame (writableByte call u) reserve.toNat s t :=
  invokeLayout_spec aligned room fit (fun a ha => AccWindow.of_inAccMem (mems a ha)) run

/-- Backward soundness for `invokeMetasFirst` with `AccWindow` account bounds. -/
theorem invokeMetasFirst_spec {reserve : UInt64} {s t : SvmState} {program : AccountView} {ix : ByteSlice}
    {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (windows : ∀ a ∈ views, AccWindow a)
    (run : invokeMetasFirst reserve program ix entries views groups count s = .ok () t) :
    let buf := s.stackSp - reserve
    let call := (metasFirstLayout buf entries views groups count).call
    ∃ u, marshalLayout .metasFirst (metasFirstLayout buf entries views groups count) program ix
        { s with stackSp := buf } = .ok () u ∧
      CpiInvokeSpec s u call program ix entries views ∧ SignedCpiCallSpec call u t ∧
      StepFrame (writableByte call u) reserve.toNat s t := by
  have hr1 := room.1
  have hFit : (s.stackSp - reserve).toNat + 40 + 16 * entries.length + 56 * views.length ≤ s.stackSp.toNat := by
    rw [u64_sub_toNat_noWrap hr1]
    omega
  exact invokeLayout_spec (L := fun buf => metasFirstLayout buf entries views groups count) aligned room
    (CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) hFit room.2 mc vc) windows run

/-- `inAccMem` specialization of `invokeMetasFirst_spec`. -/
theorem invokeMetasFirst_inAccMem_spec {reserve : UInt64} {s t : SvmState} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (run : invokeMetasFirst reserve program ix entries views groups count s = .ok () t) :
    let buf := s.stackSp - reserve
    let call := (metasFirstLayout buf entries views groups count).call
    ∃ u, marshalLayout .metasFirst (metasFirstLayout buf entries views groups count) program ix
        { s with stackSp := buf } = .ok () u ∧
      CpiInvokeSpec s u call program ix entries views ∧ SignedCpiCallSpec call u t ∧
      StepFrame (writableByte call u) reserve.toNat s t :=
  invokeMetasFirst_spec aligned fit room mc vc (fun a ha => AccWindow.of_inAccMem (mems a ha)) run

/-- Backward soundness for `invokeUnsigned` in both array orders with `AccWindow` account bounds. -/
theorem invokeUnsigned_spec {reserve : UInt64} {order : CpiMarshalOrder} {s t : SvmState}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (windows : ∀ a ∈ views, AccWindow a)
    (run : invokeUnsigned reserve program ix entries views order s = .ok () t) :
    let buf := s.stackSp - reserve
    let lay := unsignedLayout buf entries views order
    let call := lay.call
    ∃ u, marshalLayout order lay program ix { s with stackSp := buf } = .ok () u ∧
      CpiInvokeSpec s u call program ix entries views ∧ SignedCpiCallSpec call u t ∧
      StepFrame (writableByte call u) reserve.toNat s t := by
  have hr1 := room.1
  have hFit : (s.stackSp - reserve).toNat + 40 + 16 * entries.length + 56 * views.length ≤ s.stackSp.toNat := by
    rw [u64_sub_toNat_noWrap hr1]
    omega
  cases order with
  | metasFirst =>
    exact invokeLayout_spec (L := fun buf => unsignedLayout buf entries views .metasFirst) aligned room
      (CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) hFit room.2 mc vc) windows run
  | infosFirst =>
    have hFitI : (s.stackSp - reserve).toNat + 40 + 56 * views.length + 16 * entries.length ≤ s.stackSp.toNat := by
      omega
    exact invokeLayout_spec (L := fun buf => unsignedLayout buf entries views .infosFirst) aligned room
      (CpiBufLayout.Fits.of_infosFirst (Nat.le_refl _) hFitI room.2 mc vc) windows run

/-- Backward soundness for existing `invokeSigned` under `STACK_MEM_HI` (`inAccMem`) account bounds. -/
theorem invokeSigned_inAccMem_spec {reserve : UInt64} {s t : SvmState} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (run : invokeSigned reserve program ix entries views groups count s = .ok () t) :
    let buf := s.stackSp - reserve
    let call := callArgs buf entries views groups count
    ∃ u, marshal call program ix entries views { s with stackSp := buf } = .ok () u ∧
      CpiInvokeSpec s u call program ix entries views ∧ SignedCpiCallSpec call u t ∧
      StepFrame (writableByte call u) reserve.toNat s t := by
  have hr1 := room.1
  have hFit : (s.stackSp - reserve).toNat + 40 + 16 * entries.length + 56 * views.length ≤ s.stackSp.toNat := by
    rw [u64_sub_toNat_noWrap hr1]
    omega
  have lfit := CpiBufLayout.Fits.of_metasFirst (groups := groups) (count := count) (Nat.le_refl _)
    hFit room.2 mc vc
  exact invokeLayout_inAccMem_spec (L := fun b => metasFirstLayout b entries views groups count)
    (order := .infosFirst) aligned room lfit mems run

end OrderIndependentCpi

/-! ## Constructive forward CPI execution, privileges, and post-writeback readback -/

section CpiForwardSection

open WireAuto.CpiBufAuto (inAccMem)

/-- Derive `cpiSignedBySeeds` forward from a pre-decoded seed group and valid PDA digest. -/
theorem cpiSignedBySeeds_of_decoded {mem : Ptr → UInt8} {progId : List UInt8}
    {keyPtr group seedsArr numSeeds : Ptr} {bytes : List UInt8}
    (groupNz : group ≠ 0) (numBound : numSeeds ≤ MAX_PDA_SEEDS)
    (arrNz : numSeeds ≠ 0 → seedsArr ≠ 0) (progLen : progId.length = 32)
    (ptrEq : memReadU64 mem group = seedsArr) (cntEq : memReadU64 mem (group + 8) = numSeeds)
    (decoded : decodeSignerSeedGroup mem seedsArr numSeeds.toNat = some bytes)
    (digest : pdaDerive bytes progId = memReadBytes mem keyPtr 32)
    (offCurve : Ed25519.isOffCurveBytes (pdaDerive bytes progId) = true) :
    cpiSignedBySeeds mem progId keyPtr group 1 = true := by
  have c1 : ((1 : UInt64) == 0) = false := rfl
  have c2 : decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false := by decide
  have sBound : decide (numSeeds > MAX_PDA_SEEDS) = false := decide_eq_false (UInt64.not_lt.mpr numBound)
  have sNz : (numSeeds != 0 && seedsArr == 0) = false := by
    by_cases hn : numSeeds = 0
    · simp [hn]
    · simp [beq_eq_false_iff_ne.mpr (arrNz hn)]
  have pNe : (progId.length != 32) = false := bne_eq_false_iff_eq.mpr progLen
  unfold cpiSignedBySeeds
  simp only [c1, c2, beq_eq_false_iff_ne.mpr groupNz, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  change cpiSignedBySeedsLoop mem progId keyPtr group (0 + 1) = true
  unfold cpiSignedBySeedsLoop
  dsimp only
  rw [ptrEq, cntEq, sBound, sNz, pNe]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, decoded]
  rw [show cpiSignedBySeedsLoop mem progId keyPtr (group + 16) 0 = false from rfl, Bool.or_false]
  rw [show pdaDerive bytes progId = Sha256.hash (bytes ++ progId ++ pdaMarkerBytes) from rfl] at offCurve digest
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr digest, offCurve⟩

/-- Ready bundle for a 1-byte PDA seed, its 16-byte `SolSignerSeed` descriptor, and 16-byte group header. -/
structure Seed1Ready (s : SvmState) (buf kSeed kDesc kGrp : Ptr) (bump : UInt8) : Prop where
  seed : BytesReady s (buf + kSeed) [bump]
  descPtr : BytesReady s (buf + kDesc) (u64ToLeBytes (buf + kSeed))
  descLen : BytesReady s (buf + kDesc + 8) (u64ToLeBytes 1)
  grpPtr : BytesReady s (buf + kGrp) (u64ToLeBytes (buf + kDesc))
  grpLen : BytesReady s (buf + kGrp + 8) (u64ToLeBytes 1)

theorem Seed1Ready.write {s₀ s0 s1 s2 s3 s4 s5 : SvmState} {reserve buf kAll kSeed kDesc kGrp : Ptr}
    {wAll : Nat} {bump : UInt8} (b : CpiScratchBudget s₀ reserve buf)
    (hkA : kAll.toNat + wAll ≤ reserve.toNat)
    (hkS : kSeed.toNat + 1 ≤ reserve.toNat) (hkD : kDesc.toNat + 16 ≤ reserve.toNat)
    (hkG : kGrp.toNat + 16 ≤ reserve.toNat)
    (subS : kAll.toNat ≤ kSeed.toNat ∧ kSeed.toNat + 1 ≤ kAll.toNat + wAll)
    (subD : kAll.toNat ≤ kDesc.toNat ∧ kDesc.toNat + 16 ≤ kAll.toNat + wAll)
    (subG : kAll.toNat ≤ kGrp.toNat ∧ kGrp.toNat + 16 ≤ kAll.toNat + wAll)
    (sepSD : kSeed.toNat + 1 ≤ kDesc.toNat ∨ kDesc.toNat + 16 ≤ kSeed.toNat)
    (sepSG : kSeed.toNat + 1 ≤ kGrp.toNat ∨ kGrp.toNat + 16 ≤ kSeed.toNat)
    (sepDG : kDesc.toNat + 16 ≤ kGrp.toNat ∨ kGrp.toNat + 16 ≤ kDesc.toNat)
    (hS : storeU8 (buf + kSeed) 0 bump s0 = .ok () s1)
    (hD0 : storeU64 (buf + kDesc) 0 (buf + kSeed) s1 = .ok () s2)
    (hD8 : storeU64 (buf + kDesc) 8 1 s2 = .ok () s3)
    (hG0 : storeU64 (buf + kGrp) 0 (buf + kDesc) s3 = .ok () s4)
    (hG8 : storeU64 (buf + kGrp) 8 1 s4 = .ok () s5) :
    Seed1Ready s5 buf kSeed kDesc kGrp bump ∧ ∀ x, ¬ inSpanNat (buf + kAll) wAll x → s5.mem x = s0.mem x := by
  obtain ⟨rS1, wS1⟩ := b.storeU8_step hkS hS
  obtain ⟨rD0_3, rD8_3, wD3⟩ := b.storeU64_pair hkD hD0 hD8
  obtain ⟨rG0_5, rG8_5, wG5⟩ := b.storeU64_pair hkG hG0 hG8
  have rS3 := rS1.preserve (W := inSpanNat (buf + kDesc) 16) wD3 fun x hx =>
    b.disjNat hkS hkD sepSD hx
  have rS5 := rS3.preserve (W := inSpanNat (buf + kGrp) 16) wG5 fun x hx =>
    b.disjNat hkS hkG sepSG hx
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hkD8 : (kDesc + 8).toNat + 8 ≤ reserve.toNat := by
    have kLt := reserve.toNat_lt
    have d8Lt : kDesc.toNat + 8 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap d8Lt, h8n]
    omega
  have hkD0 : kDesc.toNat + 8 ≤ reserve.toNat := by omega
  have sepD0 : kDesc.toNat + 8 ≤ kGrp.toNat ∨ kGrp.toNat + 16 ≤ kDesc.toNat := by omega
  have sepD8 : (kDesc + 8).toNat + 8 ≤ kGrp.toNat ∨ kGrp.toNat + 16 ≤ (kDesc + 8).toNat := by
    have kLt := reserve.toNat_lt
    have d8Lt : kDesc.toNat + 8 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap d8Lt, h8n]
    omega
  have rD0_5 := rD0_3.preserve (W := inSpanNat (buf + kGrp) 16) wG5 fun x hx =>
    b.disjNat hkD0 hkG sepD0 hx
  have rD8_5 := rD8_3.preserve (W := inSpanNat (buf + kGrp) 16) wG5 fun x hx =>
    b.disjNat hkD8 hkG sepD8 (UInt64.add_assoc buf kDesc 8 ▸ hx)
  have w13 := b.combineWrites hkS hkD hkA subS subD wS1 wD3
  have w05 := b.combineWrites hkA hkG hkA ⟨Nat.le_refl _, Nat.le_refl _⟩ subG w13 wG5
  exact ⟨⟨rS5, rD0_5, rD8_5, rG0_5, rG8_5⟩, w05⟩

theorem Seed1Ready.step {s₀ s0 s1 s2 s3 s4 s5 : SvmState} {reserve buf kAll kSeed kDesc kGrp : Ptr}
    {wAll : Nat} {bump : UInt8} (b : CpiScratchBudget s₀ reserve buf)
    (scIn : CpiScratchFrame buf s₀.stackSp s₀ s0)
    (hkA : kAll.toNat + wAll ≤ reserve.toNat)
    (hkS : kSeed.toNat + 1 ≤ reserve.toNat) (hkD : kDesc.toNat + 16 ≤ reserve.toNat)
    (hkG : kGrp.toNat + 16 ≤ reserve.toNat)
    (subS : kAll.toNat ≤ kSeed.toNat ∧ kSeed.toNat + 1 ≤ kAll.toNat + wAll)
    (subD : kAll.toNat ≤ kDesc.toNat ∧ kDesc.toNat + 16 ≤ kAll.toNat + wAll)
    (subG : kAll.toNat ≤ kGrp.toNat ∧ kGrp.toNat + 16 ≤ kAll.toNat + wAll)
    (sepSD : kSeed.toNat + 1 ≤ kDesc.toNat ∨ kDesc.toNat + 16 ≤ kSeed.toNat)
    (sepSG : kSeed.toNat + 1 ≤ kGrp.toNat ∨ kGrp.toNat + 16 ≤ kSeed.toNat)
    (sepDG : kDesc.toNat + 16 ≤ kGrp.toNat ∨ kGrp.toNat + 16 ≤ kDesc.toNat)
    (hS : storeU8 (buf + kSeed) 0 bump s0 = .ok () s1)
    (hD0 : storeU64 (buf + kDesc) 0 (buf + kSeed) s1 = .ok () s2)
    (hD8 : storeU64 (buf + kDesc) 8 1 s2 = .ok () s3)
    (hG0 : storeU64 (buf + kGrp) 0 (buf + kDesc) s3 = .ok () s4)
    (hG8 : storeU64 (buf + kGrp) 8 1 s4 = .ok () s5) :
    CpiScratchFrame buf s₀.stackSp s₀ s5 ∧ Seed1Ready s5 buf kSeed kDesc kGrp bump ∧
      ∀ x, ¬ inSpanNat (buf + kAll) wAll x → s5.mem x = s0.mem x := by
  have ⟨ready, wAllMem⟩ := Seed1Ready.write b hkA hkS hkD hkG subS subD subG sepSD sepSG sepDG hS hD0 hD8 hG0 hG8
  have bnds : buf.toNat ≤ (buf + kAll).toNat ∧ (buf + kAll).toNat + wAll ≤ s₀.stackSp.toNat := by
    have hk0 : kAll.toNat ≤ reserve.toNat := by omega
    have ok := b.off_toNat hk0
    have bn := b.bNat
    have hr := b.room.1
    omega
  have sp5 : s5.stackSp = s0.stackSp := by
    cases hS
    cases hD0
    cases hD8
    cases hG0
    cases hG8
    rfl
  have hd5 : s5.cpiHandler = s0.cpiHandler := by
    cases hS
    cases hD0
    cases hD8
    cases hG0
    cases hG8
    rfl
  have cl5 : s5.callerProgramId = s0.callerProgramId := by
    cases hS
    cases hD0
    cases hD8
    cases hG0
    cases hG8
    rfl
  have tx5 : s5.txDataAllocated = s0.txDataAllocated := by
    cases hS
    cases hD0
    cases hD8
    cases hG0
    cases hG8
    rfl
  have sl5 : s5.slot = s0.slot := by
    cases hS
    cases hD0
    cases hD8
    cases hG0
    cases hG8
    rfl
  have tr5 : s5.cpiTrace = s0.cpiTrace := by
    cases hS
    cases hD0
    cases hD8
    cases hG0
    cases hG8
    rfl
  exact ⟨scIn.stepSpan bnds sp5 hd5 cl5 tx5 sl5 tr5 wAllMem, ready, wAllMem⟩

theorem Seed1Ready.seq {s₀ s0 : SvmState} {reserve buf kAll kSeed kDesc kGrp : Ptr}
    {wAll : Nat} {bump : UInt8} (b : CpiScratchBudget s₀ reserve buf)
    (scIn : CpiScratchFrame buf s₀.stackSp s₀ s0)
    (hkA : kAll.toNat + wAll ≤ reserve.toNat)
    (hkS : kSeed.toNat + 1 ≤ reserve.toNat) (hkD : kDesc.toNat + 16 ≤ reserve.toNat)
    (hkG : kGrp.toNat + 16 ≤ reserve.toNat)
    (subS : kAll.toNat ≤ kSeed.toNat ∧ kSeed.toNat + 1 ≤ kAll.toNat + wAll)
    (subD : kAll.toNat ≤ kDesc.toNat ∧ kDesc.toNat + 16 ≤ kAll.toNat + wAll)
    (subG : kAll.toNat ≤ kGrp.toNat ∧ kGrp.toNat + 16 ≤ kAll.toNat + wAll)
    (sepSD : kSeed.toNat + 1 ≤ kDesc.toNat ∨ kDesc.toNat + 16 ≤ kSeed.toNat)
    (sepSG : kSeed.toNat + 1 ≤ kGrp.toNat ∨ kGrp.toNat + 16 ≤ kSeed.toNat)
    (sepDG : kDesc.toNat + 16 ≤ kGrp.toNat ∨ kGrp.toNat + 16 ≤ kDesc.toNat) :
    ∃ s5, (storeU8 (buf + kSeed) 0 bump >>= fun _ =>
        storeU64 (buf + kDesc) 0 (buf + kSeed) >>= fun _ =>
        storeU64 (buf + kDesc) 8 1 >>= fun _ =>
        storeU64 (buf + kGrp) 0 (buf + kDesc) >>= fun _ =>
        storeU64 (buf + kGrp) 8 1) s0 = .ok () s5 ∧
      CpiScratchFrame buf s₀.stackSp s₀ s5 ∧ Seed1Ready s5 buf kSeed kDesc kGrp bump ∧
      ∀ x, ¬ inSpanNat (buf + kAll) wAll x → s5.mem x = s0.mem x := by
  obtain ⟨s1, hS⟩ := storeU8_ok (buf + kSeed) 0 bump s0
  obtain ⟨s2, hD0⟩ := storeU64_ok (buf + kDesc) 0 (buf + kSeed) s1
  obtain ⟨s3, hD8⟩ := storeU64_ok (buf + kDesc) 8 1 s2
  obtain ⟨s4, hG0⟩ := storeU64_ok (buf + kGrp) 0 (buf + kDesc) s3
  obtain ⟨s5, hG8⟩ := storeU64_ok (buf + kGrp) 8 1 s4
  have ⟨sc5, ready, wAllMem⟩ := Seed1Ready.step b scIn hkA hkS hkD hkG subS subD subG sepSD sepSG sepDG
    hS hD0 hD8 hG0 hG8
  exact ⟨s5, bind_unit_ok hS (bind_unit_ok hD0 (bind_unit_ok hD8 (bind_unit_ok hG0 hG8))), sc5, ready, wAllMem⟩

theorem Seed1Ready.preserve {s₀ s t : SvmState} {reserve buf kSeed kDesc kGrp kW : Ptr} {wW : Nat} {bump : UInt8}
    (r : Seed1Ready s buf kSeed kDesc kGrp bump) (b : CpiScratchBudget s₀ reserve buf)
    (hkS : kSeed.toNat + 1 ≤ reserve.toNat) (hkD : kDesc.toNat + 16 ≤ reserve.toNat)
    (hkG : kGrp.toNat + 16 ≤ reserve.toNat) (hkW : kW.toNat + wW ≤ reserve.toNat)
    (sepSW : kSeed.toNat + 1 ≤ kW.toNat ∨ kW.toNat + wW ≤ kSeed.toNat)
    (sepDW : kDesc.toNat + 16 ≤ kW.toNat ∨ kW.toNat + wW ≤ kDesc.toNat)
    (sepGW : kGrp.toNat + 16 ≤ kW.toNat ∨ kW.toNat + wW ≤ kGrp.toNat)
    (outside : ∀ x, ¬ inSpanNat (buf + kW) wW x → t.mem x = s.mem x) :
    Seed1Ready t buf kSeed kDesc kGrp bump := by
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hkD0 : kDesc.toNat + 8 ≤ reserve.toNat := by omega
  have hkG0 : kGrp.toNat + 8 ≤ reserve.toNat := by omega
  have hkD8 : (kDesc + 8).toNat + 8 ≤ reserve.toNat := by
    have kLt := reserve.toNat_lt
    have d8Lt : kDesc.toNat + 8 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap d8Lt, h8n]
    omega
  have hkG8 : (kGrp + 8).toNat + 8 ≤ reserve.toNat := by
    have kLt := reserve.toNat_lt
    have g8Lt : kGrp.toNat + 8 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap g8Lt, h8n]
    omega
  have sepD0 : kDesc.toNat + 8 ≤ kW.toNat ∨ kW.toNat + wW ≤ kDesc.toNat := by omega
  have sepG0 : kGrp.toNat + 8 ≤ kW.toNat ∨ kW.toNat + wW ≤ kGrp.toNat := by omega
  have sepD8 : (kDesc + 8).toNat + 8 ≤ kW.toNat ∨ kW.toNat + wW ≤ (kDesc + 8).toNat := by
    have kLt := reserve.toNat_lt
    have d8Lt : kDesc.toNat + 8 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap d8Lt, h8n]
    omega
  have sepG8 : (kGrp + 8).toNat + 8 ≤ kW.toNat ∨ kW.toNat + wW ≤ (kGrp + 8).toNat := by
    have kLt := reserve.toNat_lt
    have g8Lt : kGrp.toNat + 8 < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap g8Lt, h8n]
    omega
  refine ⟨r.seed.preserve outside (fun x hx => b.disjNat hkS hkW sepSW hx),
    r.descPtr.preserve outside (fun x hx => b.disjNat hkD0 hkW sepD0 hx),
    r.descLen.preserve outside (fun x hx => b.disjNat hkD8 hkW sepD8 (UInt64.add_assoc buf kDesc 8 ▸ hx)),
    r.grpPtr.preserve outside (fun x hx => b.disjNat hkG0 hkW sepG0 hx),
    r.grpLen.preserve outside (fun x hx => b.disjNat hkG8 hkW sepG8 (UInt64.add_assoc buf kGrp 8 ▸ hx))⟩

theorem Seed1Ready.cpiSignedBySeeds {s₀ u : SvmState} {reserve buf kSeed kDesc kGrp : Ptr} {bump : UInt8}
    {keyPtr : Ptr} (r : Seed1Ready u buf kSeed kDesc kGrp bump) (b : CpiScratchBudget s₀ reserve buf)
    (hkS : kSeed.toNat + 1 ≤ reserve.toNat) (hkD : kDesc.toNat + 16 ≤ reserve.toNat)
    (hkG : kGrp.toNat + 16 ≤ reserve.toNat)
    (progLen : u.callerProgramId.length = 32)
    (pdaKey : pdaDerive [bump] u.callerProgramId = memReadBytes u.mem keyPtr 32)
    (pdaOff : Ed25519.isOffCurveBytes (pdaDerive [bump] u.callerProgramId) = true) :
    cpiSignedBySeeds u.mem u.callerProgramId keyPtr (buf + kGrp) 1 = true := by
  have maxSeedLen : (1 : UInt64) ≤ MAX_PDA_SEED_LEN := by decide
  have maxSeeds : (1 : UInt64) ≤ MAX_PDA_SEEDS := by decide
  have sSeed : SeedGroupReady u (buf + kDesc) 1 [bump] :=
    SeedGroupReady.consBytes (part := ⟨buf + kSeed, 1⟩) r.descPtr.to_readU64 r.descLen.to_readU64
      maxSeedLen (fun _ => b.off_ne_zero (Nat.le_trans (Nat.le_add_right _ 1) hkS)) rfl r.seed
      (SeedGroupReady.nil u (buf + kDesc + 16))
  exact cpiSignedBySeeds_of_decoded (numSeeds := 1)
    (b.off_ne_zero (Nat.le_trans (Nat.le_add_right _ 16) hkG)) maxSeeds
    (fun _ => b.off_ne_zero (Nat.le_trans (Nat.le_add_right _ 16) hkD)) progLen
    (memReadU64_eq_readU64 u (buf + kGrp) ▸ r.grpPtr.to_readU64)
    (memReadU64_eq_readU64 u (buf + kGrp + 8) ▸ r.grpLen.to_readU64)
    sSeed pdaKey pdaOff

theorem Seed1Ready.cpiSignedBySeeds_of_outside {s₀ sIn u : SvmState}
    {reserve buf kSeed kDesc kGrp kW : Ptr} {wW : Nat} {bump : UInt8} {target : AccountView}
    (r : Seed1Ready sIn buf kSeed kDesc kGrp bump) (b : CpiScratchBudget s₀ reserve buf)
    (wt : AccWindow target) (scU : CpiScratchFrame buf s₀.stackSp s₀ u)
    (hkS : kSeed.toNat + 1 ≤ reserve.toNat) (hkD : kDesc.toNat + 16 ≤ reserve.toNat)
    (hkG : kGrp.toNat + 16 ≤ reserve.toNat) (hkW : kW.toNat + wW ≤ reserve.toNat)
    (sepSW : kSeed.toNat + 1 ≤ kW.toNat ∨ kW.toNat + wW ≤ kSeed.toNat)
    (sepDW : kDesc.toNat + 16 ≤ kW.toNat ∨ kW.toNat + wW ≤ kDesc.toNat)
    (sepGW : kGrp.toNat + 16 ≤ kW.toNat ∨ kW.toNat + wW ≤ kGrp.toNat)
    (outside : ∀ x, ¬ inSpanNat (buf + kW) wW x → u.mem x = sIn.mem x)
    (progLen : s₀.callerProgramId.length = 32)
    (pdaKey : pdaDerive [bump] s₀.callerProgramId = pubkeyToBytes (accKey s₀ target))
    (pdaOff : Ed25519.isOffCurveBytes (pdaDerive [bump] s₀.callerProgramId) = true) :
    _root_.LeanSVM.cpiSignedBySeeds u.mem u.callerProgramId target.keyPtr (buf + kGrp) 1 = true := by
  have sdU := r.preserve b hkS hkD hkG hkW sepSW sepDW sepGW outside
  have tKeyU : memReadBytes u.mem target.keyPtr 32 = pubkeyToBytes (accKey s₀ target) :=
    (memReadBytes_32_eq_pubkeyToBytes u target.keyPtr).trans
      (congrArg pubkeyToBytes (keyAbove_window wt (scU.agreeAccMem b.room.2)))
  exact sdU.cpiSignedBySeeds (keyPtr := target.keyPtr) b hkS hkD hkG
    (scU.caller ▸ progLen) (scU.caller ▸ pdaKey.trans tKeyU.symm) (scU.caller ▸ pdaOff)

theorem Seed1Ready.seq_block40 {s₀ s0 : SvmState} {reserve buf : Ptr} (k : Ptr) {bump : UInt8}
    (b : CpiScratchBudget s₀ reserve buf) (scIn : CpiScratchFrame buf s₀.stackSp s₀ s0)
    (hk : k.toNat + 40 ≤ reserve.toNat) :
    ∃ s5, (storeU8 (buf + (k + 16)) 0 bump >>= fun _ =>
        storeU64 (buf + k) 0 (buf + (k + 16)) >>= fun _ =>
        storeU64 (buf + k) 8 1 >>= fun _ =>
        storeU64 (buf + (k + 24)) 0 (buf + k) >>= fun _ =>
        storeU64 (buf + (k + 24)) 8 1) s0 = .ok () s5 ∧
      CpiScratchFrame buf s₀.stackSp s₀ s5 ∧ Seed1Ready s5 buf (k + 16) k (k + 24) bump ∧
      ∀ x, ¬ inSpanNat (buf + k) 40 x → s5.mem x = s0.mem x := by
  have hLt := reserve.toNat_lt
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have k16 : (k + 16).toNat = k.toNat + 16 := by
    rw [u64_add_toNat_noWrap (by omega), h16n]
  have k24 : (k + 24).toNat = k.toNat + 24 := by
    rw [u64_add_toNat_noWrap (by omega), h24n]
  exact Seed1Ready.seq b scIn (kAll := k) (wAll := 40) (kSeed := k + 16) (kDesc := k) (kGrp := k + 24)
    hk (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ ⟨Nat.le_refl _, by omega⟩
    ⟨by omega, by omega⟩ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

theorem Seed1Ready.cpiSignedBySeeds_block40 {s₀ sIn u : SvmState}
    {reserve buf k kW : Ptr} {wW : Nat} {bump : UInt8} {target : AccountView}
    (r : Seed1Ready sIn buf (k + 16) k (k + 24) bump) (b : CpiScratchBudget s₀ reserve buf)
    (wt : AccWindow target) (scU : CpiScratchFrame buf s₀.stackSp s₀ u)
    (hk : k.toNat + 40 ≤ reserve.toNat) (hkW : kW.toNat + wW ≤ reserve.toNat)
    (sep : kW.toNat + wW ≤ k.toNat ∨ k.toNat + 40 ≤ kW.toNat)
    (outside : ∀ x, ¬ inSpanNat (buf + kW) wW x → u.mem x = sIn.mem x)
    (progLen : s₀.callerProgramId.length = 32)
    (pdaKey : pdaDerive [bump] s₀.callerProgramId = pubkeyToBytes (accKey s₀ target))
    (pdaOff : Ed25519.isOffCurveBytes (pdaDerive [bump] s₀.callerProgramId) = true) :
    _root_.LeanSVM.cpiSignedBySeeds u.mem u.callerProgramId target.keyPtr (buf + (k + 24)) 1 = true := by
  have hLt := reserve.toNat_lt
  have h16n : (16 : UInt64).toNat = 16 := rfl
  have h24n : (24 : UInt64).toNat = 24 := rfl
  have k16 : (k + 16).toNat = k.toNat + 16 := by
    rw [u64_add_toNat_noWrap (by omega), h16n]
  have k24 : (k + 24).toNat = k.toNat + 24 := by
    rw [u64_add_toNat_noWrap (by omega), h24n]
  exact r.cpiSignedBySeeds_of_outside b wt scU (by omega) (by omega) (by omega) hkW
    (by
      rcases sep with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
    (by
      rcases sep with h | h
      · exact Or.inr h
      · exact Or.inl (by omega))
    (by
      rcases sep with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega))
    outside progLen pdaKey pdaOff

/-- Forward decoder lemma turning a `SeedTable` preserved above `s.stackSp` into `SeedGroupReady`. -/
theorem SeedTable.forward_on {s u : SvmState} {seedsArr : Ptr} {parts : List ByteSlice}
    (table : SeedTable s seedsArr parts)
    (lenLe : ∀ part ∈ parts, part.len ≤ MAX_PDA_SEED_LEN)
    (ptrNz : ∀ part ∈ parts, part.len ≠ 0 → part.ptr ≠ 0)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x) :
    SeedGroupReady u seedsArr parts.length (seedBytes s parts) := by
  induction table with
  | nil _ => exact SeedGroupReady.nil u _
  | @cons p part rest lo nw ptr len live endPtr _ ih =>
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have p8 : (p + 8).toNat = p.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have u0 : u.readU64 p = part.ptr := (readAbove64 agree lo (by omega)).trans ptr
    have u8 : u.readU64 (p + 8) = part.len := (readAbove64 agree (p := p + 8) (by omega) (by omega)).trans len
    have tail := ih (fun b hb => lenLe b (List.mem_cons_of_mem _ hb))
      (fun b hb => ptrNz b (List.mem_cons_of_mem _ hb))
    have step := SeedGroupReady.cons u0 u8 (lenLe part List.mem_cons_self)
      (ptrNz part List.mem_cons_self) tail
    have rdEq : memReadBytes u.mem part.ptr part.len.toNat = s.readBytes part.ptr part.len.toNat := by
      rw [CpiInvokeSpec.bytesEq]
      exact SvmState.readBytes_eq_of_mem_eq u s part.ptr part.len.toNat endPtr
        fun x lx _ => agree x (Nat.le_trans live lx)
    rw [rdEq] at step
    exact step

/-- Preserve a `SeedTable` and its flattened bytes across any disjoint scratch writes. -/
theorem SeedTable.preserve {s t : SvmState} {p : Ptr} {parts : List ByteSlice} {W : Ptr → Prop}
    (table : SeedTable s p parts) (sp : t.stackSp = s.stackSp) (frame : memEqOutside t.mem s.mem W)
    (bound : p.toNat + 16 * parts.length < 2 ^ 64)
    (disjDesc : ∀ x, inSpanNat p (16 * parts.length) x → ¬ W x)
    (disjData : ∀ part ∈ parts, ∀ x, inSpanNat part.ptr part.len.toNat x → ¬ W x) :
    SeedTable t p parts ∧ seedBytes t parts = seedBytes s parts := by
  induction table with
  | nil _ => exact ⟨SeedTable.nil _, rfl⟩
  | @cons q part rest lo nw ptr len live endPtr tail ih =>
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    simp only [List.length_cons, Nat.mul_succ] at bound disjDesc
    have q8 : (q + 8).toNat = q.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have q16 : (q + 16).toNat = q.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
    have tPtr : t.readU64 q = part.ptr := by
      refine (readU64_eq_of_memEqRange (by omega) fun x hx => frame x (disjDesc x ?_)).trans ptr
      unfold inSpan at hx
      unfold inSpanNat
      omega
    have tLen : t.readU64 (q + 8) = part.len := by
      refine (readU64_eq_of_memEqRange (by omega) fun x hx => frame x (disjDesc x ?_)).trans len
      unfold inSpan at hx
      unfold inSpanNat
      omega
    have tBytes : t.readBytes part.ptr part.len.toNat = s.readBytes part.ptr part.len.toNat :=
      SvmState.readBytes_eq_of_mem_eq t s part.ptr part.len.toNat endPtr fun x lx hi =>
        frame x (disjData part List.mem_cons_self x ⟨lx, hi⟩)
    obtain ⟨tTail, bTail⟩ := ih (by omega)
      (fun x hx => disjDesc x (by
        unfold inSpanNat at hx ⊢
        rw [q16] at hx
        omega))
      (fun b hb => disjData b (List.mem_cons_of_mem _ hb))
    refine ⟨SeedTable.cons (sp ▸ lo) nw tPtr tLen (sp ▸ live) endPtr tTail, ?_⟩
    change t.readBytes part.ptr part.len.toNat ++ seedBytes t rest =
      s.readBytes part.ptr part.len.toNat ++ seedBytes s rest
    rw [tBytes, bTail]

/-- Derive `cpiSignedBySeeds` forward directly from a `SignerGroup` preserved above caller `stackSp`. -/
theorem SignerGroup.signedBySeeds {s u : SvmState} {group key : Ptr} {parts : List ByteSlice}
    (g : SignerGroup s group parts) (groupNz : group ≠ 0)
    (partsCount : parts.length ≤ MAX_PDA_SEEDS.toNat)
    (arrNz : parts.length ≠ 0 → s.readU64 group ≠ 0) (progLen : u.callerProgramId.length = 32)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (decoded : decodeSignerSeedGroup u.mem (s.readU64 group) parts.length = some (seedBytes s parts))
    (digest : pdaDerive (seedBytes s parts) u.callerProgramId = pubkeyToBytes (readPubkey u key))
    (offCurve : Ed25519.isOffCurveBytes (pdaDerive (seedBytes s parts) u.callerProgramId) = true) :
    cpiSignedBySeeds u.mem u.callerProgramId key group 1 = true := by
  have mp : MAX_PDA_SEEDS.toNat = 16 := rfl
  have hgnw := g.noWrap
  have hglive := g.live
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have at8 : (group + 8).toNat = group.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have u0 := readAbove64 agree hglive (by omega)
  have plLt : parts.length < 2 ^ 64 := by omega
  have hPl : (UInt64.ofNat parts.length).toNat = parts.length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt plLt]
  have u8 : u.readU64 (group + 8) = UInt64.ofNat parts.length := by
    rw [readAbove64 agree (p := group + 8) (by omega) (by omega)]
    exact UInt64.toNat_inj.mp (g.count.trans hPl.symm)
  have nsBound : UInt64.ofNat parts.length ≤ MAX_PDA_SEEDS := by
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [hPl]
    exact partsCount
  have nsNz : UInt64.ofNat parts.length ≠ 0 → s.readU64 group ≠ 0 := fun h => by
    apply arrNz
    intro hz
    apply h
    rw [hz]
    rfl
  exact cpiSignedBySeeds_of_decoded groupNz nsBound nsNz progLen u0 u8 (hPl.symm ▸ decoded)
    (digest.trans (memReadBytes_32_eq_pubkeyToBytes u key).symm) offCurve

/-- Derive `cpiSignedBySeeds` forward directly from a `SignerGroup`, decoding `parts` automatically. -/
theorem SignerGroup.forward_signedBySeeds {s u : SvmState} {group key : Ptr} {parts : List ByteSlice}
    (g : SignerGroup s group parts) (groupNz : group ≠ 0)
    (partsCount : parts.length ≤ MAX_PDA_SEEDS.toNat)
    (arrNz : parts.length ≠ 0 → s.readU64 group ≠ 0)
    (lenLe : ∀ part ∈ parts, part.len ≤ MAX_PDA_SEED_LEN)
    (ptrNz : ∀ part ∈ parts, part.len ≠ 0 → part.ptr ≠ 0)
    (progLen : u.callerProgramId.length = 32)
    (agree : ∀ x, s.stackSp.toNat ≤ x.toNat → u.mem x = s.mem x)
    (digest : pdaDerive (seedBytes s parts) u.callerProgramId = pubkeyToBytes (readPubkey u key))
    (offCurve : Ed25519.isOffCurveBytes (pdaDerive (seedBytes s parts) u.callerProgramId) = true) :
    cpiSignedBySeeds u.mem u.callerProgramId key group 1 = true :=
  g.signedBySeeds groupNz partsCount arrNz progLen agree
    (g.table.forward_on lenLe ptrNz agree) digest offCurve

private theorem list_all_iff_mem {α : Type} (p : α → Bool) (xs : List α) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.all_cons, ih]

private theorem resolveView_eq_resolveInfo {s u : SvmState} {ip : Ptr} {views : List AccountView}
    {e : MetaEntry} {v : AccountView}
    (agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x)
    (we : AccWindow e.1) (wvs : ∀ a ∈ views, AccWindow a)
    (found : views.find? (fun a => accKey s a == accKey s e.1) = some v) :
    (expectedCpiInfosList s ip views).find? (fun info => memEq32 u.mem info.keyPtr e.1.keyPtr) =
      some (expectedCpiInfo s (ip + UInt64.ofNat (56 * (views.findIdx (fun a => accKey s a == accKey s e.1)))) v) := by
  induction views generalizing ip with
  | nil => cases found
  | cons a rest ih =>
    have wa := wvs a List.mem_cons_self
    have haK : accKey u a = accKey s a := keyAbove_window wa agree
    have heK : accKey u e.1 = accKey s e.1 := keyAbove_window we agree
    have meq : memEq32 u.mem a.keyPtr e.1.keyPtr = (accKey s a == accKey s e.1) := by
      rw [Bool.eq_iff_iff, memEq32_iff_readPubkey, beq_iff_eq]
      exact ⟨fun h => haK.symm.trans (h.trans heK), fun h => haK.trans (h.trans heK.symm)⟩
    simp only [expectedCpiInfosList, List.find?_cons, expectedCpiInfo, meq]
    by_cases eq : (accKey s a == accKey s e.1) = true
    · simp only [List.find?_cons, eq, Option.some.injEq] at found
      subst found
      simp [List.findIdx_cons, eq]
    · have bef : (accKey s a == accKey s e.1) = false := Bool.eq_false_iff.mpr eq
      simp only [List.find?_cons] at found
      simp only [bef] at found ⊢
      have tail := ih (ip := ip + 56) (fun b hb => wvs b (List.mem_cons_of_mem _ hb)) found
      rw [tail, List.findIdx_cons, bef]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (56 : Ptr) = UInt64.ofNat 56 from rfl,
        show 56 * (rest.findIdx (fun a => accKey s a == accKey s e.1) + 1) =
          56 + 56 * rest.findIdx (fun a => accKey s a == accKey s e.1) by omega,
        UInt64.add_assoc, ← UInt64.ofNat_add]
      rfl

/-- Establish `cpiPrivilegesValid = true` directly from caller `entries`, `views`, and per-entry authorization. -/
theorem CpiInvokeSpec.privileges_of_views {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1)
    (viewWindows : ∀ a ∈ views, AccWindow a)
    (seedsCount : call.seedsLen ≤ MAX_CPI_SIGNERS)
    (seedsPtr : call.seedsLen ≠ 0 → call.seedsPtr ≠ 0)
    (metasCount : entries.length ≤ 255)
    (metasPtr : entries.length ≠ 0 → (call.inv u).metasPtr ≠ 0)
    (checks : ∀ e ∈ entries,
      match views.find? (fun v => accKey s v == accKey s e.1) with
      | none => False
      | some v =>
        (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
        (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
          cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr call.seedsPtr call.seedsLen = true)) :
    cpiPrivilegesValid u.mem (call.inv u) = true := by
  have agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x :=
    fun x hx => wire.above x (Nat.le_trans hi hx)
  have en : entries.length < 2 ^ 64 := by omega
  have ml : (call.inv u).metasLen = UInt64.ofNat entries.length := by
    have h1 := congrArg List.length wire.metas
    rw [decodeCpiMetas_length] at h1
    have el : ∀ es : List MetaEntry, (expectedCpiMetasList es).length = es.length := by
      intro es
      induction es with
      | nil => rfl
      | cons _ _ ih => simp [expectedCpiMetasList, ih]
    rw [el] at h1
    exact UInt64.toNat_inj.mp (h1.trans (Nat.mod_eq_of_lt en).symm)
  have sBound : decide ((call.inv u).seedsLen > MAX_CPI_SIGNERS) = false := by
    dsimp only [CpiCallArgs.inv]
    exact decide_eq_false (UInt64.not_lt.mpr seedsCount)
  have sNz : ((call.inv u).seedsLen != 0 && (call.inv u).seedsPtr == 0) = false := by
    by_cases hs : call.seedsLen = 0
    · change (call.seedsLen != 0 && call.seedsPtr == 0) = false
      simp [hs]
    · change (call.seedsLen != 0 && call.seedsPtr == 0) = false
      simp [beq_eq_false_iff_ne.mpr (seedsPtr hs)]
  have h255 : (255 : UInt64).toNat = 255 := rfl
  have mBound : decide ((call.inv u).metasLen > 255) = false := by
    rw [ml]
    refine decide_eq_false (UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr ?_))
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt en, h255]
    exact metasCount
  have mNz : ((call.inv u).metasLen != 0 && (call.inv u).metasPtr == 0) = false := by
    by_cases hm : entries.length = 0
    · have hl0 : (call.inv u).metasLen = 0 := by
        rw [ml, hm]
        rfl
      simp [hl0]
    · have hne : (call.inv u).metasLen ≠ 0 := by
        intro hz
        apply hm
        have := congrArg UInt64.toNat hz
        rw [ml, UInt64.toNat_ofNat', Nat.mod_eq_of_lt en] at this
        exact this
      simp [beq_eq_false_iff_ne.mpr (metasPtr hm)]
  unfold cpiPrivilegesValid
  rw [sBound, sNz, mBound, mNz]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (call.inv u).metasLen == 0
  · simp [hz]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, wire.metas, wire.infos]
    apply (list_all_iff_mem _ _).mpr
    intro m hm
    clear mNz
    have exTo : ∀ es : List MetaEntry, m ∈ expectedCpiMetasList es →
        ∃ e ∈ es, m = expectedCpiMeta e.1 e.2.1 e.2.2 := by
      intro es hmem
      induction es with
      | nil => cases hmem
      | cons e0 rest ih =>
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact ⟨e0, List.mem_cons_self, rfl⟩
        · obtain ⟨e, he, rfl⟩ := ih ht
          exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
    obtain ⟨⟨acc, w, sg⟩, he, rfl⟩ := exTo entries hm
    have chk := checks (acc, w, sg) he
    cases hf : views.find? (fun v => accKey s v == accKey s acc) with
    | none => simp [hf] at chk
    | some v =>
      simp only [hf] at chk
      have res := resolveView_eq_resolveInfo (ip := call.infosPtr) (u := u) agree
        (entryWindows _ he) viewWindows hf
      change List.find? (fun info => memEq32 u.mem info.keyPtr (expectedCpiMeta acc w sg).pubkeyPtr)
        (expectedCpiInfosList s call.infosPtr views) = _ at res
      rw [res]
      have hvMem : v ∈ views := List.mem_of_find?_eq_some hf
      have wv := viewWindows v hvMem
      let ipV := call.infosPtr + UInt64.ofNat (56 * (views.findIdx (fun a => accKey s a == accKey s acc)))
      have hWrt : (!(expectedCpiMeta acc w sg).isWritable ||
          (expectedCpiInfo s ipV v).isWritable) = true := by
        by_cases hw : w = 0
        · simp [expectedCpiMeta, hw]
        · have h1 := chk.1 hw
          change s.mem (v + ABI.accIsWritableOffset) ≠ 0 at h1
          simp only [expectedCpiMeta, expectedCpiInfo]
          simp [hw, h1]
      have hSig : (!(expectedCpiMeta acc w sg).isSigner ||
          (expectedCpiInfo s ipV v).isSigner ||
          cpiSignedBySeeds u.mem u.callerProgramId (expectedCpiInfo s ipV v).keyPtr
            (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
        by_cases hsg : sg = 0
        · simp [expectedCpiMeta, hsg]
        · rcases chk.2 hsg with hs | hpda
          · change s.mem (v + ABI.accIsSignerOffset) ≠ 0 at hs
            simp [expectedCpiMeta, expectedCpiInfo, hsg, hs]
          · simp only [expectedCpiInfo, expectedCpiMeta]
            change (!(sg != 0) || (s.mem (v + ABI.accIsSignerOffset) != 0) ||
              cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr call.seedsPtr call.seedsLen) = true
            simp [hpda]
      exact Bool.and_eq_true_iff.mpr ⟨hWrt, hSig⟩

/-- Simplified privilege check when `views` has pairwise-distinct caller pubkeys. -/
theorem CpiInvokeSpec.privileges_of_nodup {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1)
    (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (seedsCount : call.seedsLen ≤ MAX_CPI_SIGNERS)
    (seedsPtr : call.seedsLen ≠ 0 → call.seedsPtr ≠ 0)
    (metasCount : entries.length ≤ 255)
    (metasPtr : entries.length ≠ 0 → (call.inv u).metasPtr ≠ 0)
    (checks : ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
      (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
        cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr call.seedsPtr call.seedsLen = true)) :
    cpiPrivilegesValid u.mem (call.inv u) = true := by
  apply wire.privileges_of_views hi entryWindows viewWindows seedsCount seedsPtr metasCount metasPtr
  intro e he
  obtain ⟨v, hvMem, hKey, hw, hs⟩ := checks e he
  have hFind : views.find? (fun a => accKey s a == accKey s e.1) = some v := by
    clear hw hs checks entryWindows viewWindows wire
    induction views with
    | nil => cases hvMem
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at nodup
      rcases List.mem_cons.mp hvMem with rfl | hrest
      · simp [hKey]
      · by_cases heq : accKey s a = accKey s e.1
        · exfalso
          apply nodup.1
          exact ⟨v, hrest, hKey.trans heq.symm⟩
        · simp [beq_eq_false_iff_ne.mpr heq, ih nodup.2 hrest]
  rw [hFind]
  exact ⟨hw, hs⟩

/-- Zero-signer-seed specialization of `CpiInvokeSpec.privileges_of_nodup` for unsigned CPIs. -/
theorem CpiInvokeSpec.privileges_unsigned {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1)
    (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (unsigned : call.seedsLen = 0)
    (metasCount : entries.length ≤ 255)
    (metasPtr : entries.length ≠ 0 → (call.inv u).metasPtr ≠ 0)
    (checks : ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
      (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0)) :
    cpiPrivilegesValid u.mem (call.inv u) = true := by
  have zeroBound : call.seedsLen ≤ MAX_CPI_SIGNERS := by
    rw [unsigned]
    decide
  exact wire.privileges_of_nodup hi entryWindows viewWindows nodup
    zeroBound (fun h => absurd unsigned h) metasCount metasPtr
    fun e he => by
      obtain ⟨v, hv, hk, hw, hs⟩ := checks e he
      exact ⟨v, hv, hk, hw, fun hsg => Or.inl (hs hsg)⟩

/-- Connect a `BytesReady` certificate for `ix.ptr` to `(call.inv u).dataPtr`. -/
theorem CpiInvokeSpec.bytes_of_ready {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {payload : List UInt8}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (ready : BytesReady u ix.ptr payload) :
    memReadBytes u.mem (call.inv u).dataPtr payload.length = payload :=
  wire.dataPtr ▸ ready.2

theorem CpiInvokeSpec.bytes_of_ready_len {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {payload : List UInt8} {n : Nat}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (ready : BytesReady u ix.ptr payload) (lenEq : payload.length = n) :
    memReadBytes u.mem (call.inv u).dataPtr n = payload :=
  lenEq ▸ wire.bytes_of_ready ready

/-- Total CPI data growth is zero when no owned writable account extends past `info.dataLen`. -/
theorem cpiTotalDataIncrease_eq_zero_of_le (origMem proposedMem : Ptr → UInt8) (inv : CpiInvocation)
    (infos : List CpiAccountInfo)
    (noGrow : ∀ info ∈ infos, cpiMetaAllowsWrite origMem inv info = true →
      memEq32 origMem info.ownerPtr inv.progKeyPtr = true →
      memReadU64 proposedMem (info.infoPtr + 16) ≤ info.dataLen) :
    cpiTotalDataIncrease origMem proposedMem inv infos = 0 := by
  induction infos with
  | nil => rfl
  | cons info rest ih =>
    unfold cpiTotalDataIncrease
    have tail := ih fun i hi => noGrow i (List.mem_cons_of_mem _ hi)
    rw [tail, UInt64.add_zero]
    by_cases hw : cpiMetaAllowsWrite origMem inv info = true
    · by_cases ho : memEq32 origMem info.ownerPtr inv.progKeyPtr = true
      · have hle := noGrow info List.mem_cons_self hw ho
        have hng : ¬ memReadU64 proposedMem (info.infoPtr + 16) > info.dataLen := UInt64.not_lt.mpr hle
        simp [hw, ho, hng]
      · simp [hw, ho]
    · simp [hw]

private theorem decodeCpiInfos_infoPtr_field {mem : Ptr → UInt8} :
    ∀ {p : Ptr} {n : Nat} {info : CpiAccountInfo},
      p.toNat + 56 * n ≤ STACK_MEM_HI.toNat → info ∈ decodeCpiInfos mem p n →
      (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat ∧
        memReadU64 mem (info.infoPtr + 16) = info.dataLen := by
  intro p n info fit memInfo
  induction n generalizing p with
  | zero => cases memInfo
  | succ k ih =>
    have lt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    simp only [Nat.mul_succ] at fit
    rcases List.mem_cons.mp memInfo with rfl | ht
    · dsimp only
      refine ⟨?_, rfl⟩
      rw [u64_add_toNat_noWrap (by omega), h16]
      omega
    · refine ih ?_ ht
      rw [u64_add_toNat_noWrap (by omega), h56]
      omega

/-- A callee proposal preserving stack bytes `< STACK_MEM_HI` triggers zero Agave realloc growth. -/
theorem cpiTotalDataIncrease_eq_zero_of_stackPreserved {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (proposedMem : Ptr → UInt8)
    (stackPres : ∀ x, x.toNat < STACK_MEM_HI.toNat → proposedMem x = u.mem x) :
    cpiTotalDataIncrease u.mem proposedMem (call.inv u) (call.inv u).infos = 0 := by
  apply cpiTotalDataIncrease_eq_zero_of_le
  intro info hmem _ _
  have decLen : ∀ (m : Ptr → UInt8) (q : Ptr) (k : Nat), (decodeCpiInfos m q k).length = k := by
    intro m q k
    induction k generalizing q with
    | zero => rfl
    | succ _ ih => simp [decodeCpiInfos, ih]
  have vlen : (call.inv u).infos = decodeCpiInfos u.mem call.infosPtr views.length := by
    have h1 := congrArg List.length wire.infos
    change (decodeCpiInfos u.mem call.infosPtr call.infosLen.toNat).length = _ at h1
    rw [decLen] at h1
    have hl : ∀ p vs, (expectedCpiInfosList s p vs).length = vs.length := by
      intro p vs
      induction vs generalizing p with
      | nil => rfl
      | cons _ _ ih => simp [expectedCpiInfosList, ih]
    rw [hl] at h1
    change decodeCpiInfos u.mem call.infosPtr call.infosLen.toNat = _
    rw [h1]
  rw [vlen] at hmem
  have ⟨hi, hd⟩ := decodeCpiInfos_infoPtr_field wire.infosEnd hmem
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have rEq : memReadU64 proposedMem (info.infoPtr + 16) = memReadU64 u.mem (info.infoPtr + 16) := by
    rw [memReadU64_eq_readU64 { SvmState.empty with mem := proposedMem },
      memReadU64_eq_readU64 { SvmState.empty with mem := u.mem }]
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      stackPres x (by
        unfold inSpan at hx
        omega)
  rw [rEq, hd]
  exact UInt64.le_refl _

/-- Committed post-call bytes on a callee-owned writable account data buffer equal the callee's proposal. -/
theorem SignedCpiCallSpec.writeback_owned_mem {call : CpiCallArgs} {u t : SvmState}
    (ok : SignedCpiCallSpec call u t) {info : CpiAccountInfo} {x : Ptr}
    (mem : info ∈ (call.inv u).infos) (wrt : cpiMetaAllowsWrite u.mem (call.inv u) info = true)
    (own : memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true)
    (nw : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (inside : x - info.dataPtr < info.dataLen) :
    t.mem x = proposal call u x := by
  rw [ok.writeback x, cpiAddrWritable_of_owned_data u.mem (proposal call u) (call.inv u) info x mem wrt own nw inside]
  rfl

/-- Committed post-call `UInt8` read on an owned writable account data buffer equals the callee's proposal. -/
theorem SignedCpiCallSpec.writeback_owned_u8 {call : CpiCallArgs} {u t : SvmState}
    (ok : SignedCpiCallSpec call u t) {info : CpiAccountInfo} {off : UInt64}
    (mem : info ∈ (call.inv u).infos) (wrt : cpiMetaAllowsWrite u.mem (call.inv u) info = true)
    (own : memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true)
    (nw : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (dNw : info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64)
    (fit : off.toNat < info.dataLen.toNat) :
    t.readU8 (info.dataPtr + off) = proposal call u (info.dataPtr + off) := by
  have pOff : (info.dataPtr + off).toNat = info.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  apply ok.writeback_owned_mem mem wrt own nw
  have hLe : info.dataPtr ≤ info.dataPtr + off := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le (info.dataPtr + off) info.dataPtr hLe]
  omega

/-- Committed post-call `UInt32` read on an owned writable account data buffer equals the callee's proposal. -/
theorem SignedCpiCallSpec.writeback_owned_u32 {call : CpiCallArgs} {u t : SvmState}
    (ok : SignedCpiCallSpec call u t) {info : CpiAccountInfo} {off : UInt64}
    (mem : info ∈ (call.inv u).infos) (wrt : cpiMetaAllowsWrite u.mem (call.inv u) info = true)
    (own : memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true)
    (nw : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (dNw : info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64)
    (fit : off.toNat + 4 ≤ info.dataLen.toNat) :
    t.readU32 (info.dataPtr + off) = memReadU32 (proposal call u) (info.dataPtr + off) := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have pOff : (info.dataPtr + off).toNat = info.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  rw [memReadU32_eq_readU32 { SvmState.empty with mem := proposal call u }]
  refine readU32_eq_of_memEqRange (by omega) fun x hx => ?_
  apply ok.writeback_owned_mem mem wrt own nw
  unfold inSpan at hx
  have hLe : info.dataPtr ≤ x := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le x info.dataPtr hLe]
  omega

/-- Committed post-call `UInt64` read on an owned writable account data buffer equals the callee's proposal. -/
theorem SignedCpiCallSpec.writeback_owned_u64 {call : CpiCallArgs} {u t : SvmState}
    (ok : SignedCpiCallSpec call u t) {info : CpiAccountInfo} {off : UInt64}
    (mem : info ∈ (call.inv u).infos) (wrt : cpiMetaAllowsWrite u.mem (call.inv u) info = true)
    (own : memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true)
    (nw : info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (dNw : info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64)
    (fit : off.toNat + 8 ≤ info.dataLen.toNat) :
    t.readU64 (info.dataPtr + off) = memReadU64 (proposal call u) (info.dataPtr + off) := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have pOff : (info.dataPtr + off).toNat = info.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  rw [memReadU64_eq_readU64 { SvmState.empty with mem := proposal call u }]
  refine readU64_eq_of_memEqRange (by omega) fun x hx => ?_
  apply ok.writeback_owned_mem mem wrt own nw
  unfold inSpan at hx
  have hLe : info.dataPtr ≤ x := UInt64.le_iff_toNat_le.mpr (by omega)
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le x info.dataPtr hLe]
  omega

/-- Committed post-call lamports equal the callee's proposal when writable and owned or non-decreasing. -/
theorem SignedCpiCallSpec.writeback_lamports {call : CpiCallArgs} {u t : SvmState}
    (ok : SignedCpiCallSpec call u t) {info : CpiAccountInfo}
    (mem : info ∈ (call.inv u).infos) (wrt : cpiMetaAllowsWrite u.mem (call.inv u) info = true)
    (allowed : memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true ∨
      memReadU64 u.mem info.lamportsPtr ≤ memReadU64 (proposal call u) info.lamportsPtr)
    (nw : info.lamportsPtr.toNat + 8 ≤ 2 ^ 64) :
    t.readU64 info.lamportsPtr = memReadU64 (proposal call u) info.lamportsPtr := by
  rw [memReadU64_eq_readU64 { SvmState.empty with mem := proposal call u }]
  refine readU64_eq_of_memEqRange nw fun x hx => ?_
  rw [ok.writeback x]
  have hWr : cpiAddrWritable u.mem (proposal call u) (call.inv u) x = true := by
    unfold cpiAddrWritable
    refine List.any_eq_true.mpr ⟨info, mem, ?_⟩
    unfold cpiAccountWritable cpiWriteWindowOf CpiWriteWindow.contains
    have hL : (memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr ||
        decide (memReadU64 u.mem info.lamportsPtr ≤ memReadU64 (proposal call u) info.lamportsPtr)) = true := by
      rcases allowed with ho | hc
      · simp [ho]
      · simp [hc]
    have hIn : x - info.lamportsPtr < 8 := by
      unfold inSpan at hx
      have hLe : info.lamportsPtr ≤ x := UInt64.le_iff_toNat_le.mpr hx.1
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le x info.lamportsPtr hLe]
      omega
    simp only [wrt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp [hL, hIn]
  rw [hWr]
  rfl

/-- Exclude any `x` outside the info record's length cell from an account's write window, by read-only flag
or field-by-field disjointness. The address may lie on either side of `STACK_MEM_HI`. -/
theorem cpiAccountWritable_false_of_outside {mem prop : Ptr → UInt8} {inv : CpiInvocation}
    {s : SvmState} {a : AccountView} {ip x : Ptr}
    (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) (hx : x.toNat < ip.toNat + 16 ∨ ip.toNat + 24 ≤ x.toNat)
    (ha : AccWindow a)
    (disj : s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      ((x.toNat < (a + ABI.accLamportsOffset).toNat ∨ (a + ABI.accLamportsOffset).toNat + 8 ≤ x.toNat) ∧
       (memEq32 mem a.ownerPtr inv.progKeyPtr = false ∨
         ((x.toNat < a.ownerPtr.toNat ∨ a.ownerPtr.toNat + 32 ≤ x.toNat) ∧
          (x.toNat < (a + ABI.accLamportsOffset + 8).toNat ∨ (a + ABI.accLamportsOffset + 8).toNat + 8 ≤ x.toNat) ∧
          a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
          (x.toNat < a.dataPtr.toNat ∨
            a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
              MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat))))) :
    cpiAccountWritable mem prop inv (expectedCpiInfo s ip a) x = false := by
  rcases disj with ro | disj
  · unfold cpiAccountWritable cpiWriteWindowOf
    have hZ : (expectedCpiInfo s ip a).isWritable = false := by
      unfold expectedCpiInfo
      change s.mem (a + ABI.accIsWritableOffset) = 0 at ro
      simp [ro]
    simp [cpiMetaAllowsWrite, hZ]
  · have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have ⟨al, aw⟩ := ha
    unfold cpiAccountWritable cpiWriteWindowOf
    cases cpiMetaAllowsWrite mem inv (expectedCpiInfo s ip a)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains, expectedCpiInfo]
      have dSub {P W : Ptr} (nw : P.toNat + W.toNat ≤ 2 ^ 64)
          (out : x.toNat < P.toNat ∨ P.toNat + W.toNat ≤ x.toNat) : decide (x - P < W) = false := by
        rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
        have := x.toNat_lt
        omega
      have hl : ABI.accLamportsOffset.toNat = 72 := rfl
      have ho : ABI.accOwnerOffset.toNat = 40 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have l8 : (a + ABI.accLamportsOffset).toNat = a.toNat + 72 := u64_add_toNat_noWrap (by omega)
      have o8 : a.ownerPtr.toNat = a.toNat + 40 := u64_add_toNat_noWrap (by omega)
      have dl8 : (a + ABI.accLamportsOffset + 8).toNat = a.toNat + 80 := by
        rw [u64_add_assoc]
        have hl8 : (ABI.accLamportsOffset + 8).toNat = 80 := by decide
        have dlNw : a.toNat + (ABI.accLamportsOffset + 8).toNat < 2 ^ 64 := by
          rw [hl8]
          omega
        exact (u64_add_toNat_noWrap dlNw).trans (congrArg (a.toNat + ·) hl8)
      have ip16 : (ip + 16).toNat = ip.toNat + 16 := u64_add_toNat_noWrap (by omega)
      have dLam := dSub (P := a + ABI.accLamportsOffset) (W := 8) (by omega) disj.1
      rw [dLam]
      rcases disj.2 with hNonOwn | ⟨hOwn, hDl, hNw, hData⟩
      · simp only [AccountView.ownerPtr] at hNonOwn ⊢
        simp [hNonOwn]
      · by_cases hOwnFlag : memEq32 mem a.ownerPtr inv.progKeyPtr = true
        · have mlMax : ∀ (v : Ptr),
              (if v > s.readU64 (a + ABI.accDataLenOffset) then
                if v ≤ s.readU64 (a + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE then v
                else s.readU64 (a + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE
              else s.readU64 (a + ABI.accDataLenOffset)).toNat ≤
                (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
            intro v
            have e := u64_add_toNat_noWrap (by
              omega : (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
            split
            · split
              · exact e ▸ UInt64.le_iff_toNat_le.mp ‹_›
              · omega
            · omega
          have d1 := dSub (P := a.ownerPtr) (W := 32) (by omega) hOwn
          have d2 := dSub (P := ip + 16) (W := 8) (by omega) (hx.imp (by omega) (by omega))
          have d3 := dSub (P := a + ABI.accLamportsOffset + 8) (W := 8) (by omega) hDl
          have mlLe := mlMax (memReadU64 prop (ip + 16))
          have d4 := dSub (P := a.dataPtr)
            (W := if memReadU64 prop (ip + 16) > s.readU64 (a + ABI.accDataLenOffset) then
                if memReadU64 prop (ip + 16) ≤ s.readU64 (a + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE then
                  memReadU64 prop (ip + 16)
                else s.readU64 (a + ABI.accDataLenOffset) + MAX_PERMITTED_DATA_INCREASE
              else s.readU64 (a + ABI.accDataLenOffset))
            (by omega) (hData.imp id fun h => by omega)
          simp only [hOwnFlag, Bool.true_or, Bool.and_false, Bool.false_or, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Bool.true_and, d1, d2, d3, Bool.or_false]
          exact d4
        · have hf : memEq32 mem a.ownerPtr inv.progKeyPtr = false := Bool.eq_false_iff.mpr hOwnFlag
          simp only [AccountView.ownerPtr] at hf ⊢
          simp [hf]

/-- Exclude `x` in `[STACK_MEM_HI, 2^64)` from an account's write window by read-only flag or disjointness. -/
theorem cpiAccountWritable_false_of_disjoint {mem prop : Ptr → UInt8} {inv : CpiInvocation}
    {s : SvmState} {a : AccountView} {ip x : Ptr}
    (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) (hx : STACK_MEM_HI.toNat ≤ x.toNat)
    (ha : AccWindow a)
    (disj : s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      ((x.toNat < (a + ABI.accLamportsOffset).toNat ∨ (a + ABI.accLamportsOffset).toNat + 8 ≤ x.toNat) ∧
       (memEq32 mem a.ownerPtr inv.progKeyPtr = false ∨
         ((x.toNat < a.ownerPtr.toNat ∨ a.ownerPtr.toNat + 32 ≤ x.toNat) ∧
          (x.toNat < (a + ABI.accLamportsOffset + 8).toNat ∨ (a + ABI.accLamportsOffset + 8).toNat + 8 ≤ x.toNat) ∧
          a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
          (x.toNat < a.dataPtr.toNat ∨
            a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
              MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat))))) :
    cpiAccountWritable mem prop inv (expectedCpiInfo s ip a) x = false :=
  cpiAccountWritable_false_of_outside hip (Or.inr (Nat.le_trans hip hx)) ha disj

private theorem infoMember_window {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨a, List.mem_cons_self, rfl, by
        dsimp only [expectedCpiInfo]
        omega⟩
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      obtain ⟨b, hb, fields⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields⟩

/-- Preserve an account/heap span `[p, p + len)` in `[STACK_MEM_HI, 2^64)` across any `CpiInvokeSpec`
whose `views` are read-only or write-window disjoint from `[p, p + len)`. -/
theorem CpiInvokeSpec.preserve_window {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : StepFrame (writableByte call u) k s t)
    (live : s.stackSp.toNat ≤ p.toNat) (pHi : STACK_MEM_HI.toNat ≤ p.toNat)
    (windows : ∀ a ∈ views, AccWindow a)
    (disj : ∀ a ∈ views, ∀ x, inSpan p len x →
      s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      ((x.toNat < (a + ABI.accLamportsOffset).toNat ∨ (a + ABI.accLamportsOffset).toNat + 8 ≤ x.toNat) ∧
       (memEq32 u.mem a.ownerPtr (call.inv u).progKeyPtr = false ∨
         ((x.toNat < a.ownerPtr.toNat ∨ a.ownerPtr.toNat + 32 ≤ x.toNat) ∧
          (x.toNat < (a + ABI.accLamportsOffset + 8).toNat ∨ (a + ABI.accLamportsOffset + 8).toNat + 8 ≤ x.toNat) ∧
          a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
            MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
          (x.toNat < a.dataPtr.toNat ∨
            a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
              MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat))))) :
    AccMemUnchanged s t p len := by
  apply wire.preserve frame live
  intro info hmem x hx
  obtain ⟨a, ha, hEq, hip⟩ := infoMember_window call.infosPtr views wire.infosEnd hmem
  rw [hEq]
  have hxHi : STACK_MEM_HI.toNat ≤ x.toNat := by
    unfold inSpan at hx
    omega
  exact cpiAccountWritable_false_of_disjoint hip hxHi (windows a ha) (disj a ha x hx)

private theorem CpiInvokeSpec.ownerKey_eq_accOwner {s u : SvmState} {call : CpiCallArgs}
    {program a : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wa : AccWindow a) :
    memReadPubkey u.mem a.ownerPtr = accOwner s a := by
  have agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x :=
    fun x hx => wire.above x (Nat.le_trans hi hx)
  have aLo := wa.1
  have aNw := wa.2
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have oNw : a.ownerPtr.toNat = a.toNat + 40 := u64_add_toNat_noWrap (by omega)
  exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    agree x (Nat.le_trans aLo (Nat.le_trans (Nat.le_add_right _ 40) (oNw ▸ hx.1)))

/-- Derive CPI callee ownership (`memEq32 = true`) directly from caller `accOwner s a = accKey s program`. -/
theorem CpiInvokeSpec.owned_of_accOwner {s u : SvmState} {call : CpiCallArgs}
    {program a : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wa : AccWindow a) (wp : AccWindow program)
    (owned : accOwner s a = accKey s program) :
    memEq32 u.mem a.ownerPtr (call.inv u).progKeyPtr = true := by
  rw [memEq32_iff_memReadPubkey, wire.programPtr]
  have agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x :=
    fun x hx => wire.above x (Nat.le_trans hi hx)
  exact (wire.ownerKey_eq_accOwner hi wa).trans (owned.trans (keyAbove_window wp agree).symm)

/-- Derive CPI callee non-ownership (`memEq32 = false`) directly from `accOwner s a ≠ accKey s program`. -/
theorem CpiInvokeSpec.not_owned_of_accOwner {s u : SvmState} {call : CpiCallArgs}
    {program a : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wa : AccWindow a) (wp : AccWindow program)
    (notOwned : accOwner s a ≠ accKey s program) :
    memEq32 u.mem a.ownerPtr (call.inv u).progKeyPtr = false := by
  refine Bool.eq_false_iff.mpr fun h => notOwned ?_
  rw [memEq32_iff_memReadPubkey, wire.programPtr] at h
  have agree : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x :=
    fun x hx => wire.above x (Nat.le_trans hi hx)
  exact (wire.ownerKey_eq_accOwner hi wa).symm.trans (h.trans (keyAbove_window wp agree))

/-- Recover exact non-wrapping field addresses from `inAccMem b 88`. -/
theorem AccWindow.field_addrs {b : AccountView} (wb : inAccMem b 88) :
    (b + ABI.accLamportsOffset).toNat = b.toNat + 72 ∧ b.ownerPtr.toNat = b.toNat + 40 ∧
      (b + ABI.accLamportsOffset + 8).toNat = b.toNat + 80 ∧ b.dataPtr.toNat = b.toNat + 88 := by
  have hNw := wb.2
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hl : (b + ABI.accLamportsOffset).toNat = b.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hd : (b + ABI.accLamportsOffset + 8).toNat = b.toNat + 80 := by
    have hlt : (b + ABI.accLamportsOffset).toNat + (8 : UInt64).toNat < 2 ^ 64 := by
      rw [hl]
      omega
    rw [u64_add_toNat_noWrap hlt, hl, h8]
  exact ⟨hl, u64_add_toNat_noWrap (by omega), hd, u64_add_toNat_noWrap (by omega)⟩

/-- Discharge CPI write-window disjointness for any address `x` strictly below `b.toNat`. -/
theorem AccWindow.disjoint_below {mem : Ptr → UInt8} {progKeyPtr : Ptr} {s : SvmState} {b : AccountView}
    {x : Ptr} (wb : inAccMem b 88) (xLt : x.toNat < b.toNat)
    (bLim : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (x.toNat < (b + ABI.accLamportsOffset).toNat ∨ (b + ABI.accLamportsOffset).toNat + 8 ≤ x.toNat) ∧
    (memEq32 mem b.ownerPtr progKeyPtr = false ∨
      ((x.toNat < b.ownerPtr.toNat ∨ b.ownerPtr.toNat + 32 ≤ x.toNat) ∧
       (x.toNat < (b + ABI.accLamportsOffset + 8).toNat ∨ (b + ABI.accLamportsOffset + 8).toNat + 8 ≤ x.toNat) ∧
       b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
         MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
       (x.toNat < b.dataPtr.toNat ∨
         b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
           MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat))) :=
  have ⟨hL, hO, hD, hP⟩ := AccWindow.field_addrs wb
  ⟨Or.inl (by omega), Or.inr ⟨Or.inl (by omega), Or.inl (by omega), bLim, Or.inl (by omega)⟩⟩

/-- Discharge CPI write-window disjointness for any address `x` above `b`'s writable region. -/
theorem AccWindow.disjoint_above {mem : Ptr → UInt8} {progKeyPtr : Ptr} {s : SvmState} {b : AccountView}
    {x : Ptr} (wb : inAccMem b 88)
    (bLim : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (xGe : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat) :
    (x.toNat < (b + ABI.accLamportsOffset).toNat ∨ (b + ABI.accLamportsOffset).toNat + 8 ≤ x.toNat) ∧
    (memEq32 mem b.ownerPtr progKeyPtr = false ∨
      ((x.toNat < b.ownerPtr.toNat ∨ b.ownerPtr.toNat + 32 ≤ x.toNat) ∧
       (x.toNat < (b + ABI.accLamportsOffset + 8).toNat ∨ (b + ABI.accLamportsOffset + 8).toNat + 8 ≤ x.toNat) ∧
       b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
         MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
       (x.toNat < b.dataPtr.toNat ∨
         b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
           MAX_PERMITTED_DATA_INCREASE.toNat ≤ x.toNat))) :=
  have ⟨hL, hO, hD, hP⟩ := AccWindow.field_addrs wb
  ⟨Or.inr (by omega), Or.inr ⟨Or.inr (by omega), Or.inr (by omega), bLim, Or.inr xGe⟩⟩

/-- Preserve `[p, p + len)` in `[STACK_MEM_HI, 2^64)` when each view is read-only or completely outside. -/
theorem CpiInvokeSpec.preserve_account_span {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : StepFrame (writableByte call u) k s t)
    (live : s.stackSp.toNat ≤ p.toNat) (pHi : STACK_MEM_HI.toNat ≤ p.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (disj : ∀ a ∈ views,
      s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      (a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
       (p.toNat + len.toNat ≤ a.toNat ∨
        a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat))) :
    AccMemUnchanged s t p len := by
  refine wire.preserve_window frame live pHi (fun a ha => AccWindow.of_inAccMem (mems a ha))
    fun a ha x hx => ?_
  rcases disj a ha with ro | ⟨bLim, side⟩
  · exact Or.inl ro
  · rcases side with hBelow | hAbove
    · exact Or.inr (AccWindow.disjoint_below (mems a ha) (Nat.lt_of_lt_of_le hx.2 hBelow) bLim)
    · exact Or.inr (AccWindow.disjoint_above (mems a ha) bLim (Nat.le_trans hAbove hx.1))

/-- Derive `STACK_MEM_HI.toNat ≤ a.dataPtr.toNat` directly from `inAccMem a 88`. -/
theorem inAccMem_dataPtr_ge {a : AccountView} (ma : inAccMem a 88) :
    STACK_MEM_HI.toNat ≤ a.dataPtr.toNat := by
  have ⟨_, _, _, hd⟩ := AccWindow.field_addrs ma
  exact hd ▸ Nat.le_trans ma.1 (Nat.le_add_right _ _)

/-- Lift a predicate over a singleton list to `∀ x ∈ [a], P x`. -/
theorem forall_mem_singleton {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ x ∈ [a], P x := by
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ha

/-- Lift a predicate over two list elements to `∀ x ∈ [a, b], P x`. -/
theorem forall_mem_two {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ x ∈ [a, b], P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | htail
  · exact ha
  · obtain rfl := List.mem_singleton.mp htail
    exact hb

/-- Build pairwise key distinctness for `[a, b]` from `accKey s a ≠ accKey s b`. -/
theorem nodup_keys_two {s : SvmState} {a b : AccountView} (distinct : accKey s a ≠ accKey s b) :
    ([a, b].map (accKey s)).Nodup :=
  List.nodup_cons.mpr ⟨fun h => distinct (List.mem_singleton.mp h),
    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩

/-- Preserve `[p, p + len)` in `[STACK_MEM_HI, 2^64)` across a `[ro, rw]` CPI where `ro` is read-only. -/
theorem CpiInvokeSpec.preserve_account_span_two {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {ro rw : AccountView}
    {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries [ro, rw])
    (frame : StepFrame (writableByte call u) k s t)
    (live : s.stackSp.toNat ≤ p.toNat) (pHi : STACK_MEM_HI.toNat ≤ p.toNat)
    (mRo : inAccMem ro 88) (mRw : inAccMem rw 88)
    (roFlag : s.readU8 (ro + ABI.accIsWritableOffset) = 0)
    (rwSpan : rw.dataPtr.toNat + (s.readU64 (rw + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (side : p.toNat + len.toNat ≤ rw.toNat ∨
      rw.dataPtr.toNat + (s.readU64 (rw + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat) :
    AccMemUnchanged s t p len :=
  wire.preserve_account_span frame live pHi (forall_mem_two mRo mRw)
    (forall_mem_two (Or.inl roFlag) (Or.inr ⟨rwSpan, side⟩))

/-- Preserve `[ro.dataPtr, ro.dataPtr + len)` in `[STACK_MEM_HI, 2^64)` across a `[ro, rw]` CPI. -/
theorem CpiInvokeSpec.preserve_ro_data_two {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {ro rw : AccountView}
    {k : Nat} {len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries [ro, rw])
    (frame : StepFrame (writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mRo : inAccMem ro 88) (mRw : inAccMem rw 88)
    (roFlag : s.readU8 (ro + ABI.accIsWritableOffset) = 0)
    (rwSpan : rw.dataPtr.toNat + (s.readU64 (rw + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (side : ro.dataPtr.toNat + len.toNat ≤ rw.toNat ∨
      rw.dataPtr.toNat + (s.readU64 (rw + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ ro.dataPtr.toNat) :
    AccMemUnchanged s t ro.dataPtr len :=
  have hHi := inAccMem_dataPtr_ge mRo
  wire.preserve_account_span_two frame (Nat.le_trans hi hHi) hHi mRo mRw roFlag rwSpan side

/-- Read byte `0` of `ix` directly as `u.mem (call.inv u).dataPtr = s.readU8 ix.ptr`. -/
theorem CpiInvokeSpec.readU8_zero {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (live : s.stackSp.toNat ≤ ix.ptr.toNat) (pos : 1 ≤ ix.len.toNat)
    (nw : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64) :
    u.mem (call.inv u).dataPtr = s.readU8 ix.ptr := by
  have h := wire.readU8 live (off := 0) ⟨pos, nw⟩
  change u.mem ((call.inv u).dataPtr + 0) = s.readU8 (ix.ptr + 0) at h
  rw [u64_add_0, u64_add_0] at h
  exact h

private theorem accSpan_bounds {s : SvmState} {b : AccountView}
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (s.readU64 (b + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ 2 ^ 64 := by
  refine ⟨?_, ?_⟩
  · omega
  · omega

private theorem u8_one_ne_zero : (1 : UInt8) ≠ 0 := by decide

private theorem SignedCpiCallSpec.resolve_owned_view {call : CpiCallArgs} {s u t : SvmState}
    {program b : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {i : Nat} {w sg : UInt8} {infoPtr : Ptr}
    (ok : SignedCpiCallSpec call u t) (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (wp : AccWindow program)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (owned : accOwner s b = accKey s program) :
    let info := expectedCpiInfo s infoPtr b
    info ∈ (call.inv u).infos ∧ cpiMetaAllowsWrite u.mem (call.inv u) info = true ∧
      memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true := by
  have idxDec : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[i]? =
      some (expectedCpiMeta b w sg) := by
    rw [wire.metas, idx]
  obtain ⟨info, hFound, rights⟩ := resolveMeta ok.privileges idxDec
  have lk := wire.lookup_window hi wb windows idx
  rw [found] at lk
  rw [lk] at hFound
  obtain rfl := Option.some.inj hFound
  exact ⟨rights.member, rights.writeAllowed (bne_iff_ne.mpr wnz), wire.owned_of_accOwner hi wb wp owned⟩

/-- Committed post-call `UInt8` on a resolved callee-owned view equals the callee's proposal. -/
theorem SignedCpiCallSpec.writeback_view_owned_u8 {call : CpiCallArgs} {s u t : SvmState}
    {program b : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {i : Nat} {w sg : UInt8} {infoPtr off : Ptr}
    (ok : SignedCpiCallSpec call u t) (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (wp : AccWindow program)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (owned : accOwner s b = accKey s program)
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : off.toNat < (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU8 (b.dataPtr + off) = proposal call u (b.dataPtr + off) := by
  obtain ⟨mem, wrt, own⟩ := ok.resolve_owned_view wire hi wb wp windows idx found wnz owned
  obtain ⟨hInfoNw, hDLe⟩ := accSpan_bounds span
  exact ok.writeback_owned_u8 (info := expectedCpiInfo s infoPtr b) (off := off) mem wrt own hInfoNw hDLe fit

/-- Committed post-call `UInt32` on a resolved callee-owned view equals the callee's proposal. -/
theorem SignedCpiCallSpec.writeback_view_owned_u32 {call : CpiCallArgs} {s u t : SvmState}
    {program b : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {i : Nat} {w sg : UInt8} {infoPtr off : Ptr}
    (ok : SignedCpiCallSpec call u t) (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (wp : AccWindow program)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (owned : accOwner s b = accKey s program)
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : off.toNat + 4 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU32 (b.dataPtr + off) = memReadU32 (proposal call u) (b.dataPtr + off) := by
  obtain ⟨mem, wrt, own⟩ := ok.resolve_owned_view wire hi wb wp windows idx found wnz owned
  obtain ⟨hInfoNw, hDLe⟩ := accSpan_bounds span
  exact ok.writeback_owned_u32 (info := expectedCpiInfo s infoPtr b) (off := off) mem wrt own hInfoNw hDLe fit

/-- Committed post-call `UInt64` on a resolved callee-owned view equals the callee's proposal. -/
theorem SignedCpiCallSpec.writeback_view_owned_u64 {call : CpiCallArgs} {s u t : SvmState}
    {program b : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {i : Nat} {w sg : UInt8} {infoPtr off : Ptr}
    (ok : SignedCpiCallSpec call u t) (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (wp : AccWindow program)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (owned : accOwner s b = accKey s program)
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU64 (b.dataPtr + off) = memReadU64 (proposal call u) (b.dataPtr + off) := by
  obtain ⟨mem, wrt, own⟩ := ok.resolve_owned_view wire hi wb wp windows idx found wnz owned
  obtain ⟨hInfoNw, hDLe⟩ := accSpan_bounds span
  exact ok.writeback_owned_u64 (info := expectedCpiInfo s infoPtr b) (off := off) mem wrt own hInfoNw hDLe fit

/-- Bundle of marshaled wire spec, successful syscall spec, and full caller frame. -/
structure CpiForwardSpec (s u t : SvmState) (call : CpiCallArgs) (program : AccountView)
    (ix : ByteSlice) (entries : List MetaEntry) (views : List AccountView) (reserve : Nat) : Prop where
  wire : CpiInvokeSpec s u call program ix entries views
  ok : SignedCpiCallSpec call u t
  frame : StepFrame (writableByte call u) reserve s t

/-- Preserve `[ro.dataPtr, ro.dataPtr + len)` in `[STACK_MEM_HI, 2^64)` directly from a `CpiForwardSpec`. -/
theorem CpiForwardSpec.preserve_ro_data_two {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {ro rw : AccountView}
    {reserve : Nat} {len : Ptr}
    (spec : CpiForwardSpec s u t call program ix entries [ro, rw] reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mRo : inAccMem ro 88) (mRw : inAccMem rw 88)
    (roFlag : s.readU8 (ro + ABI.accIsWritableOffset) = 0)
    (rwSpan : rw.dataPtr.toNat + (s.readU64 (rw + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (side : ro.dataPtr.toNat + len.toNat ≤ rw.toNat ∨
      rw.dataPtr.toNat + (s.readU64 (rw + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat ≤ ro.dataPtr.toNat) :
    AccMemUnchanged s t ro.dataPtr len :=
  spec.wire.preserve_ro_data_two spec.frame hi mRo mRw roFlag rwSpan side

/-- Committed post-call `UInt8` on a resolved callee-owned view from `CpiForwardSpec`. -/
theorem CpiForwardSpec.writeback_view_owned_u8 {s u t : SvmState} {call : CpiCallArgs}
    {program b : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {reserve i : Nat} {w sg : UInt8} {infoPtr off : Ptr}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (wp : AccWindow program)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (owned : accOwner s b = accKey s program)
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : off.toNat < (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU8 (b.dataPtr + off) = proposal call u (b.dataPtr + off) :=
  spec.ok.writeback_view_owned_u8 spec.wire hi wb wp windows idx found wnz owned span fit

/-- Committed post-call `UInt32` on a resolved callee-owned view from `CpiForwardSpec`. -/
theorem CpiForwardSpec.writeback_view_owned_u32 {s u t : SvmState} {call : CpiCallArgs}
    {program b : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {reserve i : Nat} {w sg : UInt8} {infoPtr off : Ptr}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (wp : AccWindow program)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (owned : accOwner s b = accKey s program)
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : off.toNat + 4 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU32 (b.dataPtr + off) = memReadU32 (proposal call u) (b.dataPtr + off) :=
  spec.ok.writeback_view_owned_u32 spec.wire hi wb wp windows idx found wnz owned span fit

/-- Committed post-call `UInt64` on a resolved callee-owned view from `CpiForwardSpec`. -/
theorem CpiForwardSpec.writeback_view_owned_u64 {s u t : SvmState} {call : CpiCallArgs}
    {program b : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {reserve i : Nat} {w sg : UInt8} {infoPtr off : Ptr}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wb : AccWindow b) (wp : AccWindow program)
    (windows : ∀ v ∈ views, AccWindow v)
    (idx : (expectedCpiMetasList entries)[i]? = some (expectedCpiMeta b w sg))
    (found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s call.infosPtr views) (accKey s b) =
      some (expectedCpiInfo s infoPtr b))
    (wnz : w ≠ 0) (owned : accOwner s b = accKey s program)
    (span : b.dataPtr.toNat + (s.readU64 (b + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : off.toNat + 8 ≤ (s.readU64 (b + ABI.accDataLenOffset)).toNat) :
    t.readU64 (b.dataPtr + off) = memReadU64 (proposal call u) (b.dataPtr + off) :=
  spec.ok.writeback_view_owned_u64 spec.wire hi wb wp windows idx found wnz owned span fit

/-- Recover callee proposed memory directly from `CpiForwardSpec` and handler success equation. -/
theorem CpiForwardSpec.handler_prop {s u t : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {reserve : Nat}
    {prop : Ptr → UInt8}
    (spec : CpiForwardSpec s u t call program ix entries views reserve)
    (hc : s.cpiHandler u.mem (call.inv u) = (0, prop)) :
    proposal call u = prop :=
  congrArg Prod.snd (spec.ok.success.symm.trans (spec.wire.handler ▸ hc))

/-- Committed post-call `UInt8` on the resolved callee-owned second view `[ro, rw]` from `CpiForwardSpec`. -/
theorem CpiForwardSpec.writeback_two_second_owned_u8 {s u t : SvmState} {call : CpiCallArgs}
    {program ro rw : AccountView} {ix : ByteSlice} {w sg : UInt8} {reserve : Nat} {off : Ptr}
    (spec : CpiForwardSpec s u t call program ix [(rw, w, sg)] [ro, rw] reserve)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (wp : AccWindow program)
    (mRo : inAccMem ro 88) (mRw : inAccMem rw 88) (distinct : accKey s ro ≠ accKey s rw)
    (wnz : w ≠ 0) (owned : accOwner s rw = accKey s program)
    (span : rw.dataPtr.toNat + (s.readU64 (rw + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (fit : off.toNat < (s.readU64 (rw + ABI.accDataLenOffset)).toNat) :
    t.readU8 (rw.dataPtr + off) = proposal call u (rw.dataPtr + off) :=
  let winRw := AccWindow.of_inAccMem88 mRw
  spec.writeback_view_owned_u8 hi winRw wp (forall_mem_two (AccWindow.of_inAccMem88 mRo) winRw)
    (i := 0) (w := w) (sg := sg) rfl (resolveKey_second distinct) wnz owned span fit

namespace CpiMarshalForward

theorem one_le_maxCpiSigners : (1 : UInt64) ≤ MAX_CPI_SIGNERS := by decide

private theorem layout_add_ne_zero {buf k : Ptr} (pos : 0 < buf.toNat)
    (bound : buf.toNat + k.toNat ≤ STACK_MEM_HI.toNat) : buf + k ≠ 0 := by
  have stackLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hz : (0 : Ptr).toNat = 0 := rfl
  intro h
  have eq := congrArg UInt64.toNat h
  rw [u64_add_toNat_noWrap (by omega), hz] at eq
  omega

/-- Discharge the forward CPI allocation budget when the callee preserves `< STACK_MEM_HI`. -/
theorem budget_of_stackPreserved {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (prop : Ptr → UInt8)
    (hc : s.cpiHandler u.mem (call.inv u) = (0, prop))
    (txOk : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (stackPres : ∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x) :
    ∃ prop', s.cpiHandler u.mem (call.inv u) = (0, prop') ∧
      let inv := call.inv u
      let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop' inv inv.infos
      s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC := by
  refine ⟨prop, hc, ?_⟩
  have zeroInc := cpiTotalDataIncrease_eq_zero_of_stackPreserved wire prop stackPres
  dsimp only
  rw [zeroInc, UInt64.add_zero]
  exact ⟨UInt64.le_refl _, txOk⟩

/-- Execute a CPI syscall forward from an already-marshaled `CpiInvokeSpec`. -/
theorem exec_forward {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {err : UInt64 → UInt64}
    {prop : Ptr → UInt8}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (ixPtrNz : call.ixPtr ≠ 0) (infosPtrNz : views.length ≠ 0 → call.infosPtr ≠ 0)
    (viewsBound : views.length ≤ 255)
    (priv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (callee : s.cpiHandler u.mem (call.inv u) = (0, prop))
    (budget : let inv := call.inv u
      let used := u.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
      u.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, (do
        let rc ← sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
        SolanaM.require (rc == 0) (err rc)) u = .ok () t ∧
      SignedCpiCallSpec call u t := by
  have decLen : ∀ (m : Ptr → UInt8) (q : Ptr) (k : Nat), (decodeCpiInfos m q k).length = k := by
    intro m q k
    induction k generalizing q with
    | zero => rfl
    | succ _ ih => simp [decodeCpiInfos, ih]
  have hl : ∀ p vs, (expectedCpiInfosList s p vs).length = vs.length := by
    intro p vs
    induction vs generalizing p with
    | nil => rfl
    | cons _ _ ih => simp [expectedCpiInfosList, ih]
  have ilenNat : call.infosLen.toNat = views.length := by
    have h1 := congrArg List.length wire.infos
    change (decodeCpiInfos u.mem call.infosPtr call.infosLen.toNat).length = _ at h1
    rw [decLen, hl] at h1
    exact h1
  have vlt : views.length < 2 ^ 64 := by omega
  have vn : call.infosLen = UInt64.ofNat views.length :=
    UInt64.toNat_inj.mp (ilenNat.trans (Nat.mod_eq_of_lt vlt).symm)
  have h255 : (255 : UInt64).toNat = 255 := rfl
  have ilenLe : call.infosLen ≤ 255 := by
    rw [vn]
    refine UInt64.le_iff_toNat_le.mpr ?_
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt vlt, h255]
    exact viewsBound
  have iPtrNz' : call.infosLen ≠ 0 → call.infosPtr ≠ 0 := fun h => by
    apply infosPtrNz
    intro hz
    apply h
    rw [vn, hz]
    rfl
  obtain ⟨t, ht⟩ := AgaveAuto.invoke_ok ixPtrNz iPtrNz' ilenLe priv (wire.handler.symm ▸ callee) budget
  have hStep : (do
        let rc ← sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
        SolanaM.require (rc == 0) (err rc)) u = .ok () t :=
    (bind_ok_iff ..).mpr ⟨0, t, ht, rfl⟩
  exact ⟨t, hStep, signedCall_of_run ht⟩

/-- Execute a CPI syscall constructively forward from ANY `CpiInvokeSpec` wire witness. -/
theorem of_wire_forward {lo : Ptr} {reserve : Nat} {s u : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {err : UInt64 → UInt64}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (spU : u.stackSp = lo) (slotU : u.slot = s.slot) (txU : u.txDataAllocated = s.txDataAllocated)
    (spBounds : s.stackSp.toNat - reserve ≤ lo.toNat ∧ lo.toNat ≤ s.stackSp.toNat)
    (ixPtrNz : call.ixPtr ≠ 0)
    (metasPtrNz : entries.length ≠ 0 → (call.inv u).metasPtr ≠ 0)
    (infosPtrNz : views.length ≠ 0 → call.infosPtr ≠ 0)
    (seedsCount : call.seedsLen ≤ MAX_CPI_SIGNERS)
    (seedsPtr : call.seedsLen ≠ 0 → call.seedsPtr ≠ 0)
    (metasCount : entries.length ≤ 255) (viewsCount : views.length ≤ 255)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1)
    (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (priv : ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
      (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
        cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr call.seedsPtr call.seedsLen = true))
    (callee : cpiPrivilegesValid u.mem (call.inv u) = true →
      ∃ prop, s.cpiHandler u.mem (call.inv u) = (0, prop) ∧
        let inv := call.inv u
        let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, (do
        let rc ← sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
        SolanaM.require (rc == 0) (err rc)) u = .ok () t ∧
      CpiForwardSpec s u t call program ix entries views reserve := by
  have hPriv := wire.privileges_of_nodup hi entryWindows viewWindows nodup seedsCount seedsPtr
    metasCount metasPtrNz priv
  obtain ⟨prop, hCallee, hBudget⟩ := callee hPriv
  have hBudgetU : let inv := call.inv u
      let used := u.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
      u.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC := by
    dsimp only
    rw [txU]
    exact hBudget
  obtain ⟨t, hSys, ok⟩ := exec_forward (err := err) wire ixPtrNz infosPtrNz viewsCount hPriv hCallee hBudgetU
  have hFrame : StepFrame (writableByte call u) reserve s t := by
    refine ⟨?_, ?_, ok.frame.slotEq.trans slotU⟩
    · intro x outside
      have above : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
      exact (ok.frame.mem x fun h => h.elim
        (fun h => by
          rw [spU] at h
          omega)
        (fun hw => outside (Or.inr hw))).trans (wire.above x above)
    · have hs := ok.frame.stack
      unfold StackStep at hs ⊢
      rw [spU] at hs
      omega
  exact ⟨t, hSys, ⟨wire, ok, hFrame⟩⟩

/-- Assemble slice readiness + `CpiScratchFrame` from a custom marshal sequence and run forward. -/
theorem of_slices_forward {lo : Ptr} {reserve : Nat} {s u : SvmState} {L : CpiBufLayout}
    {program : AccountView} {ix : ByteSlice} {err : UInt64 → UInt64}
    (fit : L.Fits lo s.stackSp) (frame : CpiScratchFrame lo s.stackSp s u)
    (metas : MetasReady u L.metasPtr L.entries) (infos : InfosReady s u L.infosPtr L.views)
    (hdr : IxHdrReady u L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) ix.ptr ix.len)
    (spBounds : s.stackSp.toNat - reserve ≤ lo.toNat ∧ lo.toNat ≤ s.stackSp.toNat)
    (ixPtrNz : L.ixPtr ≠ 0) (metasPtrNz : L.entries.length ≠ 0 → L.metasPtr ≠ 0)
    (infosPtrNz : L.views.length ≠ 0 → L.infosPtr ≠ 0)
    (seedsCount : L.count ≤ MAX_CPI_SIGNERS) (seedsPtr : L.count ≠ 0 → L.groups ≠ 0)
    (entryWindows : ∀ e ∈ L.entries, AccWindow e.1)
    (viewWindows : ∀ a ∈ L.views, AccWindow a)
    (nodup : (L.views.map (accKey s)).Nodup)
    (priv : ∀ e ∈ L.entries, ∃ v ∈ L.views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
      (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
        cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr L.groups L.count = true))
    (callee : cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ prop, s.cpiHandler u.mem (L.call.inv u) = (0, prop) ∧
        let inv := L.call.inv u
        let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    ∃ t, (do
        let rc ← sysInvokeSignedC L.call.ixPtr L.call.infosPtr L.call.infosLen L.call.seedsPtr L.call.seedsLen
        SolanaM.require (rc == 0) (err rc)) u = .ok () t ∧
      CpiForwardSpec s u t L.call program ix L.entries L.views reserve := by
  have wire := CpiInvokeSpec.of_slices frame metas infos hdr
  have mPtrNz : L.entries.length ≠ 0 → (L.call.inv u).metasPtr ≠ 0 := by
    intro hm
    change u.readU64 (L.ixPtr + 8) ≠ 0
    rw [hdr.2.2.1]
    exact metasPtrNz hm
  exact of_wire_forward (err := err) wire fit.stackLimit frame.sp frame.slot frame.txAlloc spBounds
    ixPtrNz mPtrNz infosPtrNz seedsCount seedsPtr fit.metasCount fit.viewsCount
    entryWindows viewWindows nodup priv callee

/-- Execute `writeMetasList`, `writeInfosList`, `CPI.writeInstruction`, and `sysInvokeSignedC` constructively
forward from an arbitrary pre-marshal `CpiScratchFrame` within `[buf, buf + wAll)`. -/
theorem of_metasFirst_seq_forward {s₀ sIn : SvmState} {reserve buf kM kI : Ptr}
    {wM wI wAll : Nat} (b : CpiScratchBudget s₀ reserve buf) (L : CpiBufLayout)
    (program : AccountView) (ix : ByteSlice) {err : UInt64 → UInt64}
    (fit : L.Fits buf s₀.stackSp) (scIn : CpiScratchFrame buf s₀.stackSp s₀ sIn)
    (windows : ∀ a ∈ L.views, AccWindow a) (eWins : ∀ e ∈ L.entries, AccWindow e.1)
    (nodup : (L.views.map (accKey s₀)).Nodup)
    (eqIx : L.ixPtr = buf) (eqM : L.metasPtr = buf + kM) (eqI : L.infosPtr = buf + kI)
    (hwM : wM = 16 * L.entries.length) (hwI : wI = 56 * L.views.length)
    (hkA : wAll ≤ reserve.toNat) (hkIx : 40 ≤ wAll)
    (hkM : kM.toNat + wM ≤ wAll) (hkI : kI.toNat + wI ≤ wAll)
    (metasPtrNz : L.entries.length ≠ 0 → L.metasPtr ≠ 0)
    (infosPtrNz : L.views.length ≠ 0 → L.infosPtr ≠ 0)
    (seedsCount : L.count ≤ MAX_CPI_SIGNERS) (seedsPtr : L.count ≠ 0 → L.groups ≠ 0)
    (priv : ∀ u, CpiScratchFrame buf s₀.stackSp s₀ u →
      (∀ x, ¬ inSpanNat (buf + 0) wAll x → u.mem x = sIn.mem x) →
      ∀ e ∈ L.entries, ∃ v ∈ L.views, accKey s₀ v = accKey s₀ e.1 ∧
        (e.2.1 ≠ 0 → s₀.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
        (e.2.2 ≠ 0 → s₀.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
          cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr L.groups L.count = true))
    (callee : ∀ u, CpiInvokeSpec s₀ u L.call program ix L.entries L.views →
      cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ prop, s₀.cpiHandler u.mem (L.call.inv u) = (0, prop) ∧
        let inv := L.call.inv u
        let used := s₀.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        s₀.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    ∃ u t, (writeMetasList L.metasPtr L.entries >>= fun _ =>
        writeInfosList L.infosPtr L.views >>= fun _ =>
        CPI.writeInstruction L.ixPtr program.keyPtr L.metasPtr (UInt64.ofNat L.entries.length)
          ix.ptr ix.len >>= fun _ => do
            let rc ← sysInvokeSignedC L.call.ixPtr L.call.infosPtr L.call.infosLen
              L.call.seedsPtr L.call.seedsLen
            SolanaM.require (rc == 0) (err rc)) sIn = .ok () t ∧
      CpiForwardSpec s₀ u t L.call program ix L.entries L.views reserve.toNat ∧
      CpiScratchFrame buf s₀.stackSp s₀ u ∧
      ∀ x, ¬ inSpanNat (buf + 0) wAll x → u.mem x = sIn.mem x := by
  obtain ⟨sM, hM⟩ := writeMetasList_ok L.entries L.metasPtr sIn
  obtain ⟨sI, hI⟩ := writeInfosList_ok L.views L.infosPtr sM
  obtain ⟨u, hX⟩ := writeInstruction_ok L.ixPtr program.keyPtr L.metasPtr
    (UInt64.ofNat L.entries.length) ix.ptr ix.len sI
  obtain ⟨wire, mPtrEq, scU, wAllMem⟩ := b.marshal_metasFirst_within program ix fit scIn windows
    eqIx eqM eqI hwM hwI hkA hkIx hkM hkI hM hI hX
  have hIxNz : L.call.ixPtr ≠ 0 := by
    change L.ixPtr ≠ 0
    rw [eqIx]
    exact b.nz0
  obtain ⟨t, hSys, spec⟩ := of_wire_forward (reserve := reserve.toNat) (err := err)
    wire b.room.2 scU.sp scU.slot scU.txAlloc b.spBounds hIxNz
    (fun hm => mPtrEq ▸ metasPtrNz hm) infosPtrNz seedsCount seedsPtr fit.metasCount fit.viewsCount
    eWins windows nodup (priv u scU wAllMem) (callee u wire)
  exact ⟨u, t, bind_unit3_ok hM hI hX hSys, spec, scU, wAllMem⟩

/-- Canonical `metasFirstLayout` specialization of `of_metasFirst_seq_forward`. -/
theorem metasFirst_tail_forward {s₀ sIn : SvmState} {reserve buf : Ptr} {wAll : Nat}
    (b : CpiScratchBudget s₀ reserve buf) (program : AccountView) (ix : ByteSlice)
    (entries : List MetaEntry) (views : List AccountView) (groups count : Ptr)
    {err : UInt64 → UInt64}
    (scIn : CpiScratchFrame buf s₀.stackSp s₀ sIn)
    (lenFit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (wEq : wAll = 40 + 16 * entries.length + 56 * views.length)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (windows : ∀ a ∈ views, AccWindow a) (eWins : ∀ e ∈ entries, AccWindow e.1)
    (nodup : (views.map (accKey s₀)).Nodup)
    (seedsCount : count ≤ MAX_CPI_SIGNERS) (seedsPtr : count ≠ 0 → groups ≠ 0)
    (priv : ∀ u, CpiScratchFrame buf s₀.stackSp s₀ u →
      (∀ x, ¬ inSpanNat (buf + 0) wAll x → u.mem x = sIn.mem x) →
      ∀ e ∈ entries, ∃ v ∈ views, accKey s₀ v = accKey s₀ e.1 ∧
        (e.2.1 ≠ 0 → s₀.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
        (e.2.2 ≠ 0 → s₀.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
          cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr groups count = true))
    (callee : ∀ u, CpiInvokeSpec s₀ u (metasFirstLayout buf entries views groups count).call
        program ix entries views →
      cpiPrivilegesValid u.mem ((metasFirstLayout buf entries views groups count).call.inv u) = true →
      ∃ prop, s₀.cpiHandler u.mem ((metasFirstLayout buf entries views groups count).call.inv u) = (0, prop) ∧
        let inv := (metasFirstLayout buf entries views groups count).call.inv u
        let used := s₀.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        s₀.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    let lay := metasFirstLayout buf entries views groups count
    ∃ u t, (writeMetasList lay.metasPtr entries >>= fun _ =>
        writeInfosList lay.infosPtr views >>= fun _ =>
        CPI.writeInstruction lay.ixPtr program.keyPtr lay.metasPtr (UInt64.ofNat entries.length)
          ix.ptr ix.len >>= fun _ => do
            let rc ← sysInvokeSignedC lay.call.ixPtr lay.call.infosPtr lay.call.infosLen
              lay.call.seedsPtr lay.call.seedsLen
            SolanaM.require (rc == 0) (err rc)) sIn = .ok () t ∧
      CpiForwardSpec s₀ u t lay.call program ix entries views reserve.toNat ∧
      CpiScratchFrame buf s₀.stackSp s₀ u ∧
      ∀ x, ¬ inSpanNat (buf + 0) wAll x → u.mem x = sIn.mem x := by
  have fit := b.fits_metasFirst (groups := groups) (count := count) lenFit mc vc
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hkA : wAll ≤ reserve.toNat := by omega
  have rLt : reserve.toNat < 2 ^ 64 := reserve.toNat_lt
  have he40 : 40 + 16 * entries.length < 2 ^ 64 := by omega
  have kIEq : (UInt64.ofNat (40 + 16 * entries.length)).toNat = 40 + 16 * entries.length :=
    Nat.mod_eq_of_lt he40
  have kMLt : (40 : Ptr).toNat ≤ reserve.toNat := by omega
  have kILt : (UInt64.ofNat (40 + 16 * entries.length)).toNat ≤ reserve.toNat := by omega
  exact of_metasFirst_seq_forward (wM := 16 * entries.length) (wI := 56 * views.length)
    b (metasFirstLayout buf entries views groups count) program ix
    fit scIn windows eWins nodup rfl rfl rfl rfl rfl hkA (by omega) (by omega) (by omega)
    (fun _ => b.off_ne_zero kMLt) (fun _ => b.off_ne_zero kILt) seedsCount seedsPtr priv callee

/-- Specialized `metasFirst_tail_forward` for one meta entry `(rw, w, sg)` and two views `[ro, rw]`. -/
theorem metasFirst_two_one_forward {s₀ sIn : SvmState} {reserve buf : Ptr}
    (b : CpiScratchBudget s₀ reserve buf) (program ro rw : AccountView) (ix : ByteSlice)
    (w sg : UInt8) (groups count : Ptr) {err : UInt64 → UInt64}
    (scIn : CpiScratchFrame buf s₀.stackSp s₀ sIn)
    (lenFit : 168 ≤ reserve.toNat)
    (mRo : inAccMem ro 88) (mRw : inAccMem rw 88) (distinct : accKey s₀ ro ≠ accKey s₀ rw)
    (seedsCount : count ≤ MAX_CPI_SIGNERS) (seedsPtr : count ≠ 0 → groups ≠ 0)
    (priv : ∀ u, CpiScratchFrame buf s₀.stackSp s₀ u →
      (∀ x, ¬ inSpanNat (buf + 0) 168 x → u.mem x = sIn.mem x) →
      (w ≠ 0 → s₀.readU8 (rw + ABI.accIsWritableOffset) ≠ 0) ∧
      (sg ≠ 0 → s₀.readU8 (rw + ABI.accIsSignerOffset) ≠ 0 ∨
        cpiSignedBySeeds u.mem u.callerProgramId rw.keyPtr groups count = true))
    (callee : ∀ u,
      cpiPrivilegesValid u.mem ((metasFirstLayout buf [(rw, w, sg)] [ro, rw] groups count).call.inv u) = true →
      ∃ prop, s₀.cpiHandler u.mem ((metasFirstLayout buf [(rw, w, sg)] [ro, rw] groups count).call.inv u) =
          (0, prop) ∧
        (∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x))
    (txOk : s₀.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    let lay := metasFirstLayout buf [(rw, w, sg)] [ro, rw] groups count
    ∃ u t, (writeMetasList lay.metasPtr [(rw, w, sg)] >>= fun _ =>
        writeInfosList lay.infosPtr [ro, rw] >>= fun _ =>
        CPI.writeInstruction lay.ixPtr program.keyPtr lay.metasPtr 1 ix.ptr ix.len >>= fun _ => do
          let rc ← sysInvokeSignedC lay.call.ixPtr lay.call.infosPtr lay.call.infosLen
            lay.call.seedsPtr lay.call.seedsLen
          SolanaM.require (rc == 0) (err rc)) sIn = .ok () t ∧
      CpiForwardSpec s₀ u t lay.call program ix [(rw, w, sg)] [ro, rw] reserve.toNat ∧
      CpiScratchFrame buf s₀.stackSp s₀ u ∧
      ∀ x, ¬ inSpanNat (buf + 0) 168 x → u.mem x = sIn.mem x := by
  have winRw := AccWindow.of_inAccMem88 mRw
  have wins := forall_mem_two (AccWindow.of_inAccMem88 mRo) winRw
  have eWins := forall_mem_singleton (P := fun e : MetaEntry => AccWindow e.1) (a := (rw, w, sg)) winRw
  exact metasFirst_tail_forward b program ix [(rw, w, sg)] [ro, rw] groups count scIn
    lenFit rfl (Nat.le_add_right 1 254) (Nat.le_add_right 2 253) wins eWins
    (nodup_keys_two distinct) seedsCount seedsPtr
    (fun u scU wHdr e he => by
      obtain rfl := List.mem_singleton.mp he
      have ⟨hw, hs⟩ := priv u scU wHdr
      exact ⟨rw, List.mem_cons_of_mem _ List.mem_cons_self, rfl, hw, hs⟩)
    (fun u hWire hPriv =>
      have ⟨prop, hc, hPres⟩ := callee u hPriv
      budget_of_stackPreserved hWire prop hc txOk hPres)

/-- Execute `invokeLayout` constructively forward across arbitrary array orders and `AccWindow` bounds. -/
theorem invokeLayout_forward {reserve : UInt64} {order : CpiMarshalOrder} {L : Ptr → CpiBufLayout}
    {s : SvmState} {program : AccountView} {ix : ByteSlice}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (room : StackRoom s reserve.toNat)
    (fit : (L (s.stackSp - reserve)).Fits (s.stackSp - reserve) s.stackSp)
    (ixPtrNz : (L (s.stackSp - reserve)).ixPtr ≠ 0)
    (metasPtrNz : (L (s.stackSp - reserve)).entries.length ≠ 0 → (L (s.stackSp - reserve)).metasPtr ≠ 0)
    (infosPtrNz : (L (s.stackSp - reserve)).views.length ≠ 0 → (L (s.stackSp - reserve)).infosPtr ≠ 0)
    (seedsCount : (L (s.stackSp - reserve)).count ≤ MAX_CPI_SIGNERS)
    (seedsPtr : (L (s.stackSp - reserve)).count ≠ 0 → (L (s.stackSp - reserve)).groups ≠ 0)
    (entryWindows : ∀ e ∈ (L (s.stackSp - reserve)).entries, AccWindow e.1)
    (viewWindows : ∀ a ∈ (L (s.stackSp - reserve)).views, AccWindow a)
    (nodup : ((L (s.stackSp - reserve)).views.map (accKey s)).Nodup)
    (priv : ∀ u, CpiInvokeSpec s u (L (s.stackSp - reserve)).call program ix
        (L (s.stackSp - reserve)).entries (L (s.stackSp - reserve)).views →
      ∀ e ∈ (L (s.stackSp - reserve)).entries,
        ∃ v ∈ (L (s.stackSp - reserve)).views, accKey s v = accKey s e.1 ∧
          (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
          (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
            cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr
              (L (s.stackSp - reserve)).groups (L (s.stackSp - reserve)).count = true))
    (callee : ∀ u, CpiInvokeSpec s u (L (s.stackSp - reserve)).call program ix
        (L (s.stackSp - reserve)).entries (L (s.stackSp - reserve)).views →
      cpiPrivilegesValid u.mem ((L (s.stackSp - reserve)).call.inv u) = true →
      ∃ prop, s.cpiHandler u.mem ((L (s.stackSp - reserve)).call.inv u) = (0, prop) ∧
        let inv := (L (s.stackSp - reserve)).call.inv u
        let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    let lay := L (s.stackSp - reserve)
    ∃ u t, invokeLayout reserve order L program ix s = .ok () t ∧
      CpiForwardSpec s u t lay.call program ix lay.entries lay.views reserve.toNat := by
  intro lay
  let buf := s.stackSp - reserve
  have hr1 := room.1
  have hSub : buf.toNat = s.stackSp.toNat - reserve.toNat := u64_sub_toNat_noWrap hr1
  have alloc : stackAlloc reserve s = .ok buf { s with stackSp := buf } := by
    simpa only [buf, aligned] using stackAlloc_ok reserve s
  have scratch : CpiScratchFrame buf s.stackSp s { s with stackSp := buf } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨u, hMarshal, wire, scU⟩ := marshalLayout_ok order lay program ix fit scratch (Nat.le_refl _) viewWindows
  have mPtrNz : lay.entries.length ≠ 0 → (lay.call.inv u).metasPtr ≠ 0 := by
    have mEq : (lay.call.inv u).metasPtr = lay.metasPtr := by
      have ib : lay.ixPtr.toNat + 40 ≤ s.stackSp.toNat := fit.ixBounds.2
      have sl := fit.stackLimit
      cases order with
      | metasFirst =>
        simp only [marshalLayout] at hMarshal
        obtain ⟨_, v1, _, h1⟩ := (bind_ok_iff ..).mp hMarshal
        obtain ⟨_, v2, _, hIx⟩ := (bind_ok_iff ..).mp h1
        exact (IxHdrReady.of_write (by omega) hIx).2.2.1
      | infosFirst =>
        simp only [marshalLayout] at hMarshal
        obtain ⟨_, v1, _, h1⟩ := (bind_ok_iff ..).mp hMarshal
        obtain ⟨_, v2, _, hIx⟩ := (bind_ok_iff ..).mp h1
        exact (IxHdrReady.of_write (by omega) hIx).2.2.1
    rw [mEq]
    exact metasPtrNz
  have spB : s.stackSp.toNat - reserve.toNat ≤ buf.toNat ∧ buf.toNat ≤ s.stackSp.toNat := by
    rw [hSub]
    exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
  obtain ⟨t, hSys, spec⟩ := of_wire_forward (err := id) wire room.2 scU.sp scU.slot scU.txAlloc spB
    ixPtrNz mPtrNz infosPtrNz seedsCount seedsPtr fit.metasCount fit.viewsCount
    entryWindows viewWindows nodup (priv u wire) (callee u wire)
  have hRun : invokeLayout reserve order L program ix s = .ok () t :=
    (bind_ok_iff ..).mpr ⟨buf, { s with stackSp := buf }, alloc,
      (bind_ok_iff ..).mpr ⟨(), u, hMarshal, hSys⟩⟩
  exact ⟨u, t, hRun, spec⟩

private theorem metasFirst_forward_aux {reserve : UInt64} {order : CpiMarshalOrder} {s : SvmState}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (room : StackRoom s reserve.toNat) (bufNz : reserve < s.stackSp)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (seedsCount : count ≤ MAX_CPI_SIGNERS) (seedsPtr : count ≠ 0 → groups ≠ 0)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1) (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (priv : ∀ u, CpiInvokeSpec s u (metasFirstLayout (s.stackSp - reserve) entries views groups count).call
        program ix entries views →
      ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
        (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
        (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
          cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr groups count = true))
    (callee : ∀ u, CpiInvokeSpec s u (metasFirstLayout (s.stackSp - reserve) entries views groups count).call
        program ix entries views →
      cpiPrivilegesValid u.mem
        ((metasFirstLayout (s.stackSp - reserve) entries views groups count).call.inv u) = true →
      ∃ prop, s.cpiHandler u.mem
        ((metasFirstLayout (s.stackSp - reserve) entries views groups count).call.inv u) = (0, prop) ∧
        let inv := (metasFirstLayout (s.stackSp - reserve) entries views groups count).call.inv u
        let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    let lay := metasFirstLayout (s.stackSp - reserve) entries views groups count
    ∃ u t, invokeLayout reserve order (fun b => metasFirstLayout b entries views groups count) program ix s =
        .ok () t ∧
      CpiForwardSpec s u t lay.call program ix entries views reserve.toNat := by
  have hr1 := room.1
  have hr2 := room.2
  have bufPos : 0 < (s.stackSp - reserve).toNat := by
    rw [u64_sub_toNat_noWrap hr1]
    have := UInt64.lt_iff_toNat_lt.mp bufNz
    omega
  have ixNz : s.stackSp - reserve ≠ 0 := fun h => by
    rw [h] at bufPos
    exact Nat.lt_irrefl 0 bufPos
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have e40 : (UInt64.ofNat (40 + 16 * entries.length)).toNat = 40 + 16 * entries.length :=
    Nat.mod_eq_of_lt (by omega)
  have hFit : (s.stackSp - reserve).toNat + 40 + 16 * entries.length + 56 * views.length ≤ s.stackSp.toNat := by
    rw [u64_sub_toNat_noWrap hr1]
    omega
  have lfit := CpiBufLayout.Fits.of_metasFirst (groups := groups) (count := count) (Nat.le_refl _)
    hFit hr2 mc vc
  have hmNz : entries.length ≠ 0 →
      (metasFirstLayout (s.stackSp - reserve) entries views groups count).metasPtr ≠ 0 := by
    intro _
    apply layout_add_ne_zero bufPos
    rw [u64_sub_toNat_noWrap hr1, h40]
    omega
  have hiNz : views.length ≠ 0 →
      (metasFirstLayout (s.stackSp - reserve) entries views groups count).infosPtr ≠ 0 := by
    intro _
    apply layout_add_ne_zero bufPos
    rw [u64_sub_toNat_noWrap hr1, e40]
    omega
  exact invokeLayout_forward (order := order) (L := fun buf => metasFirstLayout buf entries views groups count)
    aligned room lfit ixNz hmNz hiNz seedsCount seedsPtr entryWindows viewWindows nodup priv callee

/-- Constructive forward execution for `invokeUnsigned` (`order := .metasFirst`). -/
theorem invokeUnsigned_metasFirst_forward {reserve : UInt64} {s : SvmState} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (room : StackRoom s reserve.toNat) (bufNz : reserve < s.stackSp)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1) (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (priv : ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
      (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0))
    (callee : ∀ u, let lay := metasFirstLayout (s.stackSp - reserve) entries views 0 0
        CpiInvokeSpec s u lay.call program ix entries views →
        cpiPrivilegesValid u.mem (lay.call.inv u) = true →
        ∃ prop, s.cpiHandler u.mem (lay.call.inv u) = (0, prop) ∧
          let inv := lay.call.inv u
          let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
          s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    let lay := metasFirstLayout (s.stackSp - reserve) entries views 0 0
    ∃ u t, invokeUnsigned reserve program ix entries views .metasFirst s = .ok () t ∧
      CpiForwardSpec s u t lay.call program ix entries views reserve.toNat :=
  metasFirst_forward_aux (order := .metasFirst) (groups := 0) (count := 0)
    aligned fit room bufNz mc vc (by decide) (fun h => absurd rfl h)
    entryWindows viewWindows nodup
    (fun _ _ e he => by
      obtain ⟨v, hv, hk, hw, hs⟩ := priv e he
      exact ⟨v, hv, hk, hw, fun hsg => Or.inl (hs hsg)⟩)
    callee

/-- Constructive forward execution for `invokeUnsigned` (`order := .infosFirst`). -/
theorem invokeUnsigned_infosFirst_forward {reserve : UInt64} {s : SvmState} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (room : StackRoom s reserve.toNat) (bufNz : reserve < s.stackSp)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1) (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (priv : ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
      (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0))
    (callee : ∀ u, let lay := infosFirstLayout (s.stackSp - reserve) entries views 0 0
        CpiInvokeSpec s u lay.call program ix entries views →
        cpiPrivilegesValid u.mem (lay.call.inv u) = true →
        ∃ prop, s.cpiHandler u.mem (lay.call.inv u) = (0, prop) ∧
          let inv := lay.call.inv u
          let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
          s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    let lay := infosFirstLayout (s.stackSp - reserve) entries views 0 0
    ∃ u t, invokeUnsigned reserve program ix entries views .infosFirst s = .ok () t ∧
      CpiForwardSpec s u t lay.call program ix entries views reserve.toNat := by
  have hr1 := room.1
  have hr2 := room.2
  have bufPos : 0 < (s.stackSp - reserve).toNat := by
    rw [u64_sub_toNat_noWrap hr1]
    have := UInt64.lt_iff_toNat_lt.mp bufNz
    omega
  have ixNz : s.stackSp - reserve ≠ 0 := fun h => by
    rw [h] at bufPos
    exact Nat.lt_irrefl 0 bufPos
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have v40 : (UInt64.ofNat (40 + 56 * views.length)).toNat = 40 + 56 * views.length :=
    Nat.mod_eq_of_lt (by omega)
  have hFit : (s.stackSp - reserve).toNat + 40 + 56 * views.length + 16 * entries.length ≤ s.stackSp.toNat := by
    rw [u64_sub_toNat_noWrap hr1]
    omega
  have lfit := CpiBufLayout.Fits.of_infosFirst (groups := 0) (count := 0) (Nat.le_refl _)
    hFit hr2 mc vc
  have hmNz : entries.length ≠ 0 →
      (infosFirstLayout (s.stackSp - reserve) entries views 0 0).metasPtr ≠ 0 := by
    intro _
    apply layout_add_ne_zero bufPos
    rw [u64_sub_toNat_noWrap hr1, v40]
    omega
  have hiNz : views.length ≠ 0 →
      (infosFirstLayout (s.stackSp - reserve) entries views 0 0).infosPtr ≠ 0 := by
    intro _
    apply layout_add_ne_zero bufPos
    rw [u64_sub_toNat_noWrap hr1, h40]
    omega
  exact invokeLayout_forward (order := .infosFirst) (L := fun buf => unsignedLayout buf entries views .infosFirst)
    aligned room lfit ixNz hmNz hiNz (show (0 : Ptr) ≤ MAX_CPI_SIGNERS from by decide) (fun h => absurd rfl h)
    entryWindows viewWindows nodup
    (fun _ _ e he => by
      obtain ⟨v, hv, hk, hw, hs⟩ := priv e he
      exact ⟨v, hv, hk, hw, fun hsg => Or.inl (hs hsg)⟩)
    callee

/-- Constructive forward execution for `invokeUnsigned` (`order := .metasFirst` or `.infosFirst`). -/
theorem invokeUnsigned_forward {reserve : UInt64} {order : CpiMarshalOrder} {s : SvmState}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (room : StackRoom s reserve.toNat) (bufNz : reserve < s.stackSp)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1) (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (priv : ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
      (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
      (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0))
    (callee : ∀ u, let lay := unsignedLayout (s.stackSp - reserve) entries views order
        CpiInvokeSpec s u lay.call program ix entries views →
        cpiPrivilegesValid u.mem (lay.call.inv u) = true →
        ∃ prop, s.cpiHandler u.mem (lay.call.inv u) = (0, prop) ∧
          let inv := lay.call.inv u
          let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
          s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    let buf := s.stackSp - reserve
    let lay := unsignedLayout buf entries views order
    ∃ u t, invokeUnsigned reserve program ix entries views order s = .ok () t ∧
      CpiForwardSpec s u t lay.call program ix entries views reserve.toNat := by
  cases order with
  | metasFirst =>
    exact invokeUnsigned_metasFirst_forward aligned fit room bufNz mc vc entryWindows viewWindows nodup priv callee
  | infosFirst =>
    exact invokeUnsigned_infosFirst_forward aligned fit room bufNz mc vc entryWindows viewWindows nodup priv callee

/-- Constructive forward execution for `invokeMetasFirst` with arbitrary signer seeds. -/
theorem invokeMetasFirst_forward {reserve : UInt64} {s : SvmState} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (room : StackRoom s reserve.toNat) (bufNz : reserve < s.stackSp)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (seedsCount : count ≤ MAX_CPI_SIGNERS) (seedsPtr : count ≠ 0 → groups ≠ 0)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1) (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (priv : ∀ u, CpiInvokeSpec s u (metasFirstLayout (s.stackSp - reserve) entries views groups count).call
        program ix entries views →
      ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
        (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
        (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
          cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr groups count = true))
    (callee : ∀ u, CpiInvokeSpec s u (metasFirstLayout (s.stackSp - reserve) entries views groups count).call
        program ix entries views →
      cpiPrivilegesValid u.mem
        ((metasFirstLayout (s.stackSp - reserve) entries views groups count).call.inv u) = true →
      ∃ prop, s.cpiHandler u.mem
        ((metasFirstLayout (s.stackSp - reserve) entries views groups count).call.inv u) = (0, prop) ∧
        let inv := (metasFirstLayout (s.stackSp - reserve) entries views groups count).call.inv u
        let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    let lay := metasFirstLayout (s.stackSp - reserve) entries views groups count
    ∃ u t, invokeMetasFirst reserve program ix entries views groups count s = .ok () t ∧
      CpiForwardSpec s u t lay.call program ix entries views reserve.toNat :=
  metasFirst_forward_aux (order := .metasFirst) aligned fit room bufNz mc vc
    seedsCount seedsPtr entryWindows viewWindows nodup priv callee

/-- Constructive forward execution for `invokeSigned` under `AccWindow` bounds. -/
theorem invokeSigned_forward {reserve : UInt64} {s : SvmState} {program : AccountView}
    {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView} {groups count : Ptr}
    (aligned : ((reserve + 7) &&& 0xfffffffffffffff8) = reserve)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat)
    (room : StackRoom s reserve.toNat) (bufNz : reserve < s.stackSp)
    (mc : entries.length ≤ 255) (vc : views.length ≤ 255)
    (seedsCount : count ≤ MAX_CPI_SIGNERS) (seedsPtr : count ≠ 0 → groups ≠ 0)
    (entryWindows : ∀ e ∈ entries, AccWindow e.1) (viewWindows : ∀ a ∈ views, AccWindow a)
    (nodup : (views.map (accKey s)).Nodup)
    (priv : ∀ u, CpiInvokeSpec s u (callArgs (s.stackSp - reserve) entries views groups count)
        program ix entries views →
      ∀ e ∈ entries, ∃ v ∈ views, accKey s v = accKey s e.1 ∧
        (e.2.1 ≠ 0 → s.readU8 (v + ABI.accIsWritableOffset) ≠ 0) ∧
        (e.2.2 ≠ 0 → s.readU8 (v + ABI.accIsSignerOffset) ≠ 0 ∨
          cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr groups count = true))
    (callee : ∀ u, CpiInvokeSpec s u (callArgs (s.stackSp - reserve) entries views groups count)
        program ix entries views →
      cpiPrivilegesValid u.mem ((callArgs (s.stackSp - reserve) entries views groups count).inv u) = true →
      ∃ prop, s.cpiHandler u.mem
        ((callArgs (s.stackSp - reserve) entries views groups count).inv u) = (0, prop) ∧
        let inv := (callArgs (s.stackSp - reserve) entries views groups count).inv u
        let used := s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        s.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC) :
    let call := callArgs (s.stackSp - reserve) entries views groups count
    ∃ u t, invokeSigned reserve program ix entries views groups count s = .ok () t ∧
      CpiForwardSpec s u t call program ix entries views reserve.toNat :=
  metasFirst_forward_aux (order := .infosFirst) aligned fit room bufNz mc vc
    seedsCount seedsPtr entryWindows viewWindows nodup priv callee

end CpiMarshalForward

end CpiForwardSection

/-! ## Caller-stack frame windows below `STACK_MEM_HI` -/

section CallerStackWindows

open WireAuto.CpiBufAuto (inAccMem)

/-- A live caller-stack span `[p, p + len)`: at or above the caller's stack pointer, entirely below
`STACK_MEM_HI`. Local buffers of the calling handler have this shape. -/
structure CallerStackWindow (s : SvmState) (p len : Ptr) : Prop where
  live : s.stackSp.toNat ≤ p.toNat
  top : p.toNat + len.toNat ≤ STACK_MEM_HI.toNat

namespace CallerStackWindow

variable {s s' t : SvmState} {p len off : Ptr}

/-- The buffer returned by an aligned `stackAlloc` is a caller-stack window of the allocating frame. -/
theorem of_alloc {s₀ : SvmState} {size : UInt64} (aligned : ((size + 7) &&& 0xfffffffffffffff8) = size)
    (room : StackRoom s₀ size.toNat) (alloc : stackAlloc size s₀ = .ok p s) : CallerStackWindow s p size := by
  obtain ⟨sp, total, _, _⟩ := HandlerAuto.stackAlloc_buf aligned room.1 alloc
  have hi := room.2
  exact ⟨Nat.le_of_eq (congrArg UInt64.toNat sp.symm), by omega⟩

/-- A window stays live while the stack pointer only descends. -/
theorem descend (h : CallerStackWindow s p len) (sp : s'.stackSp.toNat ≤ s.stackSp.toNat) :
    CallerStackWindow s' p len :=
  ⟨Nat.le_trans sp h.live, h.top⟩

theorem of_stepFrame {W : Ptr → Prop} {k : Nat} (h : CallerStackWindow s p len) (frame : StepFrame W k s s') :
    CallerStackWindow s' p len :=
  h.descend frame.spLe

theorem noWrap (h : CallerStackWindow s p len) : p.toNat + len.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h.top (by decide)

theorem addr (h : CallerStackWindow s p len) {width : Ptr} (fit : off.toNat + width.toNat ≤ len.toNat) :
    (p + off).toNat = p.toNat + off.toNat :=
  have nw := h.noWrap
  u64_add_toNat_noWrap (by omega)

/-- Any field of a window is a window. -/
theorem sub (h : CallerStackWindow s p len) {width : Ptr} (fit : off.toNat + width.toNat ≤ len.toNat) :
    CallerStackWindow s (p + off) width := by
  have at_ := h.addr fit
  have live := h.live
  have top := h.top
  exact ⟨by omega, by omega⟩

/-- Restrict span agreement to a field. Unlike `AccMemUnchanged.subspan`, no account-memory bound is needed. -/
theorem field (h : CallerStackWindow s p len) (same : AccMemUnchanged s t p len) {width : Ptr}
    (fit : off.toNat + width.toNat ≤ len.toNat) : AccMemUnchanged s t (p + off) width := by
  have at_ := h.addr fit
  intro x hx
  unfold inSpan at hx
  exact same x ⟨by omega, by omega⟩

theorem readU8 (h : CallerStackWindow s p len) (same : AccMemUnchanged s t p len)
    (fit : off.toNat + 1 ≤ len.toNat) : t.readU8 (p + off) = s.readU8 (p + off) :=
  (readU8_eq_of_memEqRange (h.field same (width := 1) fit)).symm

theorem readU16 (h : CallerStackWindow s p len) (same : AccMemUnchanged s t p len)
    (fit : off.toNat + 2 ≤ len.toNat) : t.readU16 (p + off) = s.readU16 (p + off) :=
  have at_ := h.addr (width := 2) fit
  have nw := h.noWrap
  (readU16_eq_of_memEqRange (by omega) (h.field same (width := 2) fit)).symm

theorem readU32 (h : CallerStackWindow s p len) (same : AccMemUnchanged s t p len)
    (fit : off.toNat + 4 ≤ len.toNat) : t.readU32 (p + off) = s.readU32 (p + off) :=
  have at_ := h.addr (width := 4) fit
  have nw := h.noWrap
  (readU32_eq_of_memEqRange (by omega) (h.field same (width := 4) fit)).symm

theorem readU64 (h : CallerStackWindow s p len) (same : AccMemUnchanged s t p len)
    (fit : off.toNat + 8 ≤ len.toNat) : t.readU64 (p + off) = s.readU64 (p + off) :=
  have at_ := h.addr (width := 8) fit
  have nw := h.noWrap
  (readU64_eq_of_memEqRange (by omega) (h.field same (width := 8) fit)).symm

theorem readPubkey (h : CallerStackWindow s p len) (same : AccMemUnchanged s t p len)
    (fit : off.toNat + 32 ≤ len.toNat) : readPubkey t (p + off) = readPubkey s (p + off) :=
  have at_ := h.addr (width := 32) fit
  have nw := h.noWrap
  (readPubkey_eq_of_memEqRange (by omega) (h.field same (width := 32) fit)).symm

end CallerStackWindow

/-- A stack address outside the info record is in no write window of a view in account memory.
The data limit rules out a window that wraps past `2^64` onto the stack. -/
theorem cpiAccountWritable_false_of_callerStack {mem prop : Ptr → UInt8} {inv : CpiInvocation}
    {s : SvmState} {a : AccountView} {ip x : Ptr}
    (hip : ip.toNat + 24 ≤ STACK_MEM_HI.toNat) (hx : x.toNat < STACK_MEM_HI.toNat)
    (info : x.toNat < ip.toNat + 16 ∨ ip.toNat + 24 ≤ x.toNat) (ma : inAccMem a 88)
    (guard : s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨ memEq32 mem a.ownerPtr inv.progKeyPtr = false ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    cpiAccountWritable mem prop inv (expectedCpiInfo s ip a) x = false := by
  have ⟨lam, own, dl, data⟩ := AccWindow.field_addrs ma
  have lo := ma.1
  refine cpiAccountWritable_false_of_outside hip info (AccWindow.of_inAccMem ma) ?_
  rcases guard with ro | foreign | limit
  · exact Or.inl ro
  · exact Or.inr ⟨Or.inl (by omega), Or.inl foreign⟩
  · exact Or.inr ⟨Or.inl (by omega), Or.inr ⟨Or.inl (by omega), Or.inl (by omega), limit, Or.inl (by omega)⟩⟩

private theorem infoMember_range {s : SvmState} {info : CpiAccountInfo} (p : Ptr) (views : List AccountView)
    (bound : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (member : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info = expectedCpiInfo s info.infoPtr a ∧ p.toNat ≤ info.infoPtr.toNat ∧
      info.infoPtr.toNat + 56 ≤ p.toNat + 56 * views.length := by
  induction views generalizing p with
  | nil => contradiction
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_succ] at bound ⊢
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h56 : (56 : UInt64).toNat = 56 := rfl
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨a, List.mem_cons_self, rfl, by
        dsimp only [expectedCpiInfo]
        omega⟩
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_toNat_noWrap (by omega)
      obtain ⟨b, hb, fields, lo, hi⟩ := ih (p + 56) (by omega) tail
      exact ⟨b, List.mem_cons_of_mem _ hb, fields, by omega, by omega⟩

/-- Preserve a caller-stack window across any `CpiInvokeSpec` whose info array is disjoint from it.
`scratch` is the only stack hypothesis: writeback touches the length cell of each info record. -/
theorem CpiInvokeSpec.preserve_caller_stack_window {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : StepFrame (writableByte call u) k s t) (window : CallerStackWindow s p len)
    (scratch : call.infosPtr.toNat + 56 * views.length ≤ p.toNat ∨ p.toNat + len.toNat ≤ call.infosPtr.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (guard : ∀ a ∈ views, s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      memEq32 u.mem a.ownerPtr (call.inv u).progKeyPtr = false ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    AccMemUnchanged s t p len := by
  apply wire.preserve frame window.live
  intro info member x hx
  obtain ⟨a, ha, eq, lo, hi⟩ := infoMember_range call.infosPtr views wire.infosEnd member
  have top := window.top
  have bound := wire.infosEnd
  unfold inSpan at hx
  rw [eq]
  exact cpiAccountWritable_false_of_callerStack (by omega) (by omega)
    (scratch.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))) (mems a ha) (guard a ha)

/-- The 1-line form: the info array lives in the callee scratch frame below the caller's stack pointer,
so every live caller buffer is disjoint from it. -/
theorem CpiInvokeSpec.preserve_caller_stack {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {k : Nat} {p len : Ptr}
    (wire : CpiInvokeSpec s u call program ix entries views)
    (frame : StepFrame (writableByte call u) k s t) (window : CallerStackWindow s p len)
    (below : call.infosPtr.toNat + 56 * views.length ≤ s.stackSp.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (guard : ∀ a ∈ views, s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      memEq32 u.mem a.ownerPtr (call.inv u).progKeyPtr = false ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    AccMemUnchanged s t p len :=
  wire.preserve_caller_stack_window frame window (Or.inl (Nat.le_trans below window.live)) mems guard

/-- A layout that fits the scratch frame `[lo, hi)` keeps its info array below `hi`. -/
theorem CpiBufLayout.Fits.infos_below {L : CpiBufLayout} {lo hi : Ptr} (fit : L.Fits lo hi) :
    L.call.infosPtr.toNat + 56 * L.views.length ≤ hi.toNat :=
  fit.infosBounds.2

/-- The `invokeSigned` buffer keeps its info array below the caller's stack pointer. -/
theorem callArgs_infos_below {s : SvmState} {reserve : UInt64} {entries : List MetaEntry}
    {views : List AccountView} {groups count : Ptr}
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat) :
    (callArgs (s.stackSp - reserve) entries views groups count).infosPtr.toNat + 56 * views.length ≤
      s.stackSp.toNat := by
  have sub : (s.stackSp - reserve).toNat = s.stackSp.toNat - reserve.toNat := u64_sub_toNat_noWrap room.1
  have lt := s.stackSp.toNat_lt
  have r1 := room.1
  have at_ : (s.stackSp - reserve + UInt64.ofNat (40 + 16 * entries.length)).toNat =
      (s.stackSp - reserve).toNat + (40 + 16 * entries.length) := u64_add_ofNat_toNat_noWrap (by omega)
  change (s.stackSp - reserve + UInt64.ofNat (40 + 16 * entries.length)).toNat + _ ≤ _
  omega

/-- `metasFirstLayout` at the reserved buffer keeps its info array below the caller's stack pointer. -/
theorem metasFirst_infos_below {s : SvmState} {reserve : UInt64} {entries : List MetaEntry}
    {views : List AccountView} {groups count : Ptr}
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat) :
    (metasFirstLayout (s.stackSp - reserve) entries views groups count).call.infosPtr.toNat +
      56 * views.length ≤ s.stackSp.toNat :=
  callArgs_infos_below (groups := groups) (count := count) fit room

/-- `infosFirstLayout` at the reserved buffer keeps its info array below the caller's stack pointer. -/
theorem infosFirst_infos_below {s : SvmState} {reserve : UInt64} {entries : List MetaEntry}
    {views : List AccountView} {groups count : Ptr}
    (fit : 40 + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat) :
    (infosFirstLayout (s.stackSp - reserve) entries views groups count).call.infosPtr.toNat +
      56 * views.length ≤ s.stackSp.toNat := by
  have sub : (s.stackSp - reserve).toNat = s.stackSp.toNat - reserve.toNat := u64_sub_toNat_noWrap room.1
  have lt := s.stackSp.toNat_lt
  have r1 := room.1
  have at_ : (s.stackSp - reserve + 40).toNat = (s.stackSp - reserve).toNat + 40 :=
    u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  change (s.stackSp - reserve + 40).toNat + _ ≤ _
  omega

/-- Either unsigned layout at the reserved buffer keeps its info array below the caller's stack pointer. -/
theorem unsigned_infos_below {s : SvmState} {reserve : UInt64} {entries : List MetaEntry}
    {views : List AccountView} {order : CpiMarshalOrder}
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat) :
    (unsignedLayout (s.stackSp - reserve) entries views order).call.infosPtr.toNat + 56 * views.length ≤
      s.stackSp.toNat := by
  cases order with
  | metasFirst => exact metasFirst_infos_below fit room
  | infosFirst => exact infosFirst_infos_below (Nat.le_trans (by omega) fit) room

/-- Caller-stack preservation straight from a forward CPI bundle. -/
theorem CpiForwardSpec.preserve_caller_stack {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {reserve : Nat} {p len : Ptr}
    (fwd : CpiForwardSpec s u t call program ix entries views reserve) (window : CallerStackWindow s p len)
    (below : call.infosPtr.toNat + 56 * views.length ≤ s.stackSp.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (guard : ∀ a ∈ views, s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      memEq32 u.mem a.ownerPtr (call.inv u).progKeyPtr = false ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    AccMemUnchanged s t p len :=
  fwd.wire.preserve_caller_stack fwd.frame window below mems guard

/-- The window also survives the call as a window of the post-state. -/
theorem CpiForwardSpec.caller_stack_after {s u t : SvmState} {call : CpiCallArgs}
    {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    {reserve : Nat} {p len : Ptr}
    (fwd : CpiForwardSpec s u t call program ix entries views reserve) (window : CallerStackWindow s p len) :
    CallerStackWindow t p len :=
  window.of_stepFrame fwd.frame

end CallerStackWindows

namespace Benchmark

open Lean Elab Command in
local elab "measure_cpi_proof " decl:command : command => do
  let start ← IO.getNumHeartbeats
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand decl)
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 2500 * 1000 then throwError "CPI proof exceeded 2,500 heartbeats ({used / 1000})"
  logInfo m!"CPI proof used {used / 1000} heartbeats"

measure_cpi_proof
/-- One signed meta, two caller infos, nine payload bytes and a callee postcondition. -/
private theorem signedMarket {s t : SvmState} {program market extra : AccountView} {p group : Ptr}
    {Post : (Ptr → UInt8) → (Ptr → UInt8) → CpiInvocation → Prop}
    (room : StackRoom s 168) (live : s.stackSp.toNat ≤ p.toNat) (endPtr : p.toNat + 9 ≤ 2 ^ 64)
    (headers : ∀ a ∈ [extra, market], AccountHeader a) (op : s.readU8 p = 23)
    (contract : CpiContract s.cpiHandler (fun mem inv => inv.dataLen = 9 ∧ mem inv.dataPtr = 23) Post)
    (run : invokeSigned 168 program ⟨p, 9⟩ [(market, 1, 1)] [extra, market] group 1 s = .ok () t) :
    let call := callArgs (s.stackSp - 168) [(market, 1, 1)] [extra, market] group 1
    ∃ u, t.cpiTrace = s.cpiTrace ++ [call.inv u] ∧ Post u.mem (proposal call u) (call.inv u) ∧
      memReadU64 u.mem ((call.inv u).dataPtr + 1) = s.readU64 (p + 1) ∧
      cpiMetaInfo u.mem (call.inv u) 0 = resolveKey (cpiInfoKey s.mem)
        (expectedCpiInfosList s call.infosPtr [extra, market]) (accKey s market) ∧
      StepFrame (writableByte call u) 168 s t := by
  intro call
  obtain ⟨u, _, wire, invoked, frame⟩ := invokeSigned_spec (by decide) (by change 168 ≤ 168; decide) room headers run
  have opcode := wire.readU8 live (off := 0) ⟨by change 1 ≤ 9; decide, endPtr⟩
  simp only [UInt64.add_zero] at opcode
  refine ⟨u, invoked.trace.trans (by rw [wire.trace]), wire.lift invoked contract ⟨wire.dataLen, opcode.trans op⟩,
    wire.readU64 live ⟨by change 9 ≤ 9; decide, endPtr⟩, ?_, frame⟩
  exact wire.lookup room.2 (headers market (List.mem_cons_of_mem _ List.mem_cons_self)) headers
    (w := 1) (sg := 1) rfl

measure_cpi_proof
/-- Recover a caller key plus a one-byte bump, the request fields and the frame together. -/
private theorem initPda {s t : SvmState} {sys payer target : AccountView} {owner group key bump : Ptr}
    (env : CreateAccountInputs s sys payer target owner group [⟨key, 32⟩, ⟨bump, 1⟩])
    (run : SystemProgram.createAccount sys payer target 5000 128 owner group s = .ok () t) :
    let call := createCall s payer target group
    ∃ u, t.cpiTrace = s.cpiTrace ++ [call.inv u] ∧
      memReadU32 u.mem (call.inv u).dataPtr = 0 ∧
      memReadU64 u.mem ((call.inv u).dataPtr + 4) = 5000 ∧ memReadU64 u.mem ((call.inv u).dataPtr + 12) = 128 ∧
      memReadPubkey u.mem ((call.inv u).dataPtr + 20) = readPubkey s owner ∧
      pdaDerive (pubkeyToBytes (readPubkey s key) ++ [s.readU8 bump]) s.callerProgramId =
        pubkeyToBytes (accKey s target) ∧
      StepFrame (writableByte call u) 240 s t := by
  obtain ⟨u, _, spec⟩ := createAccount_pda_spec env run
  exact ⟨u, spec.trace, spec.opcode, spec.amount, spec.size, spec.ownerKey,
    (seedBytes_key_bump s key bump) ▸ spec.derives, spec.frame⟩

/- A recording handler checks the bytes it receives. The two tests observe committed memory
   and the trace, exercising successful PDA authorization through the real syscall. -/
private def recordingHandler : VerifyCpiHandler := fun mem inv => Id.run do
  let create := memIsZero32 mem inv.progKeyPtr
  let index := if create then 1 else 0
  let some target := cpiMetaInfo mem inv index | return (1, mem)
  if create then
    let some payer := cpiMetaInfo mem inv 0 | return (1, mem)
    let amount := memReadU64 mem (inv.dataPtr + 4)
    let space := memReadU64 mem (inv.dataPtr + 12)
    let owner := memReadPubkey mem (inv.dataPtr + 20)
    if inv.dataLen != 52 || memReadU32 mem inv.dataPtr != 0 || amount != 5000 || space != 128 ||
        owner != (⟨7, 8, 9, 10⟩ : Pubkey) then return (1, mem)
    let m := memWriteU64 mem payer.lamportsPtr (memReadU64 mem payer.lamportsPtr - amount)
    let m := memWriteU64 m target.lamportsPtr amount
    let m := memWriteU64 (memWriteU64 m (target.infoPtr + 16) space) (target.lamportsPtr + 8) space
    return (0, (writePubkey { SvmState.empty with mem := m } target.ownerPtr owner).mem)
  if memReadU64 mem inv.progKeyPtr != 99 || inv.dataLen != 9 || mem inv.dataPtr != 23 then return (1, mem)
  return (0, memWriteU64 mem target.lamportsPtr (memReadU64 mem (inv.dataPtr + 1)))

private def exerciseCalls : Bool := Id.run do
  let system := ACC_MEM_LO + 0x100
  let program : AccountView := ACC_MEM_LO + 0x200
  let payer : AccountView := ACC_MEM_LO + 0x300
  let target : AccountView := ACC_MEM_LO + 0x400
  let data := ACC_MEM_LO + 0x4000
  let owner := data + 16
  let group := data + 48
  let descriptors := group + 16
  let bump := descriptors + 16
  let caller := 0x55 :: List.replicate 31 0
  let s := { SvmState.empty with callerProgramId := caller, cpiHandler := recordingHandler }
  let s := (s.writeU64 program.keyPtr 99).writeU64 payer.keyPtr 42
  let s := ((s.writeU8 (payer + 1) 1).writeU8 (payer + 2) 1).writeU64 (payer + 72) 6000
  let s := (s.writeBytes target.keyPtr (pdaDerive [2] caller)).writeU8 (target + 2) 1
  let s := ((s.writeU8 data 23).writeU64 (data + 1) 37).writeU8 bump 2
  let s := (writePubkey s owner ⟨7, 8, 9, 10⟩).writeU64 descriptors bump
  let s := ((s.writeU64 (descriptors + 8) 1).writeU64 group descriptors).writeU64 (group + 8) 1
  let .ok () external := invokeSigned 168 program ⟨data, 9⟩ [(target, 1, 1)] [payer, target] group 1 s
    | return false
  let .ok () created := SystemProgram.createAccount system payer target 5000 128 owner group s | return false
  return external.readU64 (target + 72) == 37 && external.readU64 (payer + 72) == 6000 &&
    created.readU64 (target + 72) == 5000 && created.readU64 (payer + 72) == 1000 &&
    created.readU64 (target + 80) == 128 && accOwner created target == readPubkey s owner &&
    external.cpiTrace.length == 1 && created.cpiTrace.length == 1

#guard exerciseCalls

open Lean Elab Command in
local elab "measure_cpi_v2_proof " decl:command : command => do
  let start ← IO.getNumHeartbeats
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand decl)
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 1500 * 1000 then throwError "CPI v2 proof exceeded 1,500 heartbeats ({used / 1000})"
  logInfo m!"CPI v2 proof used {used / 1000} heartbeats"

measure_cpi_v2_proof
/-- Metas-before-infos backward soundness with `inAccMem` (`STACK_MEM_HI`) accounts and clean-span frame. -/
private theorem metasBeforeInfosAccMem {s t : SvmState} {program market extra : AccountView} {p group : Ptr}
    {Post : (Ptr → UInt8) → (Ptr → UInt8) → CpiInvocation → Prop}
    (room : StackRoom s 168) (live : s.stackSp.toNat ≤ p.toNat) (endPtr : p.toNat + 9 ≤ 2 ^ 64)
    (mems : ∀ a ∈ [extra, market], WireAuto.CpiBufAuto.inAccMem a 88)
    (extraRo : s.readU8 (extra + ABI.accIsWritableOffset) = 0)
    (marketSpan : market.dataPtr.toNat + (s.readU64 (market + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (extraBelow : extra.dataPtr.toNat + 32 ≤ market.toNat)
    (op : s.readU8 p = 23)
    (contract : CpiContract s.cpiHandler (fun mem inv => inv.dataLen = 9 ∧ mem inv.dataPtr = 23) Post)
    (run : invokeMetasFirst 168 program ⟨p, 9⟩ [(market, 1, 1)] [extra, market] group 1 s = .ok () t) :
    let lay := metasFirstLayout (s.stackSp - 168) [(market, 1, 1)] [extra, market] group 1
    ∃ u, t.cpiTrace = s.cpiTrace ++ [lay.call.inv u] ∧ Post u.mem (proposal lay.call u) (lay.call.inv u) ∧
      memReadU64 u.mem ((lay.call.inv u).dataPtr + 1) = s.readU64 (p + 1) ∧
      cpiMetaInfo u.mem (lay.call.inv u) 0 = resolveKey (cpiInfoKey s.mem)
        (expectedCpiInfosList s lay.call.infosPtr [extra, market]) (accKey s market) ∧
      AccMemUnchanged s t extra.dataPtr 32 ∧
      StepFrame (writableByte lay.call u) 168 s t := by
  intro lay
  have mc : [(market, (1 : UInt8), (1 : UInt8))].length ≤ 255 := Nat.le_add_right 1 254
  have vc : [extra, market].length ≤ 255 := Nat.le_add_right 2 253
  obtain ⟨u, _, wire, invoked, frame⟩ :=
    invokeMetasFirst_inAccMem_spec rfl (by exact Nat.le_refl 168) room mc vc mems run
  have opcode := wire.readU8_zero live (Nat.le_add_right 1 8) endPtr
  refine ⟨u, invoked.trace.trans (congrArg (· ++ [lay.call.inv u]) wire.trace),
    wire.lift invoked contract ⟨wire.dataLen, opcode.trans op⟩,
    wire.readU64 live (off := 1) ⟨Nat.le_refl 9, endPtr⟩, ?_, ?_, frame⟩
  · exact wire.lookup_inAccMem room.2 (mems market (List.mem_cons_of_mem _ List.mem_cons_self))
      mems (w := 1) (sg := 1) rfl
  · exact wire.preserve_ro_data_two (len := 32) frame room.2 (mems extra List.mem_cons_self)
      (mems market (List.mem_cons_of_mem _ List.mem_cons_self)) extraRo marketSpan (Or.inl extraBelow)

measure_cpi_v2_proof
/-- Constructive forward `invokeUnsigned` (`metasFirst`) witness with `inAccMem` (`STACK_MEM_HI`) accounts. -/
private theorem unsignedForwardWitness {s : SvmState} {program extra target : AccountView} {p : Ptr}
    (room : StackRoom s 168) (bufNz : (168 : UInt64) < s.stackSp)
    (progMem : WireAuto.CpiBufAuto.inAccMem program 88)
    (mems : ∀ a ∈ [extra, target], WireAuto.CpiBufAuto.inAccMem a 88)
    (distinct : accKey s extra ≠ accKey s target)
    (wrt : s.readU8 (target + ABI.accIsWritableOffset) ≠ 0)
    (sig : s.readU8 (target + ABI.accIsSignerOffset) ≠ 0)
    (owned : accOwner s target = accKey s program)
    (tLen : s.readU64 (target + ABI.accDataLenOffset) = 72)
    (extraRo : s.readU8 (extra + ABI.accIsWritableOffset) = 0)
    (tDisj : target.dataPtr.toNat + 72 + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (extraBelow : extra.dataPtr.toNat + 32 ≤ target.toNat)
    (txOk : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (callee : ∀ u, (metasFirstLayout (s.stackSp - 168) [(target, 1, 1)] [extra, target] 0 0).call.inv u |>
      fun inv => cpiPrivilegesValid u.mem inv = true →
        ∃ prop, s.cpiHandler u.mem inv = (0, prop) ∧
          memReadU64 prop (target.dataPtr + 64) = 777 ∧
          (∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x)) :
    let lay := metasFirstLayout (s.stackSp - 168) [(target, 1, 1)] [extra, target] 0 0
    ∃ u t, invokeUnsigned 168 program ⟨p, 9⟩ [(target, 1, 1)] [extra, target] .metasFirst s = .ok () t ∧
      t.readU64 (target.dataPtr + 64) = 777 ∧
      AccMemUnchanged s t extra.dataPtr 32 ∧
      StepFrame (writableByte lay.call u) 168 s t := by
  intro lay
  have memE := mems extra List.mem_cons_self
  have memT := mems target (List.mem_cons_of_mem _ List.mem_cons_self)
  have winP := AccWindow.of_inAccMem progMem
  have winT := AccWindow.of_inAccMem memT
  have wins := forall_mem_two (AccWindow.of_inAccMem memE) winT
  have eWins : ∀ e ∈ [(target, (1 : UInt8), (1 : UInt8))], AccWindow e.1 := fun e he => by
    obtain rfl := List.mem_singleton.mp he
    exact winT
  obtain ⟨u, t, hRun, spec⟩ := CpiMarshalForward.invokeUnsigned_metasFirst_forward
    (program := program) (ix := ⟨p, 9⟩)
    rfl (by exact Nat.le_refl 168) room bufNz (by exact Nat.le_add_right 1 254) (by exact Nat.le_add_right 2 253)
    eWins wins (nodup_keys_two distinct)
    (fun e he => by
      obtain rfl := List.mem_singleton.mp he
      exact ⟨target, List.mem_cons_of_mem _ List.mem_cons_self, rfl, fun _ => wrt, fun _ => sig⟩)
    (fun u wire priv =>
      have ⟨prop, hc, _, hPres⟩ := callee u priv
      CpiMarshalForward.budget_of_stackPreserved wire prop hc txOk hPres)
  have priv := spec.ok.privileges
  obtain ⟨prop, hc, hVal, _⟩ := callee u priv
  have hPropEq : proposal lay.call u = prop :=
    congrArg Prod.snd (spec.ok.success.symm.trans (spec.wire.handler ▸ hc))
  have hTnw : target.dataPtr.toNat + (s.readU64 (target + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := tLen ▸ tDisj
  have hFit64 : (64 : UInt64).toNat + 8 ≤ (s.readU64 (target + ABI.accDataLenOffset)).toNat := by
    rw [tLen]
    exact Nat.le_refl 72
  have h64 : t.readU64 (target.dataPtr + 64) = 777 :=
    (spec.writeback_view_owned_u64 room.2 winT winP wins (i := 0) (w := 1) (sg := 1)
      rfl (resolveKey_second distinct) u8_one_ne_zero owned hTnw hFit64).trans
      (hPropEq ▸ hVal)
  have keepExtra := spec.preserve_ro_data_two (len := 32) room.2 memE memT
    extraRo hTnw (Or.inl extraBelow)
  exact ⟨u, t, hRun, h64, keepExtra, spec.frame⟩

/-- Custom stack CPI sequence writing ix bytes, PDA seed group, metas-before-infos, and ix header. -/
private def customSlicesCpiSeq (program : AccountView) (metaEntry : MetaEntry)
    (views : List AccountView) (op : UInt8) (amt : UInt64) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 224
  storeU8 (buf + 168) 0 op
  storeU64 (buf + 168) 1 amt
  storeU8 (buf + 200) 0 bump
  storeU64 (buf + 184) 0 (buf + 200)
  storeU64 (buf + 184) 8 1
  storeU64 (buf + 208) 0 (buf + 184)
  storeU64 (buf + 208) 8 1
  writeMetasList (buf + 40) [metaEntry]
  writeInfosList (buf + 56) views
  CPI.writeInstruction buf program.keyPtr (buf + 40) 1 (buf + 168) 9
  let rc ← sysInvokeSignedC buf (buf + 56) (UInt64.ofNat views.length) (buf + 208) 1
  SolanaM.require (rc == 0) rc

measure_cpi_v2_proof
/-- Constructive forward & backward witness for a custom `storeU8`/`storeU64` + seed + metas-first CPI sequence. -/
private theorem customSlicesSignedForward {s : SvmState} {program extra target : AccountView}
    {op bump : UInt8} {amt : UInt64}
    (room : StackRoom s 224) (bufNz : (224 : UInt64) < s.stackSp)
    (progMem : WireAuto.CpiBufAuto.inAccMem program 88)
    (mems : ∀ a ∈ [extra, target], WireAuto.CpiBufAuto.inAccMem a 88)
    (distinct : accKey s extra ≠ accKey s target)
    (wrt : s.readU8 (target + ABI.accIsWritableOffset) ≠ 0)
    (owned : accOwner s target = accKey s program)
    (callerLen : s.callerProgramId.length = 32)
    (pdaKey : pdaDerive [bump] s.callerProgramId = pubkeyToBytes (accKey s target))
    (pdaOff : Ed25519.isOffCurveBytes (pdaDerive [bump] s.callerProgramId) = true)
    (tLen : s.readU64 (target + ABI.accDataLenOffset) = 16)
    (extraRo : s.readU8 (extra + ABI.accIsWritableOffset) = 0)
    (tDisj : target.dataPtr.toNat + 16 + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (extraBelow : extra.dataPtr.toNat + 32 ≤ target.toNat)
    (txOk : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (callee : ∀ u,
      let inv := (metasFirstLayout (s.stackSp - 224) [(target, 1, 1)] [extra, target]
        (s.stackSp - 224 + 208) 1).call.inv u
      cpiPrivilegesValid u.mem inv = true →
        ∃ prop, s.cpiHandler u.mem inv = (0, prop) ∧
          prop (target.dataPtr + 0) = 99 ∧
          (∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x)) :
    let buf := s.stackSp - 224
    let L := metasFirstLayout buf [(target, 1, 1)] [extra, target] (buf + 208) 1
    ∃ u t, customSlicesCpiSeq program (target, 1, 1) [extra, target] op amt bump s = .ok () t ∧
      CpiForwardSpec s u t L.call program ⟨buf + 168, 9⟩ L.entries L.views 224 ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [op] ++ u64ToLeBytes amt ∧
      t.readU8 (target.dataPtr + 0) = 99 ∧
      AccMemUnchanged s t extra.dataPtr 32 := by
  dsimp only
  generalize hBufEq : s.stackSp - 224 = buf at callee ⊢
  let ix : ByteSlice := ⟨buf + 168, 9⟩
  obtain ⟨hAlloc, bg, sc0⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 224) rfl room bufNz hBufEq
  have hr2 := room.2
  have memE := mems extra List.mem_cons_self
  have memT := mems target (List.mem_cons_of_mem _ List.mem_cons_self)
  have winT := AccWindow.of_inAccMem88 memT
  obtain ⟨s2, hIxAct, sc2, brIx2, _⟩ := bg.op_u64_seq sc0 168 op amt (Nat.le_add_right 177 47)
  obtain ⟨s7, hSeedAct, sc7, sd5, wSeedAll⟩ := Seed1Ready.seq_block40 (bump := bump) 184 bg sc2
    (Nat.le_refl 224)
  obtain ⟨u, t, hRest, spec, scU, wHdr⟩ := CpiMarshalForward.metasFirst_two_one_forward (err := id)
    bg program extra target ix 1 1 (buf + 208) 1 sc7 (Nat.le_add_right 168 56) memE memT distinct
    CpiMarshalForward.one_le_maxCpiSigners
    (fun _ => bg.off_ne_zero (k := 208) (Nat.le_add_right 208 16))
    (fun u scU wHdr => by
      have pdaAuth := sd5.cpiSignedBySeeds_block40 bg winT scU (Nat.le_refl 224)
        (Nat.le_add_right 168 56) (Or.inl (Nat.le_add_right 168 16)) wHdr callerLen pdaKey pdaOff
      exact ⟨fun _ => wrt, fun _ => Or.inr pdaAuth⟩)
    (fun u priv =>
      have ⟨prop, hc, _, hPres⟩ := callee u priv
      ⟨prop, hc, hPres⟩)
    txOk
  have hSeq : customSlicesCpiSeq program (target, 1, 1) [extra, target] op amt bump s = .ok () t :=
    bind_seq_ok hAlloc (bind_left2_ok hIxAct (bind_left5_ok hSeedAct hRest))
  have brIxU := brIx2.preserveSpan2 bg (k2 := 184) (k3 := 0) (w1 := 9) (w2 := 40) (w3 := 168)
    (Nat.le_add_right 177 47) (Nat.le_refl 224) (Nat.le_add_right 168 56) rfl
    (Or.inl (Nat.le_add_right 177 7)) (Or.inr (Nat.le_refl 168)) wSeedAll wHdr
  have hWireBytes := spec.wire.bytes_of_ready_len brIxU (n := 9) rfl
  obtain ⟨prop, hc, hVal, _⟩ := callee u spec.ok.privileges
  have hTnw : target.dataPtr.toNat + (s.readU64 (target + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := tLen ▸ tDisj
  have hU8 : t.readU8 (target.dataPtr + 0) = 99 :=
    (spec.writeback_two_second_owned_u8 hr2 (AccWindow.of_inAccMem88 progMem) memE memT distinct
      u8_one_ne_zero owned hTnw (tLen ▸ Nat.zero_lt_succ 15)).trans (spec.handler_prop hc ▸ hVal)
  have keepExtra := spec.preserve_ro_data_two (len := 32) hr2 memE memT
    extraRo hTnw (Or.inl extraBelow)
  exact ⟨u, t, hSeq, spec, hWireBytes, hU8, keepExtra⟩

private def exerciseV2Calls : Bool := Id.run do
  let program : AccountView := STACK_MEM_HI + 0x100
  let extra : AccountView := STACK_MEM_HI + 0x200
  let target : AccountView := STACK_MEM_HI + 0x300
  let data := STACK_MEM_HI + 0x4000
  let group := data + 32
  let descriptors := group + 16
  let bump := descriptors + 16
  let caller := 0x55 :: List.replicate 31 0
  let s := { SvmState.empty with callerProgramId := caller, cpiHandler := recordingHandler }
  let s := (s.writeU64 program.keyPtr 99).writeU64 extra.keyPtr 42
  let s := ((s.writeU8 (extra + 1) 1).writeU8 (extra + 2) 1).writeU64 (extra + 72) 6000
  let s := (s.writeBytes target.keyPtr (pdaDerive [2] caller)).writeU8 (target + 2) 1
  let s := (s.writeU64 (target + 72) 10).writeU64 (target + 80) 0
  let s := ((s.writeU8 data 23).writeU64 (data + 1) 888).writeU8 bump 2
  let s := (s.writeU64 descriptors bump).writeU64 (descriptors + 8) 1
  let s := (s.writeU64 group descriptors).writeU64 (group + 8) 1
  let .ok () sMetas := invokeMetasFirst 168 program ⟨data, 9⟩ [(target, 1, 1)] [extra, target] group 1 s
    | return false
  let sSigned := s.writeU8 (target + 1) 1
  let .ok () sUnsigM := invokeUnsigned 168 program ⟨data, 9⟩ [(target, 1, 1)] [extra, target] .metasFirst sSigned
    | return false
  let .ok () sUnsigI := invokeUnsigned 168 program ⟨data, 9⟩ [(target, 1, 1)] [extra, target] .infosFirst sSigned
    | return false
  let .ok () sCustom := customSlicesCpiSeq program (target, 1, 1) [extra, target] 23 555 2 s
    | return false
  return target < ACC_MEM_LO &&
    sMetas.readU64 (target + 72) == 888 && sMetas.readU64 (extra + 72) == 6000 && sMetas.cpiTrace.length == 1 &&
    sUnsigM.readU64 (target + 72) == 888 && sUnsigM.cpiTrace.length == 1 &&
    sUnsigI.readU64 (target + 72) == 888 && sUnsigI.cpiTrace.length == 1 &&
    sCustom.readU64 (target + 72) == 555 && sCustom.cpiTrace.length == 1

#guard exerciseV2Calls

section CallerStackBench

open WireAuto.CpiBufAuto (inAccMem)

open Lean Elab Command in
local elab "measure_cpi_v3_proof " decl:command : command => do
  let start ← IO.getNumHeartbeats
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) (elabCommand decl)
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 2000 * 1000 then throwError "CPI v3 proof exceeded 2,000 heartbeats ({used / 1000})"
  logInfo m!"CPI v3 proof used {used / 1000} heartbeats"

measure_cpi_v3_proof
/-- A 48-byte caller local survives a signed metas-first CPI: one application, then typed field reads. -/
private theorem callerLocalSurvives {s t : SvmState} {program market extra : AccountView} {p group q : Ptr}
    (room : StackRoom s 168) (mems : ∀ a ∈ [extra, market], inAccMem a 88)
    (extraRo : s.readU8 (extra + ABI.accIsWritableOffset) = 0)
    (marketSpan : market.dataPtr.toNat + (s.readU64 (market + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (buffer : CallerStackWindow s q 48)
    (run : invokeMetasFirst 168 program ⟨p, 9⟩ [(market, 1, 1)] [extra, market] group 1 s = .ok () t) :
    t.readU64 (q + 8) = s.readU64 (q + 8) ∧ readPubkey t (q + 16) = readPubkey s (q + 16) ∧
      t.readU8 (q + 47) = s.readU8 (q + 47) ∧ CallerStackWindow t q 48 := by
  have mc : [(market, (1 : UInt8), (1 : UInt8))].length ≤ 255 := Nat.le_add_right 1 254
  have vc : [extra, market].length ≤ 255 := Nat.le_add_right 2 253
  obtain ⟨u, _, wire, _, frame⟩ :=
    invokeMetasFirst_inAccMem_spec rfl (by exact Nat.le_refl 168) room mc vc mems run
  have same := wire.preserve_caller_stack frame buffer (metasFirst_infos_below (by exact Nat.le_refl 168) room)
    mems (forall_mem_two (Or.inl extraRo) (Or.inr (Or.inr marketSpan)))
  exact ⟨buffer.readU64 same (by decide), buffer.readPubkey same (by decide), buffer.readU8 same (by decide),
    buffer.of_stepFrame frame⟩

measure_cpi_v3_proof
/-- The original `invokeSigned` layout and a freshly allocated local buffer. -/
private theorem allocatedLocalSurvives {s₀ s t : SvmState} {program market : AccountView} {p group q : Ptr}
    (roomAlloc : StackRoom s₀ 32) (alloc : stackAlloc 32 s₀ = .ok q s)
    (room : StackRoom s 112) (mems : ∀ a ∈ [market], inAccMem a 88)
    (marketSpan : market.dataPtr.toNat + (s.readU64 (market + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (run : invokeSigned 112 program ⟨p, 9⟩ [(market, 1, 1)] [market] group 1 s = .ok () t) :
    AccMemUnchanged s t q 32 ∧ t.readU64 (q + 24) = s.readU64 (q + 24) := by
  have buffer : CallerStackWindow s q 32 := .of_alloc rfl roomAlloc alloc
  have mc : [(market, (1 : UInt8), (1 : UInt8))].length ≤ 255 := Nat.le_add_right 1 254
  have vc : [market].length ≤ 255 := Nat.le_add_right 1 254
  obtain ⟨u, _, wire, _, frame⟩ := invokeSigned_inAccMem_spec rfl (by exact Nat.le_refl 112) room mc vc mems run
  have same := wire.preserve_caller_stack frame buffer (callArgs_infos_below (by exact Nat.le_refl 112) room)
    mems (forall_mem_singleton (Or.inr (Or.inr marketSpan)))
  exact ⟨same, buffer.readU64 same (by decide)⟩

measure_cpi_v3_proof
/-- An unsigned infos-first call (`sysInvokeC` shape): the same single application. -/
private theorem unsignedLocalSurvives {s t : SvmState} {program target extra : AccountView} {p q : Ptr}
    (room : StackRoom s 168) (mems : ∀ a ∈ [extra, target], inAccMem a 88)
    (extraRo : s.readU8 (extra + ABI.accIsWritableOffset) = 0)
    (foreign : accOwner s target ≠ accKey s program) (progMem : inAccMem program 88)
    (buffer : CallerStackWindow s q 24)
    (run : invokeUnsigned 168 program ⟨p, 9⟩ [(target, 1, 1)] [extra, target] .infosFirst s = .ok () t) :
    t.readU64 (q + 16) = s.readU64 (q + 16) ∧ t.readU32 (q + 4) = s.readU32 (q + 4) := by
  have mc : [(target, (1 : UInt8), (1 : UInt8))].length ≤ 255 := Nat.le_add_right 1 254
  have vc : [extra, target].length ≤ 255 := Nat.le_add_right 2 253
  have wins : ∀ a ∈ [extra, target], AccWindow a := fun a ha => AccWindow.of_inAccMem (mems a ha)
  obtain ⟨u, _, wire, _, frame⟩ := invokeUnsigned_spec rfl (by exact Nat.le_refl 168) room mc vc wins run
  have notOwned := wire.not_owned_of_accOwner room.2
    (wins target (List.mem_cons_of_mem _ List.mem_cons_self)) (AccWindow.of_inAccMem progMem) foreign
  have same := wire.preserve_caller_stack frame buffer (unsigned_infos_below (by exact Nat.le_refl 168) room)
    mems (forall_mem_two (Or.inl extraRo) (Or.inr (Or.inl notOwned)))
  exact ⟨buffer.readU64 same (by decide), buffer.readU32 same (by decide)⟩

/-- The forward bundle of an unsigned infos-first call feeds the same lemma. -/
example {s u t : SvmState} {program : AccountView} {ix : ByteSlice} {entries : List MetaEntry}
    {views : List AccountView} {reserve : UInt64} {p len : Ptr}
    (fwd : CpiForwardSpec s u t (infosFirstLayout (s.stackSp - reserve) entries views 0 0).call program ix
      entries views reserve.toNat)
    (fit : 40 + 16 * entries.length + 56 * views.length ≤ reserve.toNat) (room : StackRoom s reserve.toNat)
    (window : CallerStackWindow s p len) (mems : ∀ a ∈ views, inAccMem a 88)
    (ro : ∀ a ∈ views, s.readU8 (a + ABI.accIsWritableOffset) = 0) : AccMemUnchanged s t p len :=
  fwd.preserve_caller_stack window (unsigned_infos_below (order := .infosFirst) fit room) mems
    fun a ha => Or.inl (ro a ha)

section CallerStackSoundness

variable {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {ix : ByteSlice}
  {entries : List MetaEntry} {views : List AccountView} {k : Nat} {p len : Ptr}

/-- All four hypotheses present: one application. -/
example (wire : CpiInvokeSpec s u call program ix entries views) (frame : StepFrame (writableByte call u) k s t)
    (window : CallerStackWindow s p len) (below : call.infosPtr.toNat + 56 * views.length ≤ s.stackSp.toNat)
    (mems : ∀ a ∈ views, inAccMem a 88)
    (guard : ∀ a ∈ views, s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      memEq32 u.mem a.ownerPtr (call.inv u).progKeyPtr = false ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    AccMemUnchanged s t p len := by
  first
    | exact wire.preserve_caller_stack frame window (by assumption) mems (by assumption)
    | exact wire.preserve_caller_stack_window frame window (by first | assumption | omega) mems (by assumption)

/-- Without the info array below the caller's stack pointer, writeback may hit the window. -/
example (_wire : CpiInvokeSpec s u call program ix entries views)
    (_frame : StepFrame (writableByte call u) k s t)
    (_window : CallerStackWindow s p len) (_mems : ∀ a ∈ views, inAccMem a 88)
    (_guard : ∀ a ∈ views, s.readU8 (a + ABI.accIsWritableOffset) = 0 ∨
      memEq32 u.mem a.ownerPtr (call.inv u).progKeyPtr = false ∨
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    True := by
  fail_if_success
    have : AccMemUnchanged s t p len := by
      first
        | exact _wire.preserve_caller_stack _frame _window (by assumption) _mems (by assumption)
        | exact _wire.preserve_caller_stack_window _frame _window (by first | assumption | omega) _mems
            (by assumption)
  trivial

/-- Without the per-view guard, an owned data window could wrap past `2^64` onto the stack. -/
example (_wire : CpiInvokeSpec s u call program ix entries views)
    (_frame : StepFrame (writableByte call u) k s t)
    (_window : CallerStackWindow s p len) (_below : call.infosPtr.toNat + 56 * views.length ≤ s.stackSp.toNat)
    (_mems : ∀ a ∈ views, inAccMem a 88) : True := by
  fail_if_success
    have : AccMemUnchanged s t p len := by
      first
        | exact _wire.preserve_caller_stack _frame _window (by assumption) _mems (by assumption)
        | exact _wire.preserve_caller_stack_window _frame _window (by first | assumption | omega) _mems
            (by assumption)
  trivial

/-- A window overlapping the info array is not covered by the disjointness side condition. -/
example (_window : CallerStackWindow s call.infosPtr 56) (_one : views.length = 1) : True := by
  fail_if_success
    have : call.infosPtr.toNat + 56 * views.length ≤ call.infosPtr.toNat ∨
        call.infosPtr.toNat + (56 : UInt64).toNat ≤ call.infosPtr.toNat := by
      have width : (56 : UInt64).toNat = 56 := rfl
      omega
  trivial

/-- A span ending at `STACK_MEM_HI` is a window. One byte further is not. -/
example (live : s.stackSp.toNat ≤ p.toNat) (top : p.toNat + len.toNat ≤ STACK_MEM_HI.toNat) :
    CallerStackWindow s p len :=
  ⟨live, by omega⟩

example (_live : s.stackSp.toNat ≤ p.toNat) (_top : p.toNat + len.toNat ≤ STACK_MEM_HI.toNat + 1) : True := by
  fail_if_success
    have : CallerStackWindow s p len := ⟨_live, by omega⟩
  trivial

/-- A span below the caller's stack pointer is callee scratch, not a window. -/
example (_dead : p.toNat < s.stackSp.toNat) (_top : p.toNat + len.toNat ≤ STACK_MEM_HI.toNat) : True := by
  fail_if_success
    have : CallerStackWindow s p len := ⟨by omega, _top⟩
  trivial

end CallerStackSoundness

/-- A callee that credits the target and also proposes a write into the caller's stack local. -/
private def scribblingHandler (local_ : Ptr) : VerifyCpiHandler := fun mem inv => Id.run do
  let some target := cpiMetaInfo mem inv 0 | return (1, mem)
  return (0, memWriteU64 (memWriteU64 mem target.lamportsPtr 888) local_ 0xdead)

/-- Runtime writeback applies the credit and drops the proposed write to the caller's local. -/
private def exerciseCallerStack : Bool := Id.run do
  let program : AccountView := STACK_MEM_HI + 0x100
  let extra : AccountView := STACK_MEM_HI + 0x200
  let target : AccountView := STACK_MEM_HI + 0x300
  let data := STACK_MEM_HI + 0x4000
  let group := data + 32
  let descriptors := group + 16
  let bump := descriptors + 16
  let buffer := STACK_MEM_HI - 64
  let caller := 0x55 :: List.replicate 31 0
  let s := { SvmState.empty with callerProgramId := caller, cpiHandler := scribblingHandler buffer }
  let s := { s with stackSp := buffer }
  let s := (s.writeU64 program.keyPtr 99).writeU64 extra.keyPtr 42
  let s := (s.writeBytes target.keyPtr (pdaDerive [2] caller)).writeU8 (target + 2) 1
  let s := ((s.writeU64 (target + 72) 10).writeU64 (target + 80) 0).writeU8 bump 2
  let s := (s.writeU64 descriptors bump).writeU64 (descriptors + 8) 1
  let s := ((s.writeU64 group descriptors).writeU64 (group + 8) 1).writeU64 buffer 7
  let .ok () post := invokeMetasFirst 168 program ⟨data, 9⟩ [(target, 1, 1)] [extra, target] group 1 s
    | return false
  return post.readU64 (target + 72) == 888 && post.readU64 buffer == 7 && post.cpiTrace.length == 1

#guard exerciseCallerStack

end CallerStackBench

end Benchmark

end LeanSVM.Verify.CpiInvokeAuto

open Lean Elab Command LeanSVM.Verify in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.CpiInvokeAuto.")

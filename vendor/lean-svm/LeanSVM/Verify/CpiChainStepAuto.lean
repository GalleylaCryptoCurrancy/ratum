import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.TxCommitAuto
import LeanSVM.Verify.ConstructiveChainAuto

/-! Compose a signed invocation with its enclosing transaction, using the original transaction's slot layout. -/

namespace LeanSVM.Verify.CpiChainStepAuto

open LeanSVM AccountFrameAuto CpiInvokeAuto DispatchAuto MathSpecs TxCommitAuto

abbrev Memory := Ptr → UInt8

/-- Instruction-meta indices are independent of both the order of forwarded infos and transaction slots. -/
structure CalleeContract where
  programId : Pubkey
  authority : Pubkey
  authorityMeta : Nat
  dirtyMetas : List Nat
  Pre : Memory → CpiInvocation → Prop
  Post : Memory → Memory → CpiInvocation → Prop

/-- The signer is a PDA of this transaction's caller. The selected info came from Agave key resolution. -/
def CalleeContract.Admitted (C : CalleeContract) (caller : Pubkey) (mem : Memory) (inv : CpiInvocation) : Prop :=
  isProgInv C.programId mem inv ∧ inv.callerProgramId = pubkeyToBytes caller ∧
    (∃ m info, (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[C.authorityMeta]? = some m ∧
      cpiMetaInfo mem inv C.authorityMeta = some info ∧ cpiInfoKey mem info = C.authority ∧
      m.isSigner = true ∧ info.isSigner = false ∧
      cpiSignedBySeeds mem inv.callerProgramId info.keyPtr inv.seedsPtr inv.seedsLen = true) ∧ C.Pre mem inv

/-- A canonical account slot includes its header and its permitted realloc window. -/
def CalleeContract.DirtyByte (C : CalleeContract) (mem : Memory) (inv : CpiInvocation) (p : Ptr) : Prop :=
  ∃ i ∈ C.dirtyMetas, ∃ info, cpiMetaInfo mem inv i = some info ∧
    inSlotFull (info.keyPtr - ABI.accKeyOffset) info.dataLen.toNat p

/-- Only *accepted* proposal bytes need confinement. Scratch writes disappear at transaction commit. -/
def CalleeContract.Effect (C : CalleeContract) (mem next : Memory) (inv : CpiInvocation) : Prop :=
  C.Post mem next inv ∧ ∀ p, STACK_MEM_HI.toNat ≤ p.toNat → cpiAddrWritable mem next inv p = true →
    ¬ C.DirtyByte mem inv p → next p = mem p

/-- Adapt a proposal contract using the runtime write windows of its forwarded accounts. -/
theorem CalleeContract.of_write_windows {C : CalleeContract} {caller : Pubkey} {handler : VerifyCpiHandler}
    (contract : CpiContract handler (C.Admitted caller) C.Post)
    (cover : ∀ mem next inv, C.Admitted caller mem inv → ∀ info ∈ inv.infos, ∀ p,
      STACK_MEM_HI.toNat ≤ p.toNat → cpiAccountWritable mem next inv info p = true → C.DirtyByte mem inv p) :
    CpiContract handler (C.Admitted caller) C.Effect := by
  intro mem inv next success admitted
  refine ⟨contract _ _ _ success admitted, ?_⟩
  intro p high writable clean
  obtain ⟨info, member, allowed⟩ := List.any_eq_true.mp writable
  exact (clean (cover _ _ _ admitted info member p high allowed)).elim

/-- The two projections interpret the caller and callee's joint persistent state at the transaction boundaries.
The transition proof consumes the wire postcondition independently of any transaction or invariant. -/
structure ChainInterpretation (C : CalleeContract) (α β : Type) where
  before : Chain → α
  after : Chain → β
  input : Memory → CpiInvocation → α
  output : Memory → Memory → CpiInvocation → β
  transition : α → β → Prop
  refine : ∀ mem next inv, C.Post mem next inv → transition (input mem inv) (output mem next inv)

/-- Bind a persistent-state interpretation to a handler and its declared dirty-meta contract. -/
structure CalleeChainLaw (C : CalleeContract) (caller : Pubkey) (handler : VerifyCpiHandler) (α β : Type)
    extends ChainInterpretation C α β where
  contract : CpiContract handler (C.Admitted caller) C.Effect

variable {C : CalleeContract} {caller : Pubkey} {handler : VerifyCpiHandler} {α β : Type}

def CalleeChainLaw.Rel (law : CalleeChainLaw C caller handler α β) (c c' : Chain) : Prop :=
  law.transition (law.before c) (law.after c')

/-- Program proof obligation on the actual marshaled input, entry execution and writable callee writeback. -/
abbrev CalleeContract.EntrySpec (C : CalleeContract) (caller : Pubkey) (entry : SolanaM UInt64) :=
  ∀ mem inv s t, C.Admitted caller mem inv → marshalCpiCalleeState C.programId mem inv = some s →
    ValidSerializedInput s ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen → entry s = .ok 0 t →
    C.Effect mem (commitCpiCalleeWritable mem inv t) inv

/-- Discharge the universal contract of the memory-linked handler from the concrete entry's execution spec. -/
theorem contract_of_entry {entry : SolanaM UInt64} {fallback : VerifyCpiHandler} (spec : C.EntrySpec caller entry) :
    CpiContract (calleeLinkedCpiHandler C.programId entry fallback) (C.Admitted caller) C.Effect := by
  intro mem inv next success admitted
  obtain ⟨s, t, marshaled, run, rfl⟩ :=
    calleeLinkedCpiHandler_callee_ok _ _ _ _ _ _ admitted.1 success
  exact spec mem inv s t admitted marshaled (marshalCpiCalleeState_valid_input marshaled) run

def CalleeChainLaw.ofEntry {entry : SolanaM UInt64} (meaning : ChainInterpretation C α β)
    (spec : C.EntrySpec caller entry) (fallback : VerifyCpiHandler) :
    CalleeChainLaw C caller (calleeLinkedCpiHandler C.programId entry fallback) α β :=
  { meaning with contract := contract_of_entry spec }

/-- A successful admitted invocation of the real entry, including the linked handler's debit check. -/
structure CalleeFaithfulWitness (C : CalleeContract) (caller : Pubkey) (entry : SolanaM UInt64) where
  mem : Memory
  inv : CpiInvocation
  start : SvmState
  finish : SvmState
  admitted : C.Admitted caller mem inv
  privileges : cpiMetasResolveOk mem inv = true
  marshal : marshalCpiCalleeState C.programId mem inv = some start
  run : entry start = .ok 0 finish
  debit : cpiCalleeHasIllegalDebit mem inv finish = false

theorem CalleeFaithfulWitness.exercise {entry : SolanaM UInt64} {fallback : VerifyCpiHandler}
    (w : CalleeFaithfulWitness C caller entry)
    (law : CalleeChainLaw C caller (calleeLinkedCpiHandler C.programId entry fallback) α β) :
    let next := commitCpiCalleeWritable w.mem w.inv w.finish
    calleeLinkedCpiHandler C.programId entry fallback w.mem w.inv = (0, next) ∧
      C.Effect w.mem next w.inv ∧ law.transition (law.input w.mem w.inv) (law.output w.mem next w.inv) := by
  intro next
  have ok := calleeLinkedCpiHandler_callee_succeeds _ _ fallback _ _ _ _ w.admitted.1 w.privileges
    w.marshal w.run w.debit
  have effect := law.contract _ _ _ ok w.admitted
  exact ⟨ok, effect, law.refine _ _ _ effect.1⟩

/-- The caller can compute the request from addresses, stack allocations and parsed accounts in its pre-step. -/
structure SignedInvoke where
  reserve : UInt64
  program : AccountView
  ix : LeanSVM.ByteSlice
  entries : List MetaEntry
  views : List AccountView
  groups : Ptr
  count : Ptr

variable {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {n : Nat}
  {b : TxSlotBundle c ms sg ix caller n}

namespace SignedInvoke

variable (q : SignedInvoke)

abbrev run := invokeSigned q.reserve q.program q.ix q.entries q.views q.groups q.count
abbrev call (s : SvmState) := callArgs (s.stackSp - q.reserve) q.entries q.views q.groups q.count
abbrev Wire (s u : SvmState) := CpiInvokeSpec s u (q.call s) q.program q.ix q.entries q.views

structure Layout (s : SvmState) : Prop where
  aligned : ((q.reserve + 7) &&& 0xfffffffffffffff8) = q.reserve
  fit : 40 + 16 * q.entries.length + 56 * q.views.length ≤ q.reserve.toNat
  room : StackRoom s q.reserve.toNat

/-- Caller-side bindings. The successful syscall supplies the PDA derivation and off-curve check. -/
structure Bindings (C : CalleeContract) (b : TxSlotBundle c ms sg ix caller n) (s : SvmState) : Prop where
  forwarded : ∀ a ∈ q.program :: q.views, ∃ j : Fin n, b.nonDup j = true ∧ a = b.slotPtr j.val ∧
    accKey s a = b.key j ∧ s.readU8 (a + ABI.accIsSignerOffset) = b.sPre.readU8 (a + ABI.accIsSignerOffset) ∧
    s.readU8 (a + ABI.accIsWritableOffset) = b.sPre.readU8 (a + ABI.accIsWritableOffset)
  target : accKey s q.program = C.programId
  sender : s.callerProgramId = pubkeyToBytes caller
  signer : ∃ m, (expectedCpiMetasList q.entries)[C.authorityMeta]? = some m ∧ m.isSigner = true
  authority : ∀ u, q.Wire s u → ∀ info, cpiMetaInfo u.mem ((q.call s).inv u) C.authorityMeta = some info →
    cpiInfoKey u.mem info = C.authority ∧ info.isSigner = false
  pre : ∀ u, q.Wire s u → C.Pre u.mem ((q.call s).inv u)

theorem Bindings.header {q : SignedInvoke} {s a} (site : q.Bindings C b s) (ha : a ∈ q.program :: q.views) :
    AccountHeader a := by
  obtain ⟨j, nd, rfl, _⟩ := site.forwarded _ ha
  have geom := b.slot_info nd
  exact ⟨geom.1, by omega⟩

theorem admitted {q : SignedInvoke} {s u t : SvmState} (site : q.Bindings C b s)
    (layout : q.Layout s) (wire : q.Wire s u) (ok : SignedCpiCallSpec (q.call s) u t) :
    C.Admitted caller u.mem ((q.call s).inv u) := by
  have key := (wire.programKey (site.header List.mem_cons_self) layout.room.2).trans site.target
  obtain ⟨m, idx, signer⟩ := site.signer
  rw [← wire.metas] at idx
  obtain ⟨info, resolved, rights⟩ := resolveMeta ok.privileges idx
  obtain ⟨auth, outer⟩ := site.authority u wire info resolved
  have seeds := (rights.signer signer).resolve_left (by rw [outer]; decide)
  exact ⟨⟨congrArg Pubkey.w0 key, congrArg Pubkey.w1 key, congrArg Pubkey.w2 key, congrArg Pubkey.w3 key⟩,
    wire.caller.trans site.sender, ⟨m, info, idx, resolved, auth, signer, outer, seeds⟩, site.pre u wire⟩

end SignedInvoke

/-- Match a contract's dirty meta to a canonical caller slot by its resolved pointers and serialized length. -/
def SlotBinding (b : TxSlotBundle c ms sg ix caller n) (C : CalleeContract) (dirty : List Nat)
    (mem : Memory) (inv : CpiInvocation) : Prop :=
  ∀ i ∈ C.dirtyMetas, ∀ info, cpiMetaInfo mem inv i = some info →
    ∃ j : Fin n, j.val ∈ dirty ∧ b.nonDup j = true ∧ info.keyPtr = AccountView.keyPtr (b.slotPtr j.val) ∧
      info.dataLen.toNat = (b.acct j).data.size

private theorem dirtySlot {dirty : List Nat} {mem inv p} (slots : SlotBinding b C dirty mem inv)
    (h : C.DirtyByte mem inv p) : b.inDirtySlots dirty p := by
  obtain ⟨i, hi, info, atMeta, region⟩ := h
  obtain ⟨j, hj, nd, key, len⟩ := slots i hi info atMeta
  refine ⟨j, hj, nd, ?_⟩
  simpa only [key, AccountView.keyPtr, UInt64.add_sub_cancel, len] using region

/-- Memory equality for the real syscall writeback, including marshalling above the caller's stack. -/
private theorem calleeFrame {q : SignedInvoke} {s u t : SvmState} {dirty : List Nat}
    (wire : q.Wire s u) (ok : SignedCpiCallSpec (q.call s) u t) (layout : q.Layout s)
    (effect : C.Effect u.mem (proposal (q.call s) u) ((q.call s).inv u))
    (slots : SlotBinding b C dirty u.mem ((q.call s).inv u)) : MemStackOr s t (b.inDirtySlots dirty) := by
  intro p outside
  have above := Nat.le_of_not_gt fun h => outside (Or.inl h)
  have clean := fun h => outside (Or.inr (dirtySlot slots h))
  rw [ok.writeback]
  split
  · next accepted => exact (effect.2 p above accepted clean).trans (wire.above p (Nat.le_trans layout.room.2 above))
  · exact wire.above p (Nat.le_trans layout.room.2 above)

private theorem widenSlots {xs ys : List Nat} (sub : ∀ i ∈ xs, i ∈ ys) {p}
    (h : b.inDirtySlots xs p) : b.inDirtySlots ys p := by
  obtain ⟨j, hj, nd, inside⟩ := h
  exact ⟨j, sub _ hj, nd, inside⟩

/-- All absent writable keys must be charged to the transaction footprint because commit materializes them. -/
abbrev CoversNew (b : TxSlotBundle c ms sg ix caller n) (dirty : List Nat) :=
  ∀ pk, CleanKey b dirty pk → c.accts pk = none → metaIsWritable ms pk = false

structure CommittedAccounts (b : TxSlotBundle c ms sg ix caller n) (dirty : List Nat)
    (s : SvmState) (c' : Chain) : Prop where
  readback : ∀ j : Fin n, TxCommitFrame.WritableSlot b j → c'.accts (b.key j) =
    some (readChainAcctFromSlot s (b.key j) (b.slotPtr j.val) (b.acct j).executable)
  unchanged : ∀ pk, CleanKey b dirty pk → c'.accts pk = c.accts pk

private theorem committedAccounts {dirty : List Nat} {s : SvmState}
    (frame : MemStackOr b.sPre s (b.inDirtySlots dirty)) (covers : CoversNew b dirty) :
    CommittedAccounts b dirty s (commitTx c ms sg s) := by
  refine ⟨fun j hw => commitTx_writable_at_slot c ms sg s hw.2 (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl
    (b.hNonDup j hw.1), ?_⟩
  intro pk clean
  cases wr : metaIsWritable ms pk with
  | false => exact commitTx_readOnly_eq _ _ _ _ wr
  | true => exact b.commitTx_untouched_of_memStackOr rfl frame (fun i nd key => clean i nd key wr) (covers pk clean)

/-- Read one byte even when the callee changed a slot's size. The bound uses the post-state length. -/
theorem CommittedAccounts.byte {dirty : List Nat} {s : SvmState} (reads : CommittedAccounts b dirty s c')
    {j : Fin n} (hw : TxCommitFrame.WritableSlot b j) (off : Nat)
    (fit : off < (s.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat) :
    byteArrayRead (c'.acctOrEmpty (b.key j)).data off = s.mem (b.dataPtr j.val + UInt64.ofNat off) := by
  rw [acctOrEmpty_eq (reads.readback j hw)]
  exact readChainAcctFromSlot_byte _ _ _ _ _ fit

/-- The normal entry point retains its pre-step result for the request builder and the caller's continuation. -/
def callerEntry {γ : Type} (pre : Ptr → SolanaM γ) (request : γ → SignedInvoke) (post : γ → SolanaM Unit) :
    SvmProgram := fun ptr => do
  let a ← pre ptr
  (request a).run
  post a

theorem callerEntry_ok_iff {γ : Type} {pre : Ptr → SolanaM γ} {request : γ → SignedInvoke}
    {post : γ → SolanaM Unit} {ptr : Ptr} {start finish : SvmState} :
    callerEntry pre request post ptr start = .ok () finish ↔
      ∃ a s t, pre ptr start = .ok a s ∧ (request a).run s = .ok () t ∧ post a t = .ok () finish := by
  constructor
  · intro run
    obtain ⟨a, s, first, rest⟩ := (bind_ok_iff ..).mp run
    obtain ⟨⟨⟩, t, middle, last⟩ := (bind_ok_iff ..).mp rest
    exact ⟨a, s, t, first, middle, last⟩
  · rintro ⟨a, s, t, first, middle, last⟩
    exact (bind_ok_iff ..).mpr ⟨a, s, first, (bind_ok_iff ..).mpr ⟨(), t, middle, last⟩⟩

structure ComposedTxStep (b : TxSlotBundle c ms sg ix caller n) (handler : VerifyCpiHandler) (entry : SvmProgram)
    (dirty : List Nat) (budget : Nat) (finish : SvmState) (c' : Chain) (Rel : Chain → Chain → Prop)
    (JointInv : Chain → Prop) : Prop where
  run : entry ACC_MEM_LO (b.sPreCpi handler) = .ok () finish
  executed : executeChainTxnWithCpi c caller entry ms sg ix handler = c'
  committed : c' = commitTx c ms sg finish
  frame : StepFrame (b.inDirtySlots dirty) budget (b.sPreCpi handler) finish
  accounts : CommittedAccounts b dirty finish c'
  relation : Rel c c'
  invariant : JointInv c → JointInv c'

theorem ComposedTxStep.memStackOr {entry dirty budget finish Rel JointInv}
    (step : ComposedTxStep b handler entry dirty budget finish c' Rel JointInv) :
    MemStackOr (b.sPreCpi handler) finish (b.inDirtySlots dirty) :=
  step.frame.to_memStackOr (Nat.le_refl _)

/-- Reuse engine #8's canonical environment with the selected external handler installed at entry. -/
abbrev ComposedTxStep.wire {entry dirty budget finish Rel JointInv}
    (step : ComposedTxStep b handler entry dirty budget finish c' Rel JointInv) :
    ChainWireEnv c caller (fun ptr s => entry ptr { s with cpiHandler := handler }) ms sg ix n c' :=
  ⟨b, finish, step.run, step.committed⟩

theorem ComposedTxStep.executeDefault {entry dirty budget finish Rel JointInv}
    (step : ComposedTxStep b defaultCpiHandler entry dirty budget finish c' Rel JointInv) :
    executeChainTxn c caller entry ms sg ix = c' :=
  (executeChainTxnWithCpi_default ..).symm.trans step.executed

/-- Peel the signed call, combine the three memory frames, and read both programs' accounts at the one outer commit.
The two representation equations connect program-specific observations to the wire and the final readbacks. -/
theorem compose_caller_callee_step {γ : Type} {pre : Ptr → SolanaM γ} {request : γ → SignedInvoke}
    {post : γ → SolanaM Unit} {a : γ} {s t finish : SvmState} {d₁ d₂ d₃ : List Nat} {k₁ k₃ : Nat}
    {JointInv : Chain → Prop} (law : CalleeChainLaw C caller handler α β)
    (preRun : pre ACC_MEM_LO (b.sPreCpi handler) = .ok a s)
    (invoke : (request a).run s = .ok () t) (postRun : post a t = .ok () finish)
    (preFrame : StepFrame (b.inDirtySlots d₁) k₁ (b.sPreCpi handler) s)
    (postFrame : StepFrame (b.inDirtySlots d₃) k₃ t finish)
    (installed : s.cpiHandler = handler) (layout : (request a).Layout s)
    (site : (request a).Bindings C b s)
    (slots : ∀ u, (request a).Wire s u → SlotBinding b C d₂ u.mem (((request a).call s).inv u))
    (covers : CoversNew b (d₁ ++ d₂ ++ d₃))
    (input : ∀ u, (request a).Wire s u → law.before c = law.input u.mem (((request a).call s).inv u))
    (output : ∀ u, (request a).Wire s u → SignedCpiCallSpec ((request a).call s) u t →
      C.Post u.mem (proposal ((request a).call s) u) (((request a).call s).inv u) →
      CommittedAccounts b (d₁ ++ d₂ ++ d₃) finish (commitTx c ms sg finish) →
      law.after (commitTx c ms sg finish) =
        law.output u.mem (proposal ((request a).call s) u) (((request a).call s).inv u))
    (stable : ∀ y, law.Rel c y → CommittedAccounts b (d₁ ++ d₂ ++ d₃) finish y → JointInv c → JointInv y) :
    ComposedTxStep b handler (callerEntry pre request post) (d₁ ++ d₂ ++ d₃)
      (k₁ + (request a).reserve.toNat + k₃) finish (commitTx c ms sg finish) law.Rel JointInv := by
  have headers := fun a ha => site.header (List.mem_cons_of_mem _ (a := a) ha)
  obtain ⟨u, _, wire, ok, raw⟩ := invokeSigned_spec layout.aligned layout.fit layout.room headers invoke
  have admitted := SignedInvoke.admitted site layout wire ok
  have effect := wire.lift ok (installed ▸ law.contract) admitted
  have middle := calleeFrame wire ok layout effect (slots u wire)
  have hi : (b.sPreCpi handler).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have mem := (((preFrame.to_memStackOr hi).trans middle).trans
    (postFrame.to_memStackOr (Nat.le_trans raw.spLe layout.room.2))).weaken (fun p h => by
      rcases h with (h | h) | h
      · exact widenSlots (ys := d₁ ++ d₂ ++ d₃) (fun i hi => by simp [hi]) h
      · exact widenSlots (ys := d₁ ++ d₂ ++ d₃) (fun i hi => by simp [hi]) h
      · exact widenSlots (ys := d₁ ++ d₂ ++ d₃) (fun i hi => by simp [hi]) h)
  have reads := committedAccounts (b := b) mem covers
  have rel : law.Rel c (commitTx c ms sg finish) := by
    unfold CalleeChainLaw.Rel
    rw [input u wire, output u wire ok effect.1 reads]
    exact law.refine _ _ _ effect.1
  have run : callerEntry pre request post ACC_MEM_LO (b.sPreCpi handler) = .ok () finish :=
    callerEntry_ok_iff.mpr ⟨a, s, t, preRun, invoke, postRun⟩
  change callerEntry pre request post ACC_MEM_LO (serializeTxWithCpi c ms sg ix caller handler) = _ at run
  exact ⟨run, by simp only [executeChainTxnWithCpi, run], rfl,
    ⟨mem, (preFrame.stack.trans raw.stack).trans postFrame.stack,
      postFrame.slotEq.trans (raw.slotEq.trans preFrame.slotEq)⟩, reads, rel, stable _ rel reads⟩

/-- The two indexed families may describe arbitrarily many direct programs and caller/callee pairs. -/
inductive MultiProgTrace {ι κ : Type} (direct : ι → Chain → Chain → Prop) (via : κ → Chain → Chain → Prop) :
    Chain → Chain → Prop where
  | refl (c : Chain) : MultiProgTrace direct via c c
  | directCalleeStep {c x y : Chain} {i : ι} :
      MultiProgTrace direct via c x → direct i x y → MultiProgTrace direct via c y
  | callerViaCpiStep {c x y : Chain} {i : κ} :
      MultiProgTrace direct via c x → via i x y → MultiProgTrace direct via c y
  | advanceSlot {c x : Chain} {slot : UInt64} : MultiProgTrace direct via c x → x.slot ≤ slot →
      MultiProgTrace direct via c (ConstructiveChainAuto.advanceSlot x slot)

theorem MultiProgTrace.preserves {ι κ : Type} {direct : ι → Chain → Chain → Prop} {via : κ → Chain → Chain → Prop}
    {JointInv : Chain → Prop} (trace : MultiProgTrace direct via c c')
    (directLaw : ∀ i x y, direct i x y → JointInv x → JointInv y)
    (viaLaw : ∀ i x y, via i x y → JointInv x → JointInv y)
    (tick : ∀ x slot, x.slot ≤ slot → JointInv x → JointInv (ConstructiveChainAuto.advanceSlot x slot)) :
    JointInv c → JointInv c' := by
  induction trace with
  | refl => exact id
  | directCalleeStep _ h ih => exact fun start => directLaw _ _ _ h (ih start)
  | callerViaCpiStep _ h ih => exact fun start => viaLaw _ _ _ h (ih start)
  | advanceSlot _ h ih => exact fun start => tick _ _ h (ih start)

/-- Project interleaved executions to an abstract protocol trace. Each simulation can use the running invariant. -/
theorem MultiProgTrace.refines {ι κ σ : Type} {direct : ι → Chain → Chain → Prop} {via : κ → Chain → Chain → Prop}
    {Inv : Chain → Prop} {observe : Chain → σ} {R : σ → σ → Prop} (trace : MultiProgTrace direct via c c')
    (refl : ∀ a, R a a) (trans : ∀ {a b d}, R a b → R b d → R a d)
    (directLaw : ∀ i x y, direct i x y → Inv x → Inv y ∧ R (observe x) (observe y))
    (viaLaw : ∀ i x y, via i x y → Inv x → Inv y ∧ R (observe x) (observe y))
    (tick : ∀ x slot, x.slot ≤ slot → Inv x → let y := ConstructiveChainAuto.advanceSlot x slot
      Inv y ∧ R (observe x) (observe y)) (start : Inv c) : Inv c' ∧ R (observe c) (observe c') := by
  apply trace.preserves (JointInv := fun y => Inv y ∧ R (observe c) (observe y)) _ _ _ ⟨start, refl _⟩
  · intro i x y step prev
    have h := directLaw i x y step prev.1
    exact ⟨h.1, trans prev.2 h.2⟩
  · intro i x y step prev
    have h := viaLaw i x y step prev.1
    exact ⟨h.1, trans prev.2 h.2⟩
  · intro x slot le prev
    have h := tick x slot le prev.1
    exact ⟨h.1, trans prev.2 h.2⟩

namespace Benchmark

/-- A permissionless direct crank advances a level. Publishing a requested level requires the signed market PDA. -/
private def marketEntry (ptr : Ptr) : SolanaM Unit := do
  let (market, ix, _) ← Input.parse1 ptr
  requireWritable market
  let level ← loadU8 market.dataPtr
  if ix.len == 0 then
    SolanaM.require (level < 255) 1
    storeU8 market.dataPtr 0 (level + 1)
  else
    requireSigner market
    let next ← loadU8 ix.ptr
    SolanaM.require (level ≤ next) 2
    storeU8 market.dataPtr 0 next

private structure Publish where
  journal : AccountView
  market : AccountView
  program : AccountView
  payload : Ptr
  group : Ptr
  value : UInt8

private def prepare (ptr : Ptr) : SolanaM Publish := do
  let (journal, market, program, ix, _) ← Input.parse3 ptr
  SolanaM.require (ix.len == 2) 3
  let group ← CPI.writePdaSigner1 (← stackAlloc 32) (ix.ptr + 1) 1
  return ⟨journal, market, program, ix.ptr, group, ← loadU8 ix.ptr⟩

private def publish (p : Publish) : SignedInvoke :=
  ⟨168, p.program, ⟨p.payload, 1⟩, [(p.market, 1, 1)], [p.journal, p.market], p.group, 1⟩

private def acknowledge (p : Publish) := storeU8 p.journal.dataPtr 0 p.value

private def level (c : Chain) (key : Pubkey) := byteArrayRead (c.acctOrEmpty key).data 0

/-- One checked input byte, one resolved writable market, and one possibly padded caller info list. -/
private structure MarketLayout (mem : Memory) (inv : CpiInvocation) (info : CpiAccountInfo) : Prop where
  payload : inv.dataLen = 1
  resolved : resolveCpiInfos mem inv = some [info]
  market : cpiMetaInfo mem inv 0 = some info
  writable : cpiMetaAllowsWrite mem inv info = true
  owned : memEq32 mem info.ownerPtr inv.progKeyPtr = true
  fit : 0 < info.dataLen.toNat
  endPtr : info.dataPtr.toNat + info.dataLen.toNat ≤ 2 ^ 64
  separate : ¬ inSpan info.lamportsPtr 8 info.dataPtr
  canonical : ∀ other ∈ inv.infos, cpiMetaAllowsWrite mem inv other = true → other = info
  spans : ∀ p, inSpanNat info.dataPtr info.dataLen.toNat p ∨ inSpan info.lamportsPtr 8 p →
    inSlotFull (info.keyPtr - ABI.accKeyOffset) info.dataLen.toNat p

private def marketByte (mem next : Memory) (inv : CpiInvocation) :=
  ((cpiMetaInfo mem inv 0).map (fun info => next info.dataPtr)).getD 0

private def marketContract (core authority : Pubkey) : CalleeContract where
  programId := core
  authority := authority
  authorityMeta := 0
  dirtyMetas := [0]
  Pre mem inv := ∃ info, cpiMetaInfo mem inv 0 = some info ∧ MarketLayout mem inv info
  Post mem next inv := mem inv.dataPtr = marketByte mem next inv

private theorem marketPublished {core : Pubkey} {mem inv s t}
    (marshal : marshalCpiCalleeState core mem inv = some s) (len : inv.dataLen = 1)
    (run : marketEntry ACC_MEM_LO s = .ok () t) :
    t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 0)) = mem inv.dataPtr := by
  unfold marketEntry at run
  obtain ⟨⟨a, ix, pid⟩, _, parsed, body⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, _, rfl, rfl, rfl⟩ := (marshalCpiCalleeState_valid_input marshal).parse1_ok parsed
  obtain ⟨⟨⟩, _, wr, loadLevel⟩ := (bind_ok_iff ..).mp body
  obtain ⟨_, rfl⟩ := (requireWritable_ok_iff ..).mp wr
  obtain ⟨_, _, load, branch⟩ := (bind_ok_iff ..).mp loadLevel
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp load
  simp only [len] at branch
  obtain ⟨⟨⟩, _, sig, loadValue⟩ := (bind_ok_iff ..).mp branch
  obtain ⟨_, rfl⟩ := (requireSigner_ok_iff ..).mp sig
  obtain ⟨_, _, readValue, checkValue⟩ := (bind_ok_iff ..).mp loadValue
  obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp readValue
  obtain ⟨⟨⟩, _, guard, store⟩ := (bind_ok_iff ..).mp checkValue
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp guard
  obtain rfl := (storeU8_ok_iff ..).mp store
  simp only [UInt64.add_zero]
  rw [mem_writeU8_same]
  simpa only [SvmState.readU8, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using
    marshalCpiCalleeState_ix_byte (off := 0) marshal (by rw [len]; decide)

private abbrev linkedMarket (core : Pubkey) := calleeLinkedCpiHandler core (calleeEntryOfProgram marketEntry)
  defaultCpiHandler

private theorem marketFaithful (core authority caller : Pubkey) :
    let C := marketContract core authority
    CpiContract (linkedMarket core) (C.Admitted caller) C.Effect := by
  intro C
  apply contract_of_entry (C := C) (entry := calleeEntryOfProgram marketEntry) (fallback := defaultCpiHandler)
  intro mem inv s t admitted marshal _ run
  obtain ⟨info, idx, layout⟩ := admitted.2.2.2
  have res := layout.resolved
  have nd : ((cpiCalleeAccSpecs mem inv)[0]?
      |>.map SerializedAccSpec.isDup) = some false := by
    simp [cpiCalleeAccSpecs, res, cpiCalleeAccSpecsOf, cpiCalleeAccSpecsAux, findKeyIdx, cpiCalleeAccSpec]
  have pos : 0 < (cpiCalleeAccSpecs mem inv).length := by rw [cpiCalleeAccSpecs_length res]; simp
  have byte := commitCpiCalleeWritable_data_byte mem inv t res (i := 0) (by simp) 0
    (by simpa [List.getElem?_eq_getElem pos] using nd)
    layout.writable layout.owned layout.endPtr layout.fit (by simpa using layout.separate)
    (by intro j hj hlt; simp at hj; omega)
  constructor
  · change mem inv.dataPtr = marketByte mem (commitCpiCalleeWritable mem inv t) inv
    simp only [marketByte, idx, Option.map_some, Option.getD_some]
    exact ((by simpa using byte : commitCpiCalleeWritable mem inv t info.dataPtr = _).trans
      (marketPublished marshal layout.payload ((calleeEntryOfProgram_ok0_iff ..).mp run))).symm
  · intro p _ _ clean
    have outside (j : CpiAccountInfo) (hj : j ∈ inv.infos) (hw : cpiMetaAllowsWrite mem inv j = true) :
        ¬ (inSpanNat j.dataPtr j.dataLen.toNat p ∨ inSpan j.lamportsPtr 8 p) := by
      cases layout.canonical j hj hw
      exact fun h => clean ⟨0, List.mem_cons_self, info, idx, layout.spans _ h⟩
    exact commitCpiCalleeWritable_preserves_outside _ _ _ _ (fun j hj hw _ hx => outside j hj hw (.inl hx))
      (fun j hj hw hx => outside j hj hw (.inr hx))

private def publishLaw (core authority caller journal market : Pubkey) :
    CalleeChainLaw (marketContract core authority) caller (linkedMarket core) Unit (UInt8 × UInt8) where
  contract := marketFaithful core authority caller
  before _ := ()
  after c := (level c journal, level c market)
  input _ _ := ()
  output mem next inv := (mem inv.dataPtr, marketByte mem next inv)
  transition _ pair := pair.1 = pair.2
  refine _ _ _ eq := eq

private abbrev routerEntry := callerEntry prepare publish acknowledge

private abbrev Direct (core market : Pubkey) (_ : Unit) (x y : Chain) : Prop :=
  executeChainTxn x core marketEntry [⟨market, true⟩] [] .empty = y

private abbrev Via (core router : Pubkey) (metas : List TxAccMeta) (signers : List Pubkey) (data : ByteArray)
    (_ : Unit) (x y : Chain) : Prop :=
  executeChainTxnWithCpi x router routerEntry metas signers data (linkedMarket core) = y

/-- Read the accepted proposal through the syscall filter, a disjoint caller write, and both account lookups. -/
private theorem publishedPair {p : Publish} {s u t finish : SvmState} {j m : Fin n} {dirty : List Nat}
    (ok : SignedCpiCallSpec ((publish p).call s) u t) (ptr : CpiAccountInfo)
    (resolved : cpiMetaInfo u.mem (((publish p).call s).inv u) 0 = some ptr)
    (addr : ptr.dataPtr = b.dataPtr m.val) (journal : p.journal = b.slotPtr j.val)
    (accepted : writableByte ((publish p).call s) u ptr.dataPtr)
    (value : p.value = u.mem (((publish p).call s).inv u).dataPtr)
    (post : acknowledge p t = .ok () finish) (apart : b.dataPtr m.val ≠ b.dataPtr j.val)
    (jw : TxCommitFrame.WritableSlot b j) (mw : TxCommitFrame.WritableSlot b m)
    (sizes : ∀ i ∈ [j, m], 0 < (finish.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat)
    (reads : CommittedAccounts b dirty finish c') :
    (level c' (b.key j), level c' (b.key m)) =
      (u.mem (((publish p).call s).inv u).dataPtr, marketByte u.mem (proposal ((publish p).call s) u)
        (((publish p).call s).inv u)) := by
  have jByte := reads.byte jw 0 (sizes j (by simp))
  have mByte := reads.byte mw 0 (sizes m (by simp))
  simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at jByte mByte
  have store := (storeU8_ok_iff ..).mp post
  rw [journal, UInt64.add_zero] at store
  cases store
  have writeback := ok.writeback ptr.dataPtr
  unfold writableByte at accepted
  simp only [accepted, ↓reduceIte] at writeback
  refine Prod.ext (jByte.trans ((mem_writeU8_same ..).trans value)) ?_
  simp only [marketByte, resolved, Option.map_some, Option.getD_some]
  exact mByte.trans ((mem_writeU8_ne _ _ _ _ apart).trans (addr ▸ writeback))

open Lean Elab Command in
local elab "measure_chain_step " decl:command : command => do
  let start ← IO.getNumHeartbeats
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand decl)
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 2500000 then throwError "signed commit and interleaved trace exceeded 2,500 heartbeats ({used}/1000)"
  logInfo m!"signed commit and interleaved trace used {used} raw heartbeats ({used / 1000} heartbeats)"

measure_chain_step
private theorem publishAfterCrank {genesis : Chain} {core : Pubkey} {p : Publish} {s t finish : SvmState}
    {j m : Fin n} (crank : Direct core (b.key m) () genesis c)
    (pre : prepare ACC_MEM_LO (b.sPreCpi (linkedMarket core)) = .ok p s)
    (invoke : (publish p).run s = .ok () t) (post : acknowledge p t = .ok () finish)
    (prepFrame : StepFrame (b.inDirtySlots []) 32 (b.sPreCpi (linkedMarket core)) s)
    (installed : s.cpiHandler = linkedMarket core) (layout : (publish p).Layout s)
    (site : (publish p).Bindings (marketContract core (b.key m)) b s)
    (jw : TxCommitFrame.WritableSlot b j) (mw : TxCommitFrame.WritableSlot b m)
    (journal : p.journal = b.slotPtr j.val) (apart : b.dataPtr m.val ≠ b.dataPtr j.val)
    (size : 1 ≤ (b.acct j).data.size)
    (sizes : ∀ i ∈ [j, m], 0 < (finish.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat)
    (covers : CoversNew b [m.val, j.val])
    (binding : ∀ u, (publish p).Wire s u → SlotBinding b (marketContract core (b.key m)) [m.val]
      u.mem (((publish p).call s).inv u))
    (payload : ∀ u, (publish p).Wire s u → p.value = u.mem (((publish p).call s).inv u).dataPtr)
    (market : ∀ u, (publish p).Wire s u → ∃ info, cpiMetaInfo u.mem (((publish p).call s).inv u) 0 = some info ∧
      info.dataPtr = b.dataPtr m.val ∧ writableByte ((publish p).call s) u info.dataPtr) :
    let final := commitTx c ms sg finish
    MultiProgTrace (Direct core (b.key m)) (Via core caller ms sg ix) genesis final ∧
      level final (b.key j) ≤ level final (b.key m) ∧
      (∀ key, CleanKey b [m.val, j.val] key → final.accts key = c.accts key) := by
  let law := publishLaw core (b.key m) caller (b.key j) (b.key m)
  let Inv := fun x => level x (b.key j) ≤ level x (b.key m)
  have endFrame := StepFrame.of_storeU8 post
  rw [journal, UInt64.add_zero] at endFrame
  have frame : StepFrame (b.inDirtySlots [j.val]) 0 t finish :=
    endFrame.weaken fun x h => b.inDirtyDataSlots_sub_inDirtySlots
      (inDirtyDataSlots_of_wspan b List.mem_cons_self jw.1 size x h)
  have step := compose_caller_callee_step (request := publish) (post := acknowledge) (JointInv := Inv)
    law pre invoke post prepFrame frame installed layout site binding covers (fun _ _ => rfl)
    (fun u wire ok _ reads => by
      obtain ⟨info, idx, addr, accepted⟩ := market u wire
      exact publishedPair ok info idx addr journal accepted (payload u wire) post apart jw mw sizes reads)
    (fun _ eq _ _ => UInt8.le_of_eq eq)
  exact ⟨.callerViaCpiStep (i := ()) (.directCalleeStep (.refl _) crank) step.executed,
    UInt8.le_of_eq step.relation, step.accounts.unchanged⟩

/-- Cache finite demonstration lookups before feeding a functional account database back into serialization. -/
private def cacheAccount (c : Chain) (key : Pubkey) : Chain :=
  let account := c.accts key
  { c with
    accts := fun k => if k = key then account else c.accts k
    keysConsistent := by
      intro k a found
      split at found
      · next eq => exact (c.keysConsistent _ _ found).trans eq.symm
      · exact c.keysConsistent _ _ found }

/-- Execute a CPI publish followed by a direct crank, then check atomic rollback with an invalid signature. -/
private def exerciseChain : Bool := Id.run do
  let router : Pubkey := ⟨0x55, 0, 0, 0⟩
  let core : Pubkey := ⟨99, 0, 0, 0⟩
  let journal : Pubkey := ⟨42, 0, 0, 0⟩
  let market := bytesToPubkey (pdaDerive [2] (pubkeyToBytes router))
  let genesis : Chain := {
    accts := fun k => if k == journal then some ⟨k, router, 10, ⟨#[3]⟩, false⟩
      else if k == market then some ⟨k, core, 20, ⟨#[4]⟩, false⟩
      else if k == core then some ⟨k, Pubkey.zero, 1, .empty, true⟩ else none
    keysConsistent := by
      intro k a h
      split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · split at h <;> cases h <;> rfl }
  let ms := [⟨journal, true⟩, ⟨market, true⟩, ⟨core, false⟩]
  let linked := calleeLinkedCpiHandler core (calleeEntryOfProgram marketEntry) defaultCpiHandler
  let routerEntry := callerEntry prepare publish acknowledge
  let paired := executeChainTxnWithCpi genesis router routerEntry ms [] ⟨#[7, 2]⟩ linked
  let paired := cacheAccount (cacheAccount (cacheAccount paired journal) market) core
  let cranked := executeChainTxn paired core marketEntry [⟨market, true⟩] [] .empty
  let rejected := executeChainTxnWithCpi genesis router routerEntry ms [] ⟨#[9, 3]⟩ linked
  return level paired journal == 7 && level paired market == 7 &&
    (paired.acctOrEmpty journal).owner == router && (paired.acctOrEmpty market).owner == core &&
    level cranked journal == 7 && level cranked market == 8 && (cranked.acctOrEmpty core).executable &&
    level rejected journal == 3 && level rejected market == 4

#guard exerciseChain

end Benchmark

end LeanSVM.Verify.CpiChainStepAuto

open Lean Elab Command LeanSVM.Verify in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.CpiChainStepAuto.")

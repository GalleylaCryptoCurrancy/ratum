import LeanSVM.Verify.ConstructiveAuto

/-!
# Transaction hypotheses

`TxEnv` packages a serialized pre-state, its validity, distinct meta keys and a stack
budget. `AgaveTxEnv` adds the Agave bounds needed for slot geometry and commit readback.
The transaction data and the stack budget are indices, so conversion preserves their identity.
-/

namespace LeanSVM.Verify

open LeanSVM MathSpecs

/-- The explicit hypotheses of a serialized transaction proof. The default models a top-level call. -/
structure TxEnv (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPre : SvmState) (k : Nat)
    (cpi : VerifyCpiHandler := defaultCpiHandler) : Prop where
  hSer : sPre = serializeTxWithCpi c metas signers ix progId cpi
  hValid : ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size)
  hNodup : (metas.map TxAccMeta.key).Nodup
  hStack : StackRoom sPre k

/-- The same hypotheses plus the exact Agave serialization bounds used by the commit lemmas. -/
structure AgaveTxEnv (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (sPre : SvmState) (k : Nat)
    (cpi : VerifyCpiHandler := defaultCpiHandler) : Prop
    extends TxEnv c metas signers ix progId sPre k cpi where
  hBounds : AgaveTxBounds c metas signers ix

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {progId : Pubkey} {sPre : SvmState} {k : Nat} {cpi : VerifyCpiHandler}

namespace TxEnv

variable (env : TxEnv c metas signers ix progId sPre k cpi)

theorem iff_hypotheses : TxEnv c metas signers ix progId sPre k cpi ↔
    sPre = serializeTxWithCpi c metas signers ix progId cpi ∧
    ValidSerializedInput sPre ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size) ∧
    (metas.map TxAccMeta.key).Nodup ∧ StackRoom sPre k :=
  ⟨fun e => ⟨e.hSer, e.hValid, e.hNodup, e.hStack⟩, fun ⟨hs, hv, hn, hk⟩ => ⟨hs, hv, hn, hk⟩⟩

abbrev slotPtr (_env : TxEnv c metas signers ix progId sPre k cpi) (i : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs c metas signers) i

abbrev dataPtr (i : Nat) : Ptr := AccountView.dataPtr (env.slotPtr i)
abbrev keyPtr (i : Nat) : Ptr := AccountView.keyPtr (env.slotPtr i)
abbrev ownerPtr (i : Nat) : Ptr := AccountView.ownerPtr (env.slotPtr i)

abbrev isSigner (i : Nat) : Bool := sPre.readU8 (env.slotPtr i + ABI.accIsSignerOffset) != 0
abbrev isWritable (i : Nat) : Bool := sPre.readU8 (env.slotPtr i + ABI.accIsWritableOffset) != 0
abbrev dataLen (i : Nat) : UInt64 := sPre.readU64 (env.slotPtr i + ABI.accDataLenOffset)

abbrev ixSlice (_env : TxEnv c metas signers ix progId sPre k cpi) : ByteSlice :=
  ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8, UInt64.ofNat ix.size⟩

abbrev progIdPtr : Ptr := env.ixSlice.ptr + env.ixSlice.len

theorem disjoint_slots {i j : Fin metas.length} (hne : i ≠ j) :
    let specs := txAccSpecs c metas signers
    let hi : i.val < specs.length := by simpa only [specs, txAccSpecs_length] using i.isLt
    let hj : j.val < specs.length := by simpa only [specs, txAccSpecs_length] using j.isLt
    spansDisjoint (env.slotPtr i.val) (specs[i.val]'hi).stride (env.slotPtr j.val) (specs[j.val]'hj).stride := by
  exact env.hValid.slots_disjoint (by simpa only [txAccSpecs_length] using i.isLt)
    (by simpa only [txAccSpecs_length] using j.isLt) (fun h => hne (Fin.ext h))

theorem parseIxOnly :
    Input.parseIxOnly ACC_MEM_LO sPre =
      .ok (UInt64.ofNat metas.length, env.slotPtr 0, env.ixSlice, env.progIdPtr) sPre := by
  simpa only [txAccSpecs_length] using env.hValid.parseIxOnly_valid

theorem nextCursor {i : Nat} (hi : i < metas.length) :
    AccountView.nextCursor (env.slotPtr i) sPre = .ok (env.slotPtr (i + 1)) sPre :=
  env.hValid.nextCursor_at (by simpa only [txAccSpecs_length] using hi)

theorem nonDup {i : Nat} (hi : i < metas.length) :
    sPre.mem (env.slotPtr i) = ABI.nonDupMarker := by
  have hi' : i < (txAccSpecs c metas signers).length := by simpa only [txAccSpecs_length]
  have valid := env.hValid.slotsValid i hi'
  have nd := ChainLiveness.txAccSpecs_all_nonDup_of_nodup c metas signers env.hNodup i hi
  unfold ValidAccSlot at valid
  rw [nd, ite_eq_right (by decide)] at valid
  exact valid.1

/-- Forward parsing at an abstract pre-state. Pass `env.fwd_parseIxOnly` to `svm_fwd_run using`. -/
theorem fwd_parseIxOnly :
    TxForward.TxExecState (fun _ => False) (Input.parseIxOnly ACC_MEM_LO) sPre
      (UInt64.ofNat metas.length, env.slotPtr 0, env.ixSlice, env.progIdPtr) sPre :=
  TxForward.fwd_of_eq env.parseIxOnly

/-- Register the canonical parser without requiring the caller to construct a slot bundle. -/
@[svm_fwd_rule]
theorem fwd_parse_serialized
    (valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId cpi)
      ACC_MEM_LO (txAccSpecs c metas signers) (UInt64.ofNat ix.size)) :
    let s := serializeTxWithCpi c metas signers ix progId cpi
    let specs := txAccSpecs c metas signers
    let ptr := afterAccsPtr ACC_MEM_LO specs + 8
    let len := UInt64.ofNat ix.size
    TxForward.TxExecState (fun _ => False) (Input.parseIxOnly ACC_MEM_LO) s
      (UInt64.ofNat metas.length, accPtr ACC_MEM_LO specs 0, ⟨ptr, len⟩, ptr + len) s := by
  apply TxForward.fwd_of_eq
  simpa only [txAccSpecs_length] using valid.parseIxOnly_valid

/-- Symbolic execution for the length-check helper used by the forward engine. -/
@[svm_symexec_rule]
theorem step_requireDataLen {s t : SvmState} {α : Type} {r : α}
    {a : AccountView} {len err : UInt64} {f : Unit → SolanaM α}
    (run : (ConstructiveAuto.requireDataLen a len err >>= f) s = .ok r t) :
    s.readU64 (a + ABI.accDataLenOffset) = len ∧ f () s = .ok r t := by
  obtain ⟨u, v, check, tail⟩ := (bind_ok_iff ..).mp run
  cases u
  obtain ⟨n, w, read, check⟩ := (bind_ok_iff ..).mp check
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp read
  obtain ⟨eq, rfl⟩ := (require_ok_iff ..).mp check
  exact ⟨beq_iff_eq.mp eq, tail⟩

end TxEnv

namespace AgaveTxEnv

open TxCommitFrame

variable (env : AgaveTxEnv c metas signers ix progId sPre k cpi)

theorem iff_hypotheses : AgaveTxEnv c metas signers ix progId sPre k cpi ↔
    TxEnv c metas signers ix progId sPre k cpi ∧ AgaveTxBounds c metas signers ix :=
  ⟨fun e => ⟨e.toTxEnv, e.hBounds⟩, fun ⟨e, bounds⟩ => ⟨e, bounds⟩⟩

/-- Construct an environment using Agave bounds to discharge the serialization validity proof. -/
theorem ofBounds (ser : sPre = serializeTxWithCpi c metas signers ix progId cpi)
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (stack : StackRoom sPre k) : AgaveTxEnv c metas signers ix progId sPre k cpi :=
  ⟨⟨ser, ser ▸ serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId cpi bounds, nodup, stack⟩,
    bounds⟩

def slots : TxSlotBundle c metas signers ix progId metas.length :=
  AgaveConstructiveStep.ofBounds env.hBounds env.hNodup

abbrev slotPtr (i : Nat) : Ptr := env.toTxEnv.slotPtr i
abbrev dataPtr (i : Nat) : Ptr := env.toTxEnv.dataPtr i
abbrev keyPtr (i : Nat) : Ptr := env.toTxEnv.keyPtr i
abbrev ownerPtr (i : Nat) : Ptr := env.toTxEnv.ownerPtr i
abbrev isSigner (i : Nat) : Bool := env.toTxEnv.isSigner i
abbrev isWritable (i : Nat) : Bool := env.toTxEnv.isWritable i
abbrev dataLen (i : Nat) : UInt64 := env.toTxEnv.dataLen i
abbrev key (i : Fin metas.length) : Pubkey := env.slots.key i
abbrev acct (i : Fin metas.length) : ChainAcct := env.slots.acct i

theorem disjoint_slots {i j : Fin metas.length} (ne : i ≠ j) : SlotDisjoint env.slots i j :=
  slotDisjoint ne rfl rfl

theorem preMem : sPre.mem = env.slots.sPre.mem := by
  have same := congrArg SvmState.mem env.hSer
  exact same

theorem writable_of_check {i : Fin metas.length} (h : env.isWritable i.val = true) :
    metaIsWritable metas (env.key i) = true := by
  apply ((env.slots.slot_info (i := i) rfl).2.2.2.2.2.2.2.2.1).mp
  change (sPre.mem (env.slotPtr i.val + ABI.accIsWritableOffset) != 0) = true at h
  exact (congrFun env.preMem (env.slotPtr i.val + ABI.accIsWritableOffset)) ▸ bne_iff_ne.mp h

/-- Read the exact committed account, including lengths and owners that a CPI may have changed. -/
theorem commit_writable (i : Fin metas.length) (t : SvmState) (writable : metaIsWritable metas (env.key i) = true) :
    (commitTx c metas signers t).accts (env.key i) =
      some (readChainAcctFromSlot t (env.key i) (env.slotPtr i.val) (env.acct i).executable) :=
  commitTx_writable_at_slot c metas signers t writable i.isLt rfl (env.slots.hNonDup i rfl)

/-- Use the existing data-only commit theorem for a caller-specified dirty set. -/
theorem commit_frame {t : SvmState} {dirty : List (Fin metas.length)}
    (frame : MemStackOr sPre t (dirtyData env.slots dirty))
    (writable : ∀ i ∈ dirty, WritableSlot env.slots i)
    (coverage : CoversAbsentWritable env.slots dirty) :
    DataFrame env.slots dirty t :=
  of_memStackOr env.preMem frame writable coverage

theorem commit_modified {t : SvmState} {dirty : List (Fin metas.length)} {i : Fin metas.length}
    (commit : DataFrame env.slots dirty t) (mem : i ∈ dirty) : SlotReadback env.slots t i :=
  commit.readback i mem

theorem commit_unmodified {t : SvmState} {dirty : List (Fin metas.length)} {key : Pubkey}
    (commit : DataFrame env.slots dirty t) (clean : key ∉ dirtyKeys env.slots dirty) :
    (commitTx c metas signers t).accts key = c.accts key :=
  commit.unchanged key clean

theorem target_step (env : AgaveTxEnv c metas signers ix progId sPre k)
    {p : SvmProgram} {curve : IsOffCurvePda} {pda allowed inbound : Pubkey → Prop} {guard : ByteArray → Prop}
    {t : SvmState} (signed : ∀ key ∈ signers, allowed key ∧ ¬ curve key)
    (run : p ACC_MEM_LO sPre = .ok () t) :
    ProgramAgaveStep progId p curve pda allowed inbound guard c (commitTx c metas signers t) signers :=
  AgaveConstructiveStep.target_of_ok env.slots signed (env.hSer ▸ run)

end AgaveTxEnv

/-- Bring bundled hypotheses into scope for the existing closers and execution engines. -/
macro "svm_tx_env " env:term : tactic => do
  let ser := Lean.mkIdent `hTxSer
  let valid := Lean.mkIdent `hTxValid
  let nodup := Lean.mkIdent `hTxNodup
  let stack := Lean.mkIdent `hTxStack
  let bounds := Lean.mkIdent `hTxBounds
  let slots := Lean.mkIdent `txSlots
  `(tactic| (have $ser:ident := ($env).hSer
             have $valid:ident := ($env).hValid
             have $nodup:ident := ($env).hNodup
             have $stack:ident := ($env).hStack
             try (have $bounds:ident := ($env).hBounds; let $slots:ident := ($env).slots)))

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.TxEnv.")

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.AgaveTxEnv.")

end LeanSVM.Verify

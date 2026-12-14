import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.SplTransferAuto

/-! Canonical account views, checked wire headers and typed observations of Agave writeback. -/

namespace LeanSVM.Verify.HandlerWireAuto

open AccountFrameAuto TxCommitFrame TypedArrayAuto MathSpecs

/-- Byte lengths use natural numbers so a large request cannot wrap to zero. -/
inductive DataLen where
  | exact (bytes : Nat)
  | min (bytes : Nat)
  deriving Repr

def DataLen.accepts : DataLen → Nat → Bool
  | .exact k, len => len == k
  | .min k, len => k ≤ len

structure SlotReq where
  allowMissing : Bool := false
  owner? : Option Pubkey := none
  dataLen : DataLen := .min 0
  writable : Option Bool := none
  signer : Option Bool := none
  magic : Option UInt32 := none
  /-- A writable slot owned by a CPI callee, whose lamports and data length may change during the call.
  The parser ignores the flag. Commit facts make no fixed-header claim about such a slot. -/
  cpiMutable : Bool := false

/-- With marker checks disabled, canonical extraction accepts a transaction-level key uniqueness proof. -/
structure WireSlotTable (n : Nat) where
  slot : Fin n → SlotReq
  noDup : Bool := true

structure WireInput where
  chain : Chain
  metas : List TxAccMeta
  signers : List Pubkey
  ix : ByteArray
  pid : Pubkey
  cpi : VerifyCpiHandler := defaultCpiHandler

namespace WireInput

abbrev pre (tx : WireInput) := serializeTxWithCpi tx.chain tx.metas tx.signers tx.ix tx.pid tx.cpi
abbrev commit (tx : WireInput) := commitTx tx.chain tx.metas tx.signers
abbrev Bounds (tx : WireInput) := AgaveTxBounds tx.chain tx.metas tx.signers tx.ix
abbrev Slots (tx : WireInput) (n : Nat) := TxSlotBundle tx.chain tx.metas tx.signers tx.ix tx.pid n

end WireInput

/-- The discriminator occupies the first four data bytes. A short account fails a magic check. -/
def SlotReq.accepts (r : SlotReq) (owner : Pubkey) (len : Nat) (wr sg : Bool) (word : UInt32) : Bool :=
  r.owner?.all (· == owner) && r.dataLen.accepts len && r.writable.all (· == wr) &&
    r.signer.all (· == sg) && r.magic.all (fun m => 4 ≤ len && m == word)

def SlotReq.header (r : SlotReq) (s : SvmState) (p : AccountView) : Bool :=
  r.accepts (accOwner s p) (s.readU64 (p + ABI.accDataLenOffset)).toNat
    (s.mem (p + ABI.accIsWritableOffset) != 0) (s.mem (p + ABI.accIsSignerOffset) != 0)
    (s.readU32 (AccountView.dataPtr p))

/-- A local reason that the empty-account image cannot satisfy a slot requirement. -/
inductive RejectsEmpty (wr sg : Bool) (r : SlotReq) : Prop where
  | owner (owner : Pubkey) (req : r.owner? = some owner) (ne : owner ≠ Pubkey.zero)
  | dataLen (h : r.dataLen.accepts 0 = false)
  | writable (req : r.writable = some true) (h : wr = false)
  | signer (req : r.signer = some true) (h : sg = false)
  | magic (h : r.magic.isSome = true)

theorem RejectsEmpty.accepts_false {wr sg : Bool} {r : SlotReq}
    (reject : RejectsEmpty wr sg r) : r.accepts Pubkey.zero 0 wr sg 0 = false := by
  cases reject with
  | owner owner req ne =>
    simp [SlotReq.accepts, req, Option.all_some, beq_iff_eq, ne]
  | dataLen h =>
    simp [SlotReq.accepts, h]
  | writable req h =>
    simp [SlotReq.accepts, req, h]
  | signer req h =>
    simp [SlotReq.accepts, req, h]
  | magic h =>
    cases hm : r.magic with
    | none =>
        simp [hm] at h
    | some m =>
        simp [SlotReq.accepts, hm]

/-- Exactly the database evidence needed for a descriptor that can accept the missing-account image. -/
def EmptyEvidence (tx : WireInput) (T : WireSlotTable n) : Prop :=
  ∀ (i : Fin n) (hi : i.val < tx.metas.length),
    (T.slot i).accepts Pubkey.zero 0 (metaIsWritable tx.metas tx.metas[i.val].key)
      (tx.signers.contains tx.metas[i.val].key) 0 = true →
    tx.chain.accts tx.metas[i.val].key ≠ none

/-- Prefix bundles need presence only for slots that do not opt out with `allowMissing := true`. -/
def PrefixPresenceEvidence (tx : WireInput) (T : WireSlotTable n) : Prop :=
  ∀ (i : Fin n) (hi : i.val < tx.metas.length),
    (T.slot i).allowMissing = false →
    (T.slot i).accepts Pubkey.zero 0 (metaIsWritable tx.metas tx.metas[i.val].key)
      (tx.signers.contains tx.metas[i.val].key) 0 = true →
    tx.chain.accts tx.metas[i.val].key ≠ none

/-- Positive-size checks discharge presence for all such slots. -/
theorem EmptyEvidence.ofLength {T : WireSlotTable n} {tx : WireInput}
    (positive : ∀ i, (T.slot i).dataLen.accepts 0 = false) : EmptyEvidence tx T := by
  intro i _ checked
  simp [SlotReq.accepts, positive i] at checked

/-- Any explicit proof that the empty-account image is rejected suffices. -/
theorem EmptyEvidence.ofRejectsEmpty {T : WireSlotTable n} {tx : WireInput}
    (reject : ∀ (i : Fin n) (hi : i.val < tx.metas.length),
      (T.slot i).accepts Pubkey.zero 0 (metaIsWritable tx.metas tx.metas[i.val].key)
        (tx.signers.contains tx.metas[i.val].key) 0 = false) : EmptyEvidence tx T := by
  intro i hi ok
  intro missing
  have bad := reject i hi
  cases bad.symm.trans ok

theorem EmptyEvidence.ofWitness {T : WireSlotTable n} {tx : WireInput}
    (reject : ∀ (i : Fin n) (hi : i.val < tx.metas.length),
      RejectsEmpty (metaIsWritable tx.metas tx.metas[i.val].key)
        (tx.signers.contains tx.metas[i.val].key) (T.slot i)) : EmptyEvidence tx T := by
  apply EmptyEvidence.ofRejectsEmpty
  intro i hi
  exact (reject i hi).accepts_false

theorem EmptyEvidence.ofOwnerWitness {T : WireSlotTable n} {tx : WireInput}
    (reject : ∀ i,
      (∃ owner, (T.slot i).owner? = some owner ∧ owner ≠ Pubkey.zero) ∨
        (T.slot i).dataLen.accepts 0 = false ∨ (T.slot i).magic.isSome = true) :
    EmptyEvidence tx T := by
  intro i _ ok
  rcases reject i with ⟨owner, req, ne⟩ | len | magic
  · simp [SlotReq.accepts, req, Option.all_some, ne] at ok
  · simp [SlotReq.accepts, len] at ok
  · cases h : (T.slot i).magic with
    | none =>
        simp_all [SlotReq.accepts]
    | some m =>
        simp_all [SlotReq.accepts]

/-- Declared owner, length or magic can independently rule out the empty System account. -/
theorem EmptyEvidence.ofRequirements {T : WireSlotTable n} {tx : WireInput}
    (reject : ∀ i, (T.slot i).owner?.all (· == Pubkey.zero) = false ∨
      (T.slot i).dataLen.accepts 0 = false ∨ (T.slot i).magic.isSome = true) : EmptyEvidence tx T := by
  intro i _ ok
  rcases reject i with owner | len | magic
  · simp [SlotReq.accepts, owner] at ok
  · simp [SlotReq.accepts, len] at ok
  · cases h : (T.slot i).magic with
    | none =>
        simp_all [SlotReq.accepts]
    | some m =>
        simp_all [SlotReq.accepts]

/-- Positive-size checks discharge conditional prefix presence for all such slots. -/
theorem PrefixPresenceEvidence.ofLength {T : WireSlotTable n} {tx : WireInput}
    (positive : ∀ i, (T.slot i).allowMissing = false → (T.slot i).dataLen.accepts 0 = false) :
    PrefixPresenceEvidence tx T := by
  intro i _ need checked
  simp [SlotReq.accepts, positive i need] at checked

/-- Owner, length or magic can independently rule out the empty image on required prefix slots. -/
theorem PrefixPresenceEvidence.ofRequirements {T : WireSlotTable n} {tx : WireInput}
    (reject : ∀ i, (T.slot i).allowMissing = false →
      (T.slot i).owner?.all (· == Pubkey.zero) = false ∨
        (T.slot i).dataLen.accepts 0 = false ∨ (T.slot i).magic.isSome = true) :
    PrefixPresenceEvidence tx T := by
  intro i _ need ok
  rcases reject i need with owner | len | magic
  · simp [SlotReq.accepts, owner] at ok
  · simp [SlotReq.accepts, len] at ok
  · cases h : (T.slot i).magic with
    | none =>
        simp_all [SlotReq.accepts]
    | some m =>
        simp_all [SlotReq.accepts]

/-- Any explicit rejection proof discharges the conditional prefix presence obligation. -/
theorem PrefixPresenceEvidence.ofRejectsEmpty {T : WireSlotTable n} {tx : WireInput}
    (reject : ∀ (i : Fin n) (hi : i.val < tx.metas.length), (T.slot i).allowMissing = false →
      (T.slot i).accepts Pubkey.zero 0 (metaIsWritable tx.metas tx.metas[i.val].key)
        (tx.signers.contains tx.metas[i.val].key) 0 = false) :
    PrefixPresenceEvidence tx T := by
  intro i hi need ok
  intro missing
  have bad := reject i hi need
  cases bad.symm.trans ok

theorem PrefixPresenceEvidence.ofWitness {T : WireSlotTable n} {tx : WireInput}
    (reject : ∀ (i : Fin n) (hi : i.val < tx.metas.length), (T.slot i).allowMissing = false →
      RejectsEmpty (metaIsWritable tx.metas tx.metas[i.val].key)
        (tx.signers.contains tx.metas[i.val].key) (T.slot i)) :
    PrefixPresenceEvidence tx T := by
  apply PrefixPresenceEvidence.ofRejectsEmpty
  intro i hi need
  exact (reject i hi need).accepts_false

theorem PrefixPresenceEvidence.ofOwnerWitness {T : WireSlotTable n} {tx : WireInput}
    (reject : ∀ i, (T.slot i).allowMissing = false →
      (∃ owner, (T.slot i).owner? = some owner ∧ owner ≠ Pubkey.zero) ∨
        (T.slot i).dataLen.accepts 0 = false ∨ (T.slot i).magic.isSome = true) :
    PrefixPresenceEvidence tx T := by
  apply PrefixPresenceEvidence.ofRequirements
  intro i need
  rcases reject i need with ⟨owner, req, ne⟩ | len | magic
  · left
    simp [req, Option.all_some, ne]
  · exact Or.inr <| Or.inl len
  · exact Or.inr <| Or.inr magic

open Lean Elab Tactic Meta Macro

private def finSize? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnf ty
  if ty.isAppOfArity ``Fin 1 then
    getNatValue? (ty.getArg! 0)
  else
    return none

private partial def mkFinCasesDepth
    (fuel : Nat)
    (name : Name)
    (body : TSyntax `Lean.Parser.Tactic.tacticSeq) : MacroM (TSyntax `Lean.Parser.Tactic.tacticSeq) := do
  let i := mkIdent name
  let target ← `(Lean.Parser.Tactic.elimTarget| $i:ident)
  if fuel <= 1 then
    let j := mkIdent (name.appendAfter "_tail")
    let hj ← `(term| ($(j):ident).isLt)
    `(tacticSeq| cases $target using Fin.cases with
      | zero =>
        $body
      | succ $j:ident =>
        exact False.elim (Nat.not_lt_zero _ $hj))
  else
    let jName := name.appendAfter "_tail"
    let j := mkIdent jName
    let rest ← mkFinCasesDepth (fuel - 1) jName body
    `(tacticSeq| cases $target using Fin.cases with
      | zero =>
        $body
      | succ $j:ident =>
        $rest)

private def tryCloseWith (stx : TSyntax `tactic) : TacticM Bool := do
  let saved ← Tactic.saveState
  try
    evalTactic stx
    if (← getGoals).isEmpty then
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

private def normalizeRejectsEmptyGoal : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← getMainTarget
  let targetNew ←
    if target.isAppOfArity ``RejectsEmpty 3 then
      let args := target.getAppArgs
      let reqNew ← withTransparency .all <| reduceAll (args[2]!)
      pure <| mkAppN (mkConst ``RejectsEmpty) #[args[0]!, args[1]!, reqNew]
    else
      withTransparency .all <| reduceAll target
  replaceMainGoal [← goal.change targetNew (checkDefEq := false)]

syntax "svm_fin_cases " ident " => " tacticSeq : tactic

elab_rules : tactic
  | `(tactic| svm_fin_cases $i:ident => $body:tacticSeq) => withMainContext do
      let some decl := (← getLCtx).findFromUserName? i.getId
        | throwError "svm_fin_cases expected a local Fin variable"
      let some fuel := (← finSize? decl.type)
        | throwError "svm_fin_cases expected a local Fin variable"
      let tac ← liftMacroM <| mkFinCasesDepth fuel decl.userName body
      evalTactic tac

elab "svm_rejects_empty" : tactic => do
  normalizeRejectsEmptyGoal
  if ← tryCloseWith (← `(tactic| assumption)) then
    return
  if ← tryCloseWith (← `(tactic| apply RejectsEmpty.dataLen
      decide)) then
    return
  if ← tryCloseWith (← `(tactic| apply RejectsEmpty.magic
      rfl)) then
    return
  if ← tryCloseWith (← `(tactic| apply RejectsEmpty.owner
      · rfl
      · assumption)) then
    return
  if ← tryCloseWith (← `(tactic| apply RejectsEmpty.writable
      · rfl
      · decide)) then
    return
  if ← tryCloseWith (← `(tactic| apply RejectsEmpty.signer
      · rfl
      · decide)) then
    return
  throwError "svm_rejects_empty could not find a rejecting witness"

elab "svm_wire_presence" : tactic => do
  if ← tryCloseWith (← `(tactic| assumption)) then
    return
  if ← tryCloseWith (← `(tactic| exact EmptyEvidence.ofLength (of_decide_eq_true rfl))) then
    return
  if ← tryCloseWith (← `(tactic| exact EmptyEvidence.ofRequirements (of_decide_eq_true rfl))) then
    return
  if ← tryCloseWith (← `(tactic| exact EmptyEvidence.ofOwnerWitness (by
      intro i
      svm_fin_cases i =>
        first
          | exact Or.inr <| Or.inl (by decide)
          | exact Or.inr <| Or.inr rfl
          | exact Or.inl ⟨_, rfl, by first | assumption | decide⟩))) then
    return
  if ← tryCloseWith (← `(tactic| exact EmptyEvidence.ofWitness (by
      intro i hi
      svm_fin_cases i =>
        svm_rejects_empty))) then
    return
  if ← tryCloseWith (← `(tactic| exact EmptyEvidence.ofRejectsEmpty (by
      intro i hi
      svm_fin_cases i =>
        apply Bool.eq_false_iff.mpr
        intro h
        dsimp at h
        first
          | simp [SlotReq.accepts, DataLen.accepts, *] at h
          | omega))) then
    return
  throwError "svm_wire_presence could not prove presence for this slot table"

elab "svm_prefix_presence" : tactic => do
  if ← tryCloseWith (← `(tactic| assumption)) then
    return
  if ← tryCloseWith (← `(tactic| exact PrefixPresenceEvidence.ofLength (of_decide_eq_true rfl))) then
    return
  if ← tryCloseWith (← `(tactic| exact PrefixPresenceEvidence.ofRequirements (of_decide_eq_true rfl))) then
    return
  if ← tryCloseWith (← `(tactic| exact PrefixPresenceEvidence.ofOwnerWitness (by
      intro i need
      svm_fin_cases i =>
        first
          | cases need
          | exact Or.inr <| Or.inl (by decide)
          | exact Or.inr <| Or.inr rfl
          | exact Or.inl ⟨_, rfl, by first | assumption | decide⟩))) then
    return
  if ← tryCloseWith (← `(tactic| exact PrefixPresenceEvidence.ofWitness (by
      intro i hi need
      svm_fin_cases i =>
        first
          | cases need
          | svm_rejects_empty))) then
    return
  if ← tryCloseWith (← `(tactic| exact PrefixPresenceEvidence.ofRejectsEmpty (by
      intro i hi need
      svm_fin_cases i =>
        apply Bool.eq_false_iff.mpr
        intro h
        dsimp at h
        first
          | simp [SlotReq.accepts, DataLen.accepts, *] at h
          | omega))) then
    return
  throwError "svm_prefix_presence could not prove presence for this slot table"

private def walk (strict : Bool) : {n : Nat} → (Fin n → SlotReq) → AccountView → SolanaM (Fin n → AccountView)
  | 0, _, _ => pure Fin.elim0
  | _ + 1, req, p => do
    fun s => SolanaM.require ((!strict || s.mem p == ABI.nonDupMarker) && (req 0).header s p)
      Err.invalidAccountData s
    let q ← AccountView.nextCursor p
    let tail ← walk strict (fun i => req i.succ) q
    return Fin.cases p tail

/-- Check the exact account count and walk the real Agave cursor chain once, in meta order. -/
def parseAccounts (T : WireSlotTable n) (input : Ptr) : SolanaM (Fin n → AccountView) := do
  let count ← Input.numAccounts input
  SolanaM.require (count.toNat == n) Err.invalidAccountData
  walk T.noDup T.slot (Input.firstAccount input)

private theorem walk_ok {s t : SvmState} {specs : List SerializedAccSpec} {len : UInt64}
    (v : ValidSerializedInput s ACC_MEM_LO specs len) {strict : Bool} {req : Fin n → SlotReq}
    {views : Fin n → AccountView} {start : Nat} (fit : start + n ≤ specs.length)
    (run : walk strict req (accPtr ACC_MEM_LO specs start) s = .ok views t) :
    t = s ∧ ∀ i, views i = accPtr ACC_MEM_LO specs (start + i.val) ∧
      (strict = true → s.mem (views i) = ABI.nonDupMarker) ∧ (req i).header s (views i) = true := by
  induction n generalizing start with
  | zero =>
    cases run
    exact ⟨rfl, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨⟨⟩, _, guard, rest⟩ := (bind_ok_iff ..).mp run
    obtain ⟨checked, rfl⟩ := (require_ok_iff ..).mp guard
    obtain ⟨q, _, next, rest⟩ := (bind_ok_iff ..).mp rest
    rw [v.nextCursor_at (by omega : start < specs.length)] at next
    cases next
    obtain ⟨tail, u, ok, ret⟩ := (bind_ok_iff ..).mp rest
    cases ret
    obtain ⟨rfl, tailOK⟩ := ih (start := start + 1) (by omega) ok
    simp only [Bool.and_eq_true] at checked
    obtain ⟨marker, header⟩ := checked
    refine ⟨rfl, Fin.cases ⟨rfl, ?_, header⟩ (fun i => ?_)⟩
    · intro yes
      simpa [yes] using marker
    · simpa only [Fin.cases_succ, Fin.val_succ, Nat.add_right_comm, Nat.add_assoc,
        Nat.add_comm 1] using tailOK i

/-- Common interface for the table parser and programs with their own account unpacker. -/
structure Parsed (tx : WireInput) (T : WireSlotTable n) (views : Fin n → AccountView) (s : SvmState) : Prop where
  count : n = tx.metas.length
  state : s = tx.pre
  cursor : ∀ i, views i = accPtr ACC_MEM_LO (txAccSpecs tx.chain tx.metas tx.signers) i.val
  marker : ∀ i, T.noDup = true → tx.pre.mem (views i) = ABI.nonDupMarker
  header : ∀ i, (T.slot i).header tx.pre (views i) = true

variable {tx : WireInput} {T : WireSlotTable n} {views : Fin n → AccountView} {s t : SvmState}

theorem parseAccounts_ok (bounds : tx.Bounds) (run : parseAccounts T ACC_MEM_LO tx.pre = .ok views s) :
    Parsed tx T views s := by
  have valid := serializeTxWithCpi_valid_input_of_bounds tx.chain tx.metas tx.signers tx.ix tx.pid tx.cpi bounds
  obtain ⟨count, _, read, rest⟩ := (bind_ok_iff ..).mp run
  cases read
  obtain ⟨⟨⟩, _, guard, walkRun⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨hcount, rfl⟩ := (require_ok_iff ..).mp guard
  have eq := beq_iff_eq.mp hcount
  have small : tx.metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt bounds.1 (by decide)
  rw [valid.numAccsEq, txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at eq
  have first : accPtr ACC_MEM_LO (txAccSpecs tx.chain tx.metas tx.signers) 0 = Input.firstAccount ACC_MEM_LO := by
    unfold accPtr Input.firstAccount
    cases txAccSpecs tx.chain tx.metas tx.signers <;> exact u64_add_0 _
  rw [← first] at walkRun
  obtain ⟨state, facts⟩ := walk_ok valid (by simp only [txAccSpecs_length, eq, Nat.zero_add, Nat.le_refl]) walkRun
  exact ⟨eq.symm, state, fun i => by simpa using (facts i).1,
    fun i => (facts i).2.1, fun i => (facts i).2.2⟩

/-- Adapt a handler that obtains views with the SDK cursor walker and performs its own header guards. -/
theorem Parsed.ofCursors (bounds : tx.Bounds) (count : n = tx.metas.length) (state : s = tx.pre)
    (cursors : ∀ i : Fin n, cursorAt ACC_MEM_LO i.val tx.pre = .ok (views i) s)
    (marker : ∀ i, T.noDup = true → tx.pre.mem (views i) = ABI.nonDupMarker)
    (header : ∀ i, (T.slot i).header tx.pre (views i) = true) : Parsed tx T views s := by
  refine ⟨count, state, fun i => ?_, marker, header⟩
  have valid := serializeTxWithCpi_valid_input_of_bounds tx.chain tx.metas tx.signers tx.ix tx.pid tx.cpi bounds
  have fit : i.val ≤ (txAccSpecs tx.chain tx.metas tx.signers).length := by
    rw [txAccSpecs_length, ← count]
    exact Nat.le_of_lt i.isLt
  have ok := valid.cursorAt_valid i.val fit
  exact (SvmStep.ok.inj ((cursors i).symm.trans ok)).1

/-- The pre-run portion of a chain wire environment, with the original parser views and state. -/
structure WireBundle (tx : WireInput) (T : WireSlotTable n) (views : Fin n → AccountView) (s : SvmState) where
  b : tx.Slots n
  parsed : Parsed tx T views s
  canonical : ∀ i, b.nonDup i = true
  lookup : ∀ i, tx.chain.accts (b.key i) = some (b.acct i)
  checked : ∀ i, (T.slot i).accepts (b.acct i).owner (b.acct i).data.size
    (metaIsWritable tx.metas (b.key i)) (tx.signers.contains (b.key i)) (byteArrayReadU32 (b.acct i).data 0)

private theorem lenNat (b : tx.Slots n) {i : Fin n} (nd : b.nonDup i = true) :
    (tx.pre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
  have info := b.slot_info nd
  change (b.sPre.readU64 _).toNat = _
  rw [info.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

private theorem accepts_word (r : SlotReq) {o l w sg a b}
    (same : 4 ≤ l → a = b) : r.accepts o l w sg a = r.accepts o l w sg b := by
  by_cases fit : 4 ≤ l
  · rw [same fit]
  · cases h : r.magic <;> simp [SlotReq.accepts, h, fit]

private theorem header_mem (r : SlotReq) (p : AccountView) {a b : SvmState} (eq : a.mem = b.mem) :
    r.header a p = r.header b p := by
  simp only [SlotReq.header, accOwner, readPubkey, SvmState.readU64, SvmState.readU32, eq]

private theorem chainHeader (b : tx.Slots n) (i : Fin n) (nd : b.nonDup i = true) (r : SlotReq) :
    r.header tx.pre (b.slotPtr i.val) = r.accepts (b.acct i).owner (b.acct i).data.size
      (metaIsWritable tx.metas (b.key i)) (tx.signers.contains (b.key i)) (byteArrayReadU32 (b.acct i).data 0) := by
  rw [header_mem r _ (show tx.pre.mem = b.sPre.mem from rfl)]
  obtain ⟨_, _, _, _, owner, _, _, signer, writable, _⟩ := b.slot_info nd
  have wr : (b.sPre.mem (b.slotPtr i.val + ABI.accIsWritableOffset) != 0) = metaIsWritable tx.metas (b.key i) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [bne_iff_ne] using writable
  have sg : (b.sPre.mem (b.slotPtr i.val + ABI.accIsSignerOffset) != 0) = tx.signers.contains (b.key i) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [bne_iff_ne, List.contains_iff_mem] using signer
  change accOwner b.sPre (b.slotPtr i.val) = (b.acct i).owner at owner
  have len : (b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size :=
    lenNat (tx := tx) b nd
  simp only [SlotReq.header, owner, len, wr, sg]
  apply accepts_word
  intro fit
  have rd := serializeTx_slot_readU32 tx.chain tx.metas tx.signers tx.ix tx.pid b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) 0 (by exact fit)
  change b.sPre.readU32 (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat 0) = _ at rd
  rwa [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at rd

namespace WireBundle

def ofParsed (bounds : tx.Bounds) (parsed : Parsed tx T views s)
    (empty : EmptyEvidence tx T := by svm_wire_presence)
    (keys : T.noDup = false → (tx.metas.map TxAccMeta.key).Nodup := by exact fun h => nomatch h) :
    WireBundle tx T views s := by
  let b : tx.Slots n := {
    hB := bounds
    hLen := (Nat.le_of_eq parsed.count)
    hNonDup := fun i _ => by
      cases h : T.noDup with
      | false =>
        exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup tx.chain tx.metas tx.signers (keys h)
          i.val (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq parsed.count))
      | true =>
        exact nonDup_of_marker_on_validInput
          (serializeTxWithCpi_valid_input_of_bounds tx.chain tx.metas tx.signers tx.ix tx.pid tx.cpi bounds)
          _ ((parsed.cursor i) ▸ parsed.marker i h) }
  have checked (i : Fin n) := (chainHeader (tx := tx) b i rfl (T.slot i)).symm.trans
    ((parsed.cursor i) ▸ parsed.header i)
  refine ⟨b, parsed, fun _ => rfl, fun i => ?_, checked⟩
  cases h : tx.chain.accts (b.key i) with
  | some a => exact congrArg some (TxCommitAuto.acctOrEmpty_eq h).symm
  | none =>
    have zero : b.acct i = emptyChainAcct (b.key i) := by
      change tx.chain.acctOrEmpty _ = _
      simp only [Chain.acctOrEmpty, h]
      rfl
    have check := checked i
    rw [zero] at check
    exact (empty i (Nat.lt_of_lt_of_le i.isLt b.hLen) check h).elim

def ofParse (bounds : tx.Bounds) (run : parseAccounts T ACC_MEM_LO tx.pre = .ok views s)
    (empty : EmptyEvidence tx T := by svm_wire_presence)
    (keys : T.noDup = false → (tx.metas.map TxAccMeta.key).Nodup := by exact fun h => nomatch h) :
    WireBundle tx T views s :=
  ofParsed bounds (parseAccounts_ok bounds run) empty keys

end WireBundle

macro "svm_wire_extract" : tactic => `(tactic| first
  | exact WireBundle.ofParse (by assumption) (by assumption)
      (by svm_wire_presence) (by first | assumption | exact fun h => nomatch h)
  | exact WireBundle.ofParsed (by assumption) (by assumption)
      (by svm_wire_presence) (by first | assumption | exact fun h => nomatch h))

namespace WireBundle

variable (w : WireBundle tx T views s)

theorem cursor (i : Fin n) : views i = w.b.slotPtr i.val := w.parsed.cursor i

theorem data_cursor (i : Fin n) : AccountView.dataPtr (views i) = w.b.dataPtr i.val :=
  congrArg AccountView.dataPtr (w.cursor i)

theorem key_pre (i : Fin n) : accKey s (views i) = w.b.key i := by
  rw [w.cursor i]
  have same := congrArg (fun st => accKey st (w.b.slotPtr i.val)) w.parsed.state
  have key : accKey w.b.sPre (w.b.slotPtr i.val) = w.b.key i := (w.b.slot_info (w.canonical i)).2.2.2.1
  exact same.trans ((serializeTxWithCpi_accKey ..).trans key)

theorem key_ne {i j : Fin n} (ne : i ≠ j) : w.b.key i ≠ w.b.key j :=
  w.b.key_ne ne (w.canonical i) (w.canonical j)

theorem sizeNat (i : Fin n) : (UInt64.ofNat (w.b.acct i).data.size).toNat = (w.b.acct i).data.size := by
  have info := w.b.slot_info (w.canonical i)
  exact Nat.mod_eq_of_lt (by omega)

theorem dataSpan (i : Fin n) : SpanValid (w.b.dataPtr i.val) (UInt64.ofNat (w.b.acct i).data.size) :=
  (w.b.slot_spanValid (w.canonical i)).1

theorem fitSpan (i : Fin n) {width : UInt64} (fit : width.toNat ≤ (w.b.acct i).data.size) :
    SpanValid (w.b.dataPtr i.val) width :=
  SpanValid.mono (by rwa [w.sizeNat i]) (w.dataSpan i)

theorem keySpan (i : Fin n) : SpanValid (AccountView.keyPtr (w.b.slotPtr i.val)) 32 :=
  w.b.keyPtr_spanValid (w.canonical i)

theorem data_disjoint {i j : Fin n} (ne : i ≠ j) {a b : UInt64}
    (ha : a.toNat ≤ (w.b.acct i).data.size) (hb : b.toNat ≤ (w.b.acct j).data.size) :
    spansDisjoint (w.b.dataPtr i.val) a (w.b.dataPtr j.val) b :=
  w.b.lift_disj_data ne (w.canonical i) (w.canonical j) ha hb

theorem key_data_disjoint {i j : Fin n} (ne : i ≠ j) {len : UInt64} (fit : len.toNat ≤ (w.b.acct j).data.size) :
    spansDisjoint (AccountView.keyPtr (w.b.slotPtr i.val)) 32 (w.b.dataPtr j.val) len := by
  have hi := w.b.slot_info (w.canonical i)
  have hj := w.b.slot_info (w.canonical j)
  have hk := keyPtr_toNat_of_lt (a := w.b.slotPtr i.val) (by omega)
  have hd := dataPtr_toNat_of_lt (a := w.b.slotPtr j.val) (by omega)
  change (w.b.dataPtr j.val).toNat = _ at hd
  have width : (32 : UInt64).toNat = 32 := rfl
  rcases slotDisjoint ne (w.canonical i) (w.canonical j) with left | right
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem data_apart {i j : Fin n} (ne : i ≠ j) :
    spansDisjoint (w.b.dataPtr i.val) (UInt64.ofNat (w.b.acct i).data.size)
      (w.b.dataPtr j.val) (UInt64.ofNat (w.b.acct j).data.size) :=
  w.data_disjoint ne (Nat.le_of_eq (w.sizeNat i)) (Nat.le_of_eq (w.sizeNat j))

theorem key_data_apart {i j : Fin n} (ne : i ≠ j) :
    spansDisjoint (AccountView.keyPtr (w.b.slotPtr i.val)) 32 (w.b.dataPtr j.val)
      (UInt64.ofNat (w.b.acct j).data.size) :=
  w.key_data_disjoint ne (Nat.le_of_eq (w.sizeNat j))

include w in
theorem initial : MemStackOr tx.pre s (fun _ => False) :=
  w.parsed.state ▸ MemStackOr.refl tx.pre _

include w in
theorem room {k : Nat} (fits : k ≤ STACK_MEM_HI.toNat) : StackRoom s k :=
  w.parsed.state ▸ (show StackRoom tx.pre k from ⟨fits, Nat.le_refl _⟩)

theorem mem_pre : s.mem = w.b.sPre.mem := (congrArg SvmState.mem w.parsed.state).trans rfl

theorem signer (i : Fin n) : s.mem (views i + ABI.accIsSignerOffset) ≠ 0 ↔ w.b.key i ∈ tx.signers := by
  rw [w.mem_pre, w.cursor i]
  exact (w.b.slot_info (w.canonical i)).2.2.2.2.2.2.2.1

theorem writable (i : Fin n) :
    s.mem (views i + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable tx.metas (w.b.key i) = true := by
  rw [w.mem_pre, w.cursor i]
  exact (w.b.slot_info (w.canonical i)).2.2.2.2.2.2.2.2.1

theorem byte_pre (i : Fin n) {off : Nat} (fit : off < (w.b.acct i).data.size) :
    byteArrayRead (w.b.acct i).data off = s.mem (w.b.dataPtr i.val + UInt64.ofNat off) := by
  rw [w.mem_pre]
  exact ((w.b.slot_info (w.canonical i)).2.2.2.2.2.2.2.2.2 off fit).symm

theorem readStruct (i : Fin n) (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (w.b.acct i).data.size) :
    codec.readBytes (w.b.acct i).data = codec.read s (w.b.dataPtr i.val) :=
  codec.readBytes_eq (w.fitSpan i fit)
    fun _ h => w.byte_pre i (Nat.lt_of_lt_of_le h fit)

theorem arrayValid (i : Fin n) (L : ArrayLayout) (fit : L.totalSize ≤ (w.b.acct i).data.size) :
    L.Valid (w.b.dataPtr i.val) :=
  ArrayLayout.Valid.of_spanValid L (w.dataSpan i) (by rwa [w.sizeNat i])

theorem readArray (i : Fin n) (L : ArrayLayout) (codec : TypedStructCodec α)
    (fit : L.totalSize ≤ (w.b.acct i).data.size) (width : codec.size.toNat ≤ L.stride) {j : Nat} (hj : j < L.cap) :
    codec.readBytes (sliceBytes (w.b.acct i).data (L.elemOff j) codec.size.toNat) =
      codec.read s (L.elemPtr (w.b.dataPtr i.val) j) :=
  (StructArrayLens.readElem_eq_readBytes_codec codec (w.arrayValid i L fit) hj width
    fun _ h => w.byte_pre i (Nat.lt_of_lt_of_le h fit)).symm

/-- Install the original CPI implementation at entry to use the default-serialization ChainWireEnv API. -/
def chainWireEnv {entry : Ptr → SolanaM Unit} (run : entry ACC_MEM_LO s = .ok () t) :
    TxCommitAuto.ChainWireEnv tx.chain tx.pid (fun p st => entry p { st with cpiHandler := tx.cpi })
      tx.metas tx.signers tx.ix n (tx.commit t) :=
  ⟨w.b, t, w.parsed.state ▸ run, rfl⟩

/-- A default-CPI execution also enters the original ChainWireEnv with its original entrypoint. -/
def chainWireEnvDefault {entry : Ptr → SolanaM Unit} (installed : tx.cpi = defaultCpiHandler)
    (run : entry ACC_MEM_LO s = .ok () t) :
    TxCommitAuto.ChainWireEnv tx.chain tx.pid entry tx.metas tx.signers tx.ix n (tx.commit t) := by
  refine ⟨w.b, t, ?_, rfl⟩
  have state := w.parsed.state
  simp only [WireInput.pre, installed, serializeTxWithCpi_default] at state
  exact state ▸ run

theorem covers (dirty : List (Fin n)) : CoversAbsentWritable w.b dirty :=
  FrameAuto.CommitCoverage.covers (WireAuto.commitCoverage_of_slots (Nat.le_of_eq w.parsed.count.symm)
    fun i => Or.inr (Or.inl (fun missing => nomatch (w.lookup i).symm.trans missing)))

end WireBundle

/-- Every writable meta has a post-memory readback. Dirty slots are an upper bound on the write footprint. -/
structure WireCommitPost (w : WireBundle tx T views s) (dirty : List (Fin n)) (t : SvmState) : Prop where
  written : ∀ i, metaIsWritable tx.metas (w.b.key i) = true → SlotReadback w.b t i
  unchanged : ∀ key ∉ dirtyKeys w.b dirty, (tx.commit t).accts key = tx.chain.accts key

namespace WireCommitPost

variable (w : WireBundle tx T views s) {dirty : List (Fin n)}

theorem ofMemStackOr (frame : MemStackOr s t (dirtyData w.b dirty)) : WireCommitPost w dirty t := by
  have pre : s.mem = w.b.sPre.mem := w.parsed.state ▸ rfl
  have mem : MemStackOr w.b.sPre t (dirtyData w.b dirty) := fun x hx => (frame x hx).trans (congrFun pre x)
  exact ⟨fun i wr => (readback_of_header ⟨w.canonical i, wr⟩
    (w.b.hdr_unchanged_of_inDirtyDataSlots mem (w.canonical i))).1,
    fun _ => accts_unchanged_of_memStackOr pre
      (frame.weaken fun _ => w.b.inDirtyDataSlots_sub_inDirtySlots) (w.covers dirty)⟩

theorem ofStepFrame {k : Nat} (frame : StepFrame (dirtyData w.b dirty) k s t) : WireCommitPost w dirty t :=
  ofMemStackOr w (frame.to_memStackOr (w.room (k := 0) (Nat.zero_le _)).2)

theorem ofWritesWithin {m : SolanaM α} {a : α} (writes : WritesWithin (stackOrRegion (dirtyData w.b dirty)) m)
    (run : m s = .ok a t) : WireCommitPost w dirty t :=
  ofMemStackOr w (MemStackOr.of_writesWithin writes run)

theorem ofDataWrites {m : SolanaM α} {a : α} (writes : WritesWithin (dirtyData w.b dirty) m)
    (run : m s = .ok a t) : WireCommitPost w dirty t :=
  ofMemStackOr w (MemStackOr.of_acc_writesWithin writes run)

variable {w} (post : WireCommitPost w dirty t)

theorem readOnly {key : Pubkey} (ro : metaIsWritable tx.metas key = false) :
    (tx.commit t).accts key = tx.chain.accts key :=
  commitTx_readOnly_eq tx.chain tx.metas tx.signers t ro

include post

theorem untouched {i : Fin n} (outside : i ∉ dirty) :
    (tx.commit t).accts (w.b.key i) = tx.chain.accts (w.b.key i) := by
  apply post.unchanged
  rintro mem
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
  exact w.key_ne (fun e : j = i => outside (e ▸ hj)) eq

theorem unlisted {key : Pubkey} (outside : key ∉ tx.metas.map TxAccMeta.key) :
    (tx.commit t).accts key = tx.chain.accts key := by
  apply post.unchanged
  intro mem
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact outside (List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt w.b.hLen)))

theorem readStruct (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (w.b.acct i).data.size) :
    codec.readBytes ((tx.commit t).acctOrEmpty (w.b.key i)).data = codec.read t (w.b.dataPtr i.val) :=
  (post.written i wr).readStruct codec fit

theorem readArray (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (L : ArrayLayout) (codec : TypedStructCodec α) (fit : L.totalSize ≤ (w.b.acct i).data.size)
    (width : codec.size.toNat ≤ L.stride) {j : Nat} (hj : j < L.cap) :
    codec.readBytes (sliceBytes ((tx.commit t).acctOrEmpty (w.b.key i)).data (L.elemOff j) codec.size.toNat) =
      codec.read t (L.elemPtr (w.b.dataPtr i.val) j) := by
  rw [(post.written i wr).data_eq]
  exact (StructArrayLens.readElem_eq_readBytes_codec codec (w.arrayValid i L fit) hj width
    fun off h => byteArrayRead_readByteArray _ _ _ off (Nat.lt_of_lt_of_le h fit)).symm

end WireCommitPost

namespace WireBundle

variable (w : WireBundle tx T views s)

theorem dataLength (i : Fin n) : (T.slot i).dataLen.accepts (w.b.acct i).data.size = true := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem exactLength (i : Fin n) {k : Nat} (req : (T.slot i).dataLen = .exact k) :
    (w.b.acct i).data.size = k := by
  have h := w.dataLength i
  simpa only [req, DataLen.accepts, beq_iff_eq] using h

theorem minLength (i : Fin n) {k : Nat} (req : (T.slot i).dataLen = .min k) :
    k ≤ (w.b.acct i).data.size := by
  have h := w.dataLength i
  simpa only [req, DataLen.accepts, decide_eq_true_eq] using h

theorem ownerOf (i : Fin n) {owner : Pubkey} (req : (T.slot i).owner? = some owner) :
    (w.b.acct i).owner = owner := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp (by simpa only [req, Option.all_some] using h.1.1.1.1)).symm

theorem writableOf (i : Fin n) {wr : Bool} (req : (T.slot i).writable = some wr) :
    metaIsWritable tx.metas (w.b.key i) = wr := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp (by simpa only [req, Option.all_some] using h.1.1.2)).symm

theorem signerOf (i : Fin n) {sg : Bool} (req : (T.slot i).signer = some sg) :
    tx.signers.contains (w.b.key i) = sg := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp (by simpa only [req, Option.all_some] using h.1.2)).symm

theorem magicOf (i : Fin n) {m : UInt32} (req : (T.slot i).magic = some m) :
    4 ≤ (w.b.acct i).data.size ∧ byteArrayReadU32 (w.b.acct i).data 0 = m := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  have magic := h.2
  simp only [req, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at magic
  exact ⟨magic.1, magic.2.symm⟩

theorem splBalance_pre (i : Fin n) (fit : 72 ≤ (w.b.acct i).data.size) :
    splBalance s (w.b.slotPtr i.val) = (w.b.acct i).splAmount := by
  have rd := serializeTx_slot_readU64 tx.chain tx.metas tx.signers tx.ix tx.pid w.b.hB
    (Nat.lt_of_lt_of_le i.isLt w.b.hLen) (w.b.hNonDup i (w.canonical i)) 64 fit
  have same : splBalance s (w.b.slotPtr i.val) = splBalance tx.pre (w.b.slotPtr i.val) :=
    congrArg (fun st => splBalance st (w.b.slotPtr i.val)) w.parsed.state
  change splBalance w.b.sPre (w.b.slotPtr i.val) = (w.b.acct i).splAmount at rd
  exact same.trans ((splBalance_serializeTxWithCpi ..).trans rd)

theorem owner_pre (i : Fin n) : accOwner s (w.b.slotPtr i.val) = (w.b.acct i).owner := by
  have same := congrArg (fun st => accOwner st (w.b.slotPtr i.val)) w.parsed.state
  have pre : accOwner w.b.sPre (w.b.slotPtr i.val) = (w.b.acct i).owner := (w.b.slot_info (w.canonical i)).2.2.2.2.1
  exact same.trans ((serializeTxWithCpi_accOwner ..).trans pre)

theorem len_pre (i : Fin n) : (s.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size :=
  (congrArg (fun st : SvmState => (st.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat)
    w.parsed.state).trans (lenNat (tx := tx) w.b (w.canonical i))

/-- Slot geometry from a parsed table supplies all five account bounds at the call site. -/
def transferSlots (token src mint dst auth : Fin n) (ne : src ≠ dst) (id : w.b.key token = splTokenProgId) :
    TransferSlots w.b :=
  ⟨token, src, mint, dst, auth, w.canonical _, w.canonical _, w.canonical _, w.canonical _, w.canonical _, ne, id⟩

theorem transferContext (slots : TransferSlots w.b) :
    AgaveAuto.TransferContext s (w.b.slotPtr slots.token.val) (w.b.slotPtr slots.source.val)
      (w.b.slotPtr slots.mint.val) (w.b.slotPtr slots.destination.val) (w.b.slotPtr slots.authority.val) :=
  AgaveAuto.TransferContext.of_bundle (dirty := []) slots (fun x _ => congrFun w.mem_pre x)

end WireBundle

/-- Bridge committed account readback with the raw SPL balance field before and after a handler. -/
structure TokenCommitBridge (key : Pubkey) (slot : AccountView) (pre post : ChainAcct)
    (s t : SvmState) : Prop where
  postBalance : post.splAmount = splBalance t slot
  preBalance : splBalance s slot = pre.splAmount

namespace WireCommitPost

variable (w : WireBundle tx T views s) {dirty : List (Fin n)}

private theorem ofClean (clean : FrameAuto.CleanAccounts w.b dirty t)
    (read : ∀ i ∈ dirty, metaIsWritable tx.metas (w.b.key i) = true → SlotReadback w.b t i) :
    WireCommitPost w dirty t := by
  refine ⟨fun i wr => ?_, clean⟩
  by_cases hi : i ∈ dirty
  · exact read i hi wr
  have same := clean (w.b.key i) (fun mem => by
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
    exact w.key_ne (fun e : j = i => hi (e ▸ hj)) eq)
  have committed := commitTx_writable_at_slot tx.chain tx.metas tx.signers t wr
    (Nat.lt_of_lt_of_le i.isLt w.b.hLen) rfl (w.b.hNonDup i (w.canonical i))
  have account := Option.some.inj (committed.symm.trans (same.trans (w.lookup i)))
  apply readback_of_fields ⟨w.canonical i, wr⟩ (congrArg ChainAcct.owner account)
  have size := congrArg (fun a : ChainAcct => a.data.size) account
  simp only [readChainAcctFromSlot, readByteArray_size] at size
  exact size

/-- Reuse a composed handler frame, including existing signed-CPI commit theorems. -/
theorem ofFrame (frame : Frame w.b dirty t) : WireCommitPost w dirty t :=
  ofClean w frame.unchanged (fun i hi _ => frame.readback i hi)

/-- A signed call may write headers. Its effect must preserve the owner and length of touched writable slots. -/
theorem ofAccountWrites
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ w.b.inDirtySlots (dirty.map Fin.val) x → t.mem x = s.mem x)
    (headers : ∀ i ∈ dirty, metaIsWritable tx.metas (w.b.key i) = true →
      accOwner t (w.b.slotPtr i.val) = (w.b.acct i).owner ∧
      (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size) :
    WireCommitPost w dirty t :=
  ofClean w (fun k => accts_unchanged_of_slotFrame
    (fun x lo out => (frame x lo out).trans (congrFun w.mem_pre x)) (w.covers dirty) (key := k))
    (fun i hi wr => readback_of_fields ⟨w.canonical i, wr⟩ (headers i hi wr).1 (headers i hi wr).2)

open SplTransferAuto

/-- Lift the common signed/unsigned SPL postcondition, including self, delegate and native modes. -/
theorem ofSplTransfer {src dst : Fin n} {mint auth : AccountView} {amt : UInt64}
    (spl : SplTransferPostGen s t (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amt) :
    WireCommitPost w [src, dst] t := by
  have slotFrame := transfer_slotFrame (w.canonical src) (w.canonical dst) spl.frame
  apply ofClean w (fun k => accts_unchanged_of_slotFrame
    (fun x lo out => (slotFrame x lo out).trans (congrFun w.mem_pre x)) (w.covers [src, dst]) (key := k))
  intro i hi wr
  have aligned (j : Fin n) (owner : accOwner t (w.b.slotPtr j.val) = accOwner s (w.b.slotPtr j.val))
      (size : t.readU64 (w.b.slotPtr j.val + ABI.accDataLenOffset) =
        s.readU64 (w.b.slotPtr j.val + ABI.accDataLenOffset))
      (writable : metaIsWritable tx.metas (w.b.key j) = true) : SlotReadback w.b t j := by
    exact readback_of_fields ⟨w.canonical j, writable⟩ (owner.trans (w.owner_pre j))
      ((congrArg UInt64.toNat size).trans (w.len_pre j))
  rcases List.mem_cons.mp hi with eq | tail
  · subst i
    exact aligned src (spl.srcOwner.trans spl.pre.2.2.1.symm) (spl.srcLen.trans spl.pre.2.2.2.2.1.symm) wr
  · cases List.mem_singleton.mp tail
    exact aligned _ (spl.dstOwner.trans spl.pre.2.2.2.1.symm) (spl.dstLen.trans spl.pre.2.2.2.2.2.1.symm) wr

theorem readSplBalance {dirty : List (Fin n)} (post : WireCommitPost w dirty t) (i : Fin n)
    (wr : metaIsWritable tx.metas (w.b.key i) = true) (fit : 72 ≤ (w.b.acct i).data.size) :
    ((tx.commit t).acctOrEmpty (w.b.key i)).splAmount = splBalance t (w.b.slotPtr i.val) := by
  have read := post.written i wr
  unfold ChainAcct.splAmount
  rw [read.data_eq]
  have endBound := read.span_valid.2
  exact byteArrayReadU64_readByteArray _ _ _ _ fit (by omega)

theorem spl_balance_readback_after_commit {dirty : List (Fin n)} (post : WireCommitPost w dirty t)
    (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (fit : 72 ≤ (w.b.acct i).data.size) :
    TokenCommitBridge (w.b.key i) (w.b.slotPtr i.val) (w.b.acct i)
      ((tx.commit t).acctOrEmpty (w.b.key i)) s t := by
  exact ⟨WireCommitPost.readSplBalance w post i wr fit, w.splBalance_pre i fit⟩

theorem spl_conservation {src dst : Fin n} {mint auth : AccountView} {amt : UInt64}
    (spl : SplTransferPostGen s t (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amt) :
    ((tx.commit t).acctOrEmpty (w.b.key src)).splAmount.toNat +
      ((tx.commit t).acctOrEmpty (w.b.key dst)).splAmount.toNat
      = (w.b.acct src).splAmount.toNat + (w.b.acct dst).splAmount.toNat := by
  have post := ofSplTransfer w spl
  have transport (i : Fin n) (wr : s.mem (w.b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0)
      (len : s.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      ((tx.commit t).acctOrEmpty (w.b.key i)).splAmount = splBalance t (w.b.slotPtr i.val) ∧
        splBalance s (w.b.slotPtr i.val) = (w.b.acct i).splAmount := by
    have size := (congrArg UInt64.toNat len).symm.trans (w.len_pre i)
    have fit : 72 ≤ (w.b.acct i).data.size := size ▸ (by decide : 72 ≤ (165 : UInt64).toNat)
    have atView : s.mem (views i + ABI.accIsWritableOffset) ≠ 0 := w.cursor i ▸ wr
    exact ⟨WireCommitPost.readSplBalance w post i ((w.writable i).mp atView) fit, w.splBalance_pre i fit⟩
  obtain ⟨srcPost, srcPre⟩ := transport src spl.pre.1 spl.pre.2.2.2.2.1
  obtain ⟨dstPost, dstPre⟩ := transport dst spl.pre.2.1 spl.pre.2.2.2.2.2.1
  rw [srcPost, dstPost, ← srcPre, ← dstPre]
  exact spl.effect.conserves

end WireCommitPost

/-- Signed change of a key-indexed observable on a finite accounting domain. -/
def ChainAccountDelta (c c' : Chain) (f : Pubkey → Option ChainAcct → Int) (keys : List Pubkey) : Int :=
  (keys.map (fun k => f k (c'.accts k))).sum - (keys.map (fun k => f k (c.accts k))).sum

/-- Only dirty keys contribute to the delta, in any order and with the domain's original multiplicities. -/
theorem sum_delta_lift {w : WireBundle tx T views s} {dirty : List (Fin n)} (post : WireCommitPost w dirty t)
    (f : Pubkey → Option ChainAcct → Int) (keys : List Pubkey) :
    ChainAccountDelta tx.chain (tx.commit t) f keys =
      ChainAccountDelta tx.chain (tx.commit t) f (keys.filter (dirtyKeys w.b dirty).contains) := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    unfold ChainAccountDelta at *
    by_cases mem : k ∈ dirtyKeys w.b dirty
    · simp only [List.filter_cons_of_pos (List.contains_iff_mem.mpr mem), List.map_cons, List.sum_cons]
      omega
    · have no : ¬ (dirtyKeys w.b dirty).contains k = true := mem ∘ List.contains_iff_mem.mp
      simp only [List.filter_cons_of_neg no, List.map_cons, List.sum_cons, post.unchanged k mem]
      omega

theorem sum_invariant_lift {w : WireBundle tx T views s} {dirty : List (Fin n)} (post : WireCommitPost w dirty t)
    (f : Pubkey → Option ChainAcct → Int) (keys : List Pubkey)
    (balanced : ChainAccountDelta tx.chain (tx.commit t) f (keys.filter (dirtyKeys w.b dirty).contains) = 0) :
    (keys.map (fun k => f k ((tx.commit t).accts k))).sum = (keys.map (fun k => f k (tx.chain.accts k))).sum := by
  exact Int.sub_eq_zero.mp ((sum_delta_lift post f keys).trans balanced)

/-- The bundle argument distinguishes this tactic from WireAuto's existing zero-argument tactic. -/
macro "svm_wire_commit" ppSpace colGt w:term : tactic => `(tactic| first
  | exact WireCommitPost.ofStepFrame $w (by assumption)
  | exact WireCommitPost.ofMemStackOr $w (by assumption)
  | exact WireCommitPost.ofSplTransfer $w (by assumption)
  | exact WireCommitPost.ofFrame $w (by assumption)
  | exact WireCommitPost.ofAccountWrites $w (by assumption) (by assumption)
  | exact WireCommitPost.ofWritesWithin $w (by assumption) (by assumption)
  | exact WireCommitPost.ofDataWrites $w (by assumption) (by assumption))

-- Infer the bundle from the new goal and leave other goals to the original WireAuto elaborator.
open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| svm_wire_commit) => withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    unless target.isAppOfArity ``WireCommitPost 8 do throwUnsupportedSyntax
    let wire ← Term.exprToSyntax (target.getArg! 5)
    evalTactic (← `(tactic| svm_wire_commit $wire))

/-- SPL token units, with zero contribution from missing accounts. -/
def tokenUnits (k : Pubkey) (a : Option ChainAcct) : Int :=
  (a.getD (emptyChainAcct k)).splAmount.toNat

theorem tokenUnits_lookup (c : Chain) (k : Pubkey) : tokenUnits k (c.accts k) = (c.acctOrEmpty k).splAmount.toNat := by
  unfold tokenUnits Chain.acctOrEmpty
  cases c.accts k <;> rfl

/-- A finite ledger containing the debit and credit once may interleave arbitrarily many clean keys. -/
theorem spl_sum_lift (w : WireBundle tx T views s) {src dst : Fin n} {mint auth : AccountView} {amt : UInt64}
    (spl : SplTransferAuto.SplTransferPostGen s t (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amt)
    (keys : List Pubkey)
    (domain : keys.filter (dirtyKeys w.b [src, dst]).contains = [w.b.key src, w.b.key dst]) :
    (keys.map (fun k => tokenUnits k ((tx.commit t).accts k))).sum =
      (keys.map (fun k => tokenUnits k (tx.chain.accts k))).sum := by
  apply sum_invariant_lift (WireCommitPost.ofSplTransfer w spl)
  rw [domain]
  have balance := congrArg Int.ofNat (WireCommitPost.spl_conservation w spl)
  simp only [ChainAccountDelta, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.add_zero, tokenUnits_lookup]
  exact Int.sub_eq_zero.mpr balance

/-! ## Prefix bundles: `n` checked leading accounts followed by unchecked trailing accounts -/

/-- Require at least `n` accounts, then walk only the first `n` cursors. Later accounts stay unparsed. -/
def parseAccountsPrefix (T : WireSlotTable n) (input : Ptr) : SolanaM (Fin n → AccountView) := do
  let count ← Input.numAccounts input
  SolanaM.require (decide (n ≤ count.toNat)) Err.invalidAccountData
  walk T.noDup T.slot (Input.firstAccount input)

/-- `Parsed` with a lower bound on the account count. Nothing is recorded about accounts past the prefix. -/
structure PrefixParsed (tx : WireInput) (T : WireSlotTable n) (views : Fin n → AccountView) (s : SvmState) :
    Prop where
  count : n ≤ tx.metas.length
  state : s = tx.pre
  cursor : ∀ i, views i = accPtr ACC_MEM_LO (txAccSpecs tx.chain tx.metas tx.signers) i.val
  marker : ∀ i, T.noDup = true → tx.pre.mem (views i) = ABI.nonDupMarker
  header : ∀ i, (T.slot i).header tx.pre (views i) = true

theorem Parsed.toPrefix (parsed : Parsed tx T views s) : PrefixParsed tx T views s :=
  ⟨Nat.le_of_eq parsed.count, parsed.state, parsed.cursor, parsed.marker, parsed.header⟩

theorem parseAccountsPrefix_ok (bounds : tx.Bounds)
    (run : parseAccountsPrefix T ACC_MEM_LO tx.pre = .ok views s) : PrefixParsed tx T views s := by
  have valid := serializeTxWithCpi_valid_input_of_bounds tx.chain tx.metas tx.signers tx.ix tx.pid tx.cpi bounds
  obtain ⟨count, _, read, rest⟩ := (bind_ok_iff ..).mp run
  cases read
  obtain ⟨⟨⟩, _, guard, walkRun⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨hcount, rfl⟩ := (require_ok_iff ..).mp guard
  have le := of_decide_eq_true hcount
  have small : tx.metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt bounds.1 (by decide)
  rw [valid.numAccsEq, txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at le
  have first : accPtr ACC_MEM_LO (txAccSpecs tx.chain tx.metas tx.signers) 0 = Input.firstAccount ACC_MEM_LO := by
    unfold accPtr Input.firstAccount
    cases txAccSpecs tx.chain tx.metas tx.signers with
    | nil => exact u64_add_0 _
    | cons _ _ => exact u64_add_0 _
  rw [← first] at walkRun
  obtain ⟨state, facts⟩ := walk_ok valid (by simpa only [txAccSpecs_length, Nat.zero_add] using le) walkRun
  exact ⟨le, state, fun i => by simpa using (facts i).1, fun i => (facts i).2.1, fun i => (facts i).2.2⟩

/-- Adapt a handler that reads its own prefix cursors and header guards after an `n ≤ count` check. -/
theorem PrefixParsed.ofCursors (bounds : tx.Bounds) (count : n ≤ tx.metas.length) (state : s = tx.pre)
    (cursors : ∀ i : Fin n, cursorAt ACC_MEM_LO i.val tx.pre = .ok (views i) s)
    (marker : ∀ i, T.noDup = true → tx.pre.mem (views i) = ABI.nonDupMarker)
    (header : ∀ i, (T.slot i).header tx.pre (views i) = true) : PrefixParsed tx T views s := by
  refine ⟨count, state, fun i => ?_, marker, header⟩
  have valid := serializeTxWithCpi_valid_input_of_bounds tx.chain tx.metas tx.signers tx.ix tx.pid tx.cpi bounds
  have fit : i.val ≤ (txAccSpecs tx.chain tx.metas tx.signers).length := by
    rw [txAccSpecs_length]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le i.isLt count)
  exact (SvmStep.ok.inj ((cursors i).symm.trans (valid.cursorAt_valid i.val fit))).1

private theorem firstKey_nonDup (c : Chain) (all : List TxAccMeta) (signers : List Pubkey) :
    ∀ (ms : List TxAccMeta) (seenRev : List Pubkey) (j : Nat) (hj : j < ms.length),
      (ms[j]'hj).key ∉ seenRev → (∀ i (hi : i < j), (ms[i]'(Nat.lt_trans hi hj)).key ≠ (ms[j]'hj).key) →
      ((txAccSpecsAux c all signers seenRev ms)[j]'(Nat.lt_of_lt_of_eq hj
        (txAccSpecsAux_length c all signers ms seenRev).symm)).isDup = false := by
  intro ms
  induction ms with
  | nil => exact fun _ _ hj => absurd hj (Nat.not_lt_zero _)
  | cons m rest ih =>
    intro seenRev j hj fresh first
    cases j with
    | zero =>
      dsimp only [txAccSpecsAux, List.getElem_cons_zero]
      rw [findKeyIdx_eq_none_of_forall_ne m.key seenRev.reverse
        fun x hx eq => fresh (eq ▸ List.mem_reverse.mp hx)]
      rfl
    | succ j =>
      dsimp only [txAccSpecsAux, List.getElem_cons_succ]
      refine ih (m.key :: seenRev) j (Nat.lt_of_succ_lt_succ hj) (fun mem => ?_)
        fun i hi => first (i + 1) (Nat.succ_lt_succ hi)
      rcases List.mem_cons.mp mem with eq | old
      · exact first 0 (Nat.zero_lt_succ j) eq.symm
      · exact fresh old

/-- Distinct keys inside the prefix make every prefix slot canonical, whatever follows it. -/
theorem prefix_nonDup_of_nodup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) {n : Nat}
    (keys : ((metas.take n).map TxAccMeta.key).Nodup) {j : Nat} (hn : j < n) (hj : j < metas.length) :
    ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj (txAccSpecs_length c metas signers).symm)).isDup =
      false := by
  refine firstKey_nonDup c metas signers metas [] j hj List.not_mem_nil fun i hi eq => ?_
  have len : ((metas.take n).map TxAccMeta.key).length = min n metas.length := by
    rw [List.length_map, List.length_take]
  have at_ (k : Nat) (hk : k < n) (hk' : k < metas.length) :
      ((metas.take n).map TxAccMeta.key)[k]'(by omega) = (metas[k]'hk').key := by
    rw [List.getElem_map, List.getElem_take]
  exact List.pairwise_iff_getElem.mp keys i j (by omega) (by omega) hi
    ((at_ i (by omega) (by omega)).trans (eq.trans (at_ j hn hj).symm))

/-- The pre-run facts of a handler that checks `n` leading accounts and tolerates any trailing ones. -/
structure PrefixWireBundle (tx : WireInput) (T : WireSlotTable n) (views : Fin n → AccountView) (s : SvmState) where
  b : tx.Slots n
  parsed : PrefixParsed tx T views s
  canonical : ∀ i, b.nonDup i = true
  source : ∀ i, tx.chain.acctOrEmpty (b.key i) = b.acct i
  lookup : ∀ i, (T.slot i).allowMissing = false → tx.chain.accts (b.key i) = some (b.acct i)
  checked : ∀ i, (T.slot i).accepts (b.acct i).owner (b.acct i).data.size
    (metaIsWritable tx.metas (b.key i)) (tx.signers.contains (b.key i)) (byteArrayReadU32 (b.acct i).data 0)

/-- An exact-count bundle is a prefix bundle with no trailing accounts. -/
def WireBundle.toPrefix (w : WireBundle tx T views s) : PrefixWireBundle tx T views s :=
  ⟨w.b, w.parsed.toPrefix, w.canonical, fun _ => rfl, fun i _ => w.lookup i, w.checked⟩

namespace PrefixWireBundle

/-- With marker checks disabled, only the keys of the first `n` metas must be distinct. -/
def ofParsed (bounds : tx.Bounds) (parsed : PrefixParsed tx T views s)
    (present : PrefixPresenceEvidence tx T := by svm_prefix_presence)
    (keys : T.noDup = false → ((tx.metas.take n).map TxAccMeta.key).Nodup := by exact fun h => nomatch h) :
    PrefixWireBundle tx T views s := by
  let b : tx.Slots n := {
    hB := bounds
    hLen := parsed.count
    hNonDup := fun i _ => by
      cases h : T.noDup with
      | false =>
        exact prefix_nonDup_of_nodup tx.chain tx.metas tx.signers (keys h) i.isLt
          (Nat.lt_of_lt_of_le i.isLt parsed.count)
      | true =>
        exact nonDup_of_marker_on_validInput
          (serializeTxWithCpi_valid_input_of_bounds tx.chain tx.metas tx.signers tx.ix tx.pid tx.cpi bounds)
          _ ((parsed.cursor i) ▸ parsed.marker i h) }
  have checked (i : Fin n) := (chainHeader (tx := tx) b i rfl (T.slot i)).symm.trans
    ((parsed.cursor i) ▸ parsed.header i)
  refine ⟨b, parsed, fun _ => rfl, fun _ => rfl, fun i => ?_, checked⟩
  cases h : tx.chain.accts (b.key i) with
  | some _ =>
    intro _
    exact congrArg some (TxCommitAuto.acctOrEmpty_eq h).symm
  | none =>
    have zero : b.acct i = emptyChainAcct (b.key i) := by
      change tx.chain.acctOrEmpty _ = _
      simp only [Chain.acctOrEmpty, h]
      rfl
    have check := checked i
    rw [zero] at check
    intro need
    exact (present i (Nat.lt_of_lt_of_le i.isLt b.hLen) need check h).elim

def ofParse (bounds : tx.Bounds) (run : parseAccountsPrefix T ACC_MEM_LO tx.pre = .ok views s)
    (present : PrefixPresenceEvidence tx T := by svm_prefix_presence)
    (keys : T.noDup = false → ((tx.metas.take n).map TxAccMeta.key).Nodup := by exact fun h => nomatch h) :
    PrefixWireBundle tx T views s :=
  ofParsed bounds (parseAccountsPrefix_ok bounds run) present keys

end PrefixWireBundle

/-! ## Strict fixed-cursor parsers -/

/-- The remaining views of a fixed-cursor parser: each one is the next cursor of its predecessor and
carries the non-duplicate marker. -/
def StrictWalk (st : SvmState) : AccountView → List AccountView → Prop
  | _, [] => True
  | c, a :: rest => AccountView.nextCursor c st = .ok a st ∧ st.mem a = ABI.nonDupMarker ∧ StrictWalk st a rest

/-- Views produced by `Input.parseStrictN`, or by any hand-written `Input.firstAccount` /
`AccountView.nextCursor` chain, together with the handler's own header checks. Nothing forces the handler
through `parseAccountsPrefix`. -/
structure StrictParseAdapter (tx : WireInput) (T : WireSlotTable n) (views : Fin n → AccountView)
    (s : SvmState) : Prop where
  count : n ≤ (tx.pre.readU64 ACC_MEM_LO).toNat
  state : s = tx.pre
  first : ∀ h : 0 < n, views ⟨0, h⟩ = Input.firstAccount ACC_MEM_LO
  next : ∀ (i : Nat) (h : i + 1 < n),
    AccountView.nextCursor (views ⟨i, Nat.lt_of_succ_lt h⟩) tx.pre = .ok (views ⟨i + 1, h⟩) tx.pre
  marker : ∀ i, T.noDup = true → tx.pre.mem (views i) = ABI.nonDupMarker
  header : ∀ i, (T.slot i).header tx.pre (views i) = true

namespace StrictParseAdapter

/-- The views of a tuple parser as a function of the slot index. `pack [a0, a1] 1` reduces to `a1`. -/
abbrev pack (l : List AccountView) : Fin l.length → AccountView := l.get

/-- The count read from the input header bounds the meta list, and the cursor chain is the Agave one. -/
theorem toPrefixParsed (bounds : tx.Bounds) (a : StrictParseAdapter tx T views s) :
    PrefixParsed tx T views s := by
  have valid := serializeTxWithCpi_valid_input_of_bounds tx.chain tx.metas tx.signers tx.ix tx.pid tx.cpi bounds
  have small : tx.metas.length < 2 ^ 64 := Nat.lt_of_le_of_lt bounds.1 (by decide)
  have count := a.count
  rw [valid.numAccsEq, txAccSpecs_length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at count
  have start : accPtr ACC_MEM_LO (txAccSpecs tx.chain tx.metas tx.signers) 0 = Input.firstAccount ACC_MEM_LO := by
    unfold accPtr Input.firstAccount
    cases txAccSpecs tx.chain tx.metas tx.signers with
    | nil => exact u64_add_0 _
    | cons _ _ => exact u64_add_0 _
  have cursor : ∀ (i : Nat) (h : i < n),
      views ⟨i, h⟩ = accPtr ACC_MEM_LO (txAccSpecs tx.chain tx.metas tx.signers) i := by
    intro i
    induction i with
    | zero => exact fun h => (a.first h).trans start.symm
    | succ i ih =>
      intro h
      have step := a.next i h
      rw [ih (Nat.lt_of_succ_lt h), valid.nextCursor_at (by
        rw [txAccSpecs_length]
        omega)] at step
      exact (SvmStep.ok.inj step).1.symm
  exact ⟨count, a.state, fun i => cursor i.val i.isLt, a.marker, a.header⟩

private theorem walk_next {st : SvmState} : ∀ {c : AccountView} {l : List AccountView}, StrictWalk st c l →
    ∀ (i : Nat) (h : i + 1 < (c :: l).length),
      AccountView.nextCursor ((c :: l)[i]'(Nat.lt_of_succ_lt h)) st = .ok ((c :: l)[i + 1]'h) st
  | _, _ :: _, walk, 0, _ => walk.1
  | _, _ :: _, walk, i + 1, h => walk_next walk.2.2 i (Nat.lt_of_succ_lt_succ h)

private theorem walk_marker {st : SvmState} : ∀ {c : AccountView} {l : List AccountView},
    st.mem c = ABI.nonDupMarker → StrictWalk st c l →
    ∀ (i : Nat) (h : i < (c :: l).length), st.mem ((c :: l)[i]'h) = ABI.nonDupMarker
  | _, _, mark, _, 0, _ => mark
  | _, _ :: _, _, walk, i + 1, h => walk_marker walk.2.1 walk.2.2 i (Nat.lt_of_succ_lt_succ h)

/-- A tuple of views, listed in order, whose head is the first account and whose tail is a strict walk. -/
theorem ofWalk (a0 : AccountView) (rest : List AccountView) {T : WireSlotTable (a0 :: rest).length}
    (state : s = tx.pre) (count : (a0 :: rest).length ≤ (tx.pre.readU64 ACC_MEM_LO).toNat)
    (first : a0 = Input.firstAccount ACC_MEM_LO) (mark : tx.pre.mem a0 = ABI.nonDupMarker)
    (walk : StrictWalk tx.pre a0 rest)
    (header : ∀ i, (T.slot i).header tx.pre (pack (a0 :: rest) i) = true) :
    StrictParseAdapter tx T (pack (a0 :: rest)) s :=
  ⟨count, state, fun _ => first, walk_next walk, fun i _ => walk_marker mark walk i.val i.isLt, header⟩

private theorem nextCursor_bind {c : AccountView} {f : AccountView → SolanaM β} {st st' : SvmState} {r : β} :
    (AccountView.nextCursor c >>= f) st = .ok r st' ↔
      ∃ b, AccountView.nextCursor c st = .ok b st ∧ f b st = .ok r st' := by
  constructor
  · intro h
    obtain ⟨b, u, step, rest⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := SvmStep.ok.inj ((AccountView.nextCursor_exact c st).symm.trans step)
    exact ⟨b, step, rest⟩
  · rintro ⟨b, step, rest⟩
    exact (bind_ok_iff ..).mpr ⟨b, st, step, rest⟩

private theorem numAccounts_bind {p : Ptr} {f : UInt64 → SolanaM β} {st st' : SvmState} {r : β} :
    (Input.numAccounts p >>= f) st = .ok r st' ↔ f (st.readU64 p) st = .ok r st' := Iff.rfl

private theorem require_bind {c : Bool} {e : UInt64} {f : Unit → SolanaM β} {st st' : SvmState} {r : β} :
    (SolanaM.require c e >>= f) st = .ok r st' ↔ c = true ∧ f () st = .ok r st' := by
  constructor
  · intro h
    obtain ⟨⟨⟩, u, step, rest⟩ := (bind_ok_iff ..).mp h
    obtain ⟨ok, rfl⟩ := (require_ok_iff ..).mp step
    exact ⟨ok, rest⟩
  · rintro ⟨ok, rest⟩
    exact (bind_ok_iff ..).mpr ⟨(), st, (require_ok_iff ..).mpr ⟨ok, rfl⟩, rest⟩

private theorem nonDup_bind {c : AccountView} {e : UInt64} {f : Unit → SolanaM β} {st st' : SvmState} {r : β} :
    (AccountView.requireNonDup c e >>= f) st = .ok r st' ↔
      st.mem c = ABI.nonDupMarker ∧ f () st = .ok r st' := by
  constructor
  · intro h
    obtain ⟨⟨⟩, u, step, rest⟩ := (bind_ok_iff ..).mp h
    obtain ⟨ok, rfl⟩ := (AccountView.requireNonDup_ok_iff ..).mp step
    exact ⟨ok, rest⟩
  · rintro ⟨ok, rest⟩
    exact (bind_ok_iff ..).mpr ⟨(), st, (AccountView.requireNonDup_ok_iff ..).mpr ⟨ok, rfl⟩, rest⟩

theorem ofParseStrict1 {T : WireSlotTable 1} {a0 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {err : UInt64} (run : Input.parseStrict1 ACC_MEM_LO err tx.pre = .ok (a0, ix, pid) s)
    (header : ∀ i, (T.slot i).header tx.pre (pack [a0] i) = true) :
    StrictParseAdapter tx T (pack [a0]) s := by
  have state := (Input.parseStrict1_sound (h := run)).1
  subst state
  obtain ⟨⟨b0, _, _⟩, _, parse, checks⟩ := (bind_ok_iff ..).mp run
  simp only [Input.parse1, numAccounts_bind, require_bind, nextCursor_bind] at parse
  simp only [nonDup_bind] at checks
  obtain ⟨count, _, _, rest⟩ := parse
  obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp rest
  cases tail
  obtain ⟨m0, done⟩ := checks
  cases done
  refine ofWalk _ [] (T := T) rfl ?_ rfl m0 ?_ header
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
  · exact trivial

theorem ofParseStrict2 {T : WireSlotTable 2} {a0 a1 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {err : UInt64} (run : Input.parseStrict2 ACC_MEM_LO err tx.pre = .ok (a0, a1, ix, pid) s)
    (header : ∀ i, (T.slot i).header tx.pre (pack [a0, a1] i) = true) :
    StrictParseAdapter tx T (pack [a0, a1]) s := by
  have state := (Input.parseStrict2_sound (h := run)).1
  subst state
  obtain ⟨⟨b0, b1, _, _⟩, _, parse, checks⟩ := (bind_ok_iff ..).mp run
  simp only [Input.parse2, numAccounts_bind, require_bind, nextCursor_bind] at parse
  simp only [nonDup_bind] at checks
  obtain ⟨count, _, n0, _, _, rest⟩ := parse
  obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp rest
  cases tail
  obtain ⟨m0, m1, done⟩ := checks
  cases done
  refine ofWalk _ [a1] (T := T) rfl ?_ rfl m0 ?_ header
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
  · exact ⟨n0, m1, trivial⟩

theorem ofParseStrict3 {T : WireSlotTable 3} {a0 a1 a2 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {err : UInt64} (run : Input.parseStrict3 ACC_MEM_LO err tx.pre = .ok (a0, a1, a2, ix, pid) s)
    (header : ∀ i, (T.slot i).header tx.pre (pack [a0, a1, a2] i) = true) :
    StrictParseAdapter tx T (pack [a0, a1, a2]) s := by
  have state := (Input.parseStrict3_sound (h := run)).1
  subst state
  obtain ⟨⟨b0, b1, b2, _, _⟩, _, parse, checks⟩ := (bind_ok_iff ..).mp run
  simp only [Input.parse3, numAccounts_bind, require_bind, nextCursor_bind] at parse
  simp only [nonDup_bind] at checks
  obtain ⟨count, _, n0, _, n1, _, _, rest⟩ := parse
  obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp rest
  cases tail
  obtain ⟨m0, m1, m2, done⟩ := checks
  cases done
  refine ofWalk _ [a1, a2] (T := T) rfl ?_ rfl m0 ?_ header
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
  · exact ⟨n0, m1, n1, m2, trivial⟩

theorem ofParseStrict4 {T : WireSlotTable 4} {a0 a1 a2 a3 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {err : UInt64} (run : Input.parseStrict4 ACC_MEM_LO err tx.pre = .ok (a0, a1, a2, a3, ix, pid) s)
    (header : ∀ i, (T.slot i).header tx.pre (pack [a0, a1, a2, a3] i) = true) :
    StrictParseAdapter tx T (pack [a0, a1, a2, a3]) s := by
  have state := (Input.parseStrict4_sound (h := run)).1
  subst state
  obtain ⟨⟨b0, b1, b2, b3, _, _⟩, _, parse, checks⟩ := (bind_ok_iff ..).mp run
  simp only [Input.parse4, numAccounts_bind, require_bind, nextCursor_bind] at parse
  simp only [nonDup_bind] at checks
  obtain ⟨count, _, n0, _, n1, _, n2, _, _, rest⟩ := parse
  obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp rest
  cases tail
  obtain ⟨m0, m1, m2, m3, done⟩ := checks
  cases done
  refine ofWalk _ [a1, a2, a3] (T := T) rfl ?_ rfl m0 ?_ header
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
  · exact ⟨n0, m1, n1, m2, n2, m3, trivial⟩

theorem ofParseStrict5 {T : WireSlotTable 5} {a0 a1 a2 a3 a4 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {err : UInt64} (run : Input.parseStrict5 ACC_MEM_LO err tx.pre = .ok (a0, a1, a2, a3, a4, ix, pid) s)
    (header : ∀ i, (T.slot i).header tx.pre (pack [a0, a1, a2, a3, a4] i) = true) :
    StrictParseAdapter tx T (pack [a0, a1, a2, a3, a4]) s := by
  have state := (Input.parseStrict5_sound (h := run)).1
  subst state
  obtain ⟨⟨b0, b1, b2, b3, b4, _, _⟩, _, parse, checks⟩ := (bind_ok_iff ..).mp run
  simp only [Input.parse5, numAccounts_bind, require_bind, nextCursor_bind] at parse
  simp only [nonDup_bind] at checks
  obtain ⟨count, _, n0, _, n1, _, n2, _, n3, _, _, rest⟩ := parse
  obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp rest
  cases tail
  obtain ⟨m0, m1, m2, m3, m4, done⟩ := checks
  cases done
  refine ofWalk _ [a1, a2, a3, a4] (T := T) rfl ?_ rfl m0 ?_ header
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
  · exact ⟨n0, m1, n1, m2, n2, m3, n3, m4, trivial⟩

theorem ofParseStrict6 {T : WireSlotTable 6} {a0 a1 a2 a3 a4 a5 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {err : UInt64} (run : Input.parseStrict6 ACC_MEM_LO err tx.pre = .ok (a0, a1, a2, a3, a4, a5, ix, pid) s)
    (header : ∀ i, (T.slot i).header tx.pre (pack [a0, a1, a2, a3, a4, a5] i) = true) :
    StrictParseAdapter tx T (pack [a0, a1, a2, a3, a4, a5]) s := by
  have state := (Input.parseStrict6_sound (h := run)).1
  subst state
  obtain ⟨⟨b0, b1, b2, b3, b4, b5, _, _⟩, _, parse, checks⟩ := (bind_ok_iff ..).mp run
  simp only [Input.parse6, numAccounts_bind, require_bind, nextCursor_bind] at parse
  simp only [nonDup_bind] at checks
  obtain ⟨count, _, n0, _, n1, _, n2, _, n3, _, n4, _, _, rest⟩ := parse
  obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp rest
  cases tail
  obtain ⟨m0, m1, m2, m3, m4, m5, done⟩ := checks
  cases done
  refine ofWalk _ [a1, a2, a3, a4, a5] (T := T) rfl ?_ rfl m0 ?_ header
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
  · exact ⟨n0, m1, n1, m2, n2, m3, n3, m4, n4, m5, trivial⟩

theorem ofParseStrict7 {T : WireSlotTable 7} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {err : UInt64} (run : Input.parseStrict7 ACC_MEM_LO err tx.pre = .ok (a0, a1, a2, a3, a4, a5, a6, ix, pid) s)
    (header : ∀ i, (T.slot i).header tx.pre (pack [a0, a1, a2, a3, a4, a5, a6] i) = true) :
    StrictParseAdapter tx T (pack [a0, a1, a2, a3, a4, a5, a6]) s := by
  have state := (Input.parseStrict7_sound (h := run)).1
  subst state
  obtain ⟨⟨b0, b1, b2, b3, b4, b5, b6, _, _⟩, _, parse, checks⟩ := (bind_ok_iff ..).mp run
  simp only [Input.parse7, numAccounts_bind, require_bind, nextCursor_bind] at parse
  simp only [nonDup_bind] at checks
  obtain ⟨count, _, n0, _, n1, _, n2, _, n3, _, n4, _, n5, _, _, rest⟩ := parse
  obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp rest
  cases tail
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, done⟩ := checks
  cases done
  refine ofWalk _ [a1, a2, a3, a4, a5, a6] (T := T) rfl ?_ rfl m0 ?_ header
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
  · exact ⟨n0, m1, n1, m2, n2, m3, n3, m4, n4, m5, n5, m6, trivial⟩

theorem ofParseStrict8 {T : WireSlotTable 8} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ix : LeanSVM.ByteSlice}
    {pid : Ptr} {err : UInt64}
    (run : Input.parseStrict8 ACC_MEM_LO err tx.pre = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, pid) s)
    (header : ∀ i, (T.slot i).header tx.pre (pack [a0, a1, a2, a3, a4, a5, a6, a7] i) = true) :
    StrictParseAdapter tx T (pack [a0, a1, a2, a3, a4, a5, a6, a7]) s := by
  have state := (Input.parseStrict8_sound (h := run)).1
  subst state
  obtain ⟨⟨b0, b1, b2, b3, b4, b5, b6, b7, _, _⟩, _, parse, checks⟩ := (bind_ok_iff ..).mp run
  simp only [Input.parse8, numAccounts_bind, require_bind, nextCursor_bind] at parse
  simp only [nonDup_bind] at checks
  obtain ⟨count, _, n0, _, n1, _, n2, _, n3, _, n4, _, n5, _, n6, _, _, rest⟩ := parse
  obtain ⟨_, _, _, tail⟩ := (bind_ok_iff ..).mp rest
  cases tail
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, done⟩ := checks
  cases done
  refine ofWalk _ [a1, a2, a3, a4, a5, a6, a7] (T := T) rfl ?_ rfl m0 ?_ header
  · exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true count)
  · exact ⟨n0, m1, n1, m2, n2, m3, n3, m4, n4, m5, n5, m6, n6, m7, trivial⟩

end StrictParseAdapter

/-- Bridge a strict fixed-cursor parse straight into a prefix bundle. -/
def PrefixWireBundle.ofStrictN (bounds : tx.Bounds) (adapter : StrictParseAdapter tx T views s)
    (present : PrefixPresenceEvidence tx T := by svm_prefix_presence)
    (keys : T.noDup = false → ((tx.metas.take n).map TxAccMeta.key).Nodup := by exact fun h => nomatch h) :
    PrefixWireBundle tx T views s :=
  ofParsed bounds (adapter.toPrefixParsed bounds) present keys

macro "svm_wire_extract_prefix" : tactic => `(tactic| first
  | exact PrefixWireBundle.ofParse (by assumption) (by assumption)
      (by svm_prefix_presence) (by first | assumption | exact fun h => nomatch h)
  | exact PrefixWireBundle.ofParsed (by assumption) (by assumption)
      (by svm_prefix_presence) (by first | assumption | exact fun h => nomatch h)
  | exact PrefixWireBundle.ofStrictN (by assumption) (by assumption)
      (by svm_prefix_presence) (by first | assumption | exact fun h => nomatch h))

namespace PrefixWireBundle

variable (w : PrefixWireBundle tx T views s)

theorem cursor (i : Fin n) : views i = w.b.slotPtr i.val := w.parsed.cursor i

theorem data_cursor (i : Fin n) : AccountView.dataPtr (views i) = w.b.dataPtr i.val :=
  congrArg AccountView.dataPtr (w.cursor i)

theorem key_pre (i : Fin n) : accKey s (views i) = w.b.key i := by
  rw [w.cursor i]
  have same := congrArg (fun st => accKey st (w.b.slotPtr i.val)) w.parsed.state
  have key : accKey w.b.sPre (w.b.slotPtr i.val) = w.b.key i := (w.b.slot_info (w.canonical i)).2.2.2.1
  exact same.trans ((serializeTxWithCpi_accKey ..).trans key)

theorem acctOrEmpty_pre (i : Fin n) : tx.chain.acctOrEmpty (w.b.key i) = w.b.acct i :=
  w.source i

theorem present (i : Fin n) (need : (T.slot i).allowMissing = false) :
    tx.chain.accts (w.b.key i) ≠ none := by
  intro missing
  rw [w.lookup i need] at missing
  cases missing

theorem stableOfTable (i : Fin n)
    (stable : (T.slot i).allowMissing = false ∨ (T.slot i).writable = some false) :
    tx.chain.accts (w.b.key i) ≠ none ∨ metaIsWritable tx.metas (w.b.key i) = false := by
  rcases stable with need | ro
  · exact Or.inl (w.present i need)
  · have h := w.checked i
    simp only [SlotReq.accepts, Bool.and_eq_true] at h
    have wr : metaIsWritable tx.metas (w.b.key i) = false := by
      exact (beq_iff_eq.mp (by simpa only [ro, Option.all_some] using h.1.1.2)).symm
    exact Or.inr wr

theorem key_ne {i j : Fin n} (ne : i ≠ j) : w.b.key i ≠ w.b.key j :=
  w.b.key_ne ne (w.canonical i) (w.canonical j)

theorem sizeNat (i : Fin n) : (UInt64.ofNat (w.b.acct i).data.size).toNat = (w.b.acct i).data.size := by
  have info := w.b.slot_info (w.canonical i)
  exact Nat.mod_eq_of_lt (by omega)

theorem dataSpan (i : Fin n) : SpanValid (w.b.dataPtr i.val) (UInt64.ofNat (w.b.acct i).data.size) :=
  (w.b.slot_spanValid (w.canonical i)).1

theorem fitSpan (i : Fin n) {width : UInt64} (fit : width.toNat ≤ (w.b.acct i).data.size) :
    SpanValid (w.b.dataPtr i.val) width :=
  SpanValid.mono (by rwa [w.sizeNat i]) (w.dataSpan i)

theorem keySpan (i : Fin n) : SpanValid (AccountView.keyPtr (w.b.slotPtr i.val)) 32 :=
  w.b.keyPtr_spanValid (w.canonical i)

theorem data_disjoint {i j : Fin n} (ne : i ≠ j) {a b : UInt64}
    (ha : a.toNat ≤ (w.b.acct i).data.size) (hb : b.toNat ≤ (w.b.acct j).data.size) :
    spansDisjoint (w.b.dataPtr i.val) a (w.b.dataPtr j.val) b :=
  w.b.lift_disj_data ne (w.canonical i) (w.canonical j) ha hb

theorem data_apart {i j : Fin n} (ne : i ≠ j) :
    spansDisjoint (w.b.dataPtr i.val) (UInt64.ofNat (w.b.acct i).data.size)
      (w.b.dataPtr j.val) (UInt64.ofNat (w.b.acct j).data.size) :=
  w.data_disjoint ne (Nat.le_of_eq (w.sizeNat i)) (Nat.le_of_eq (w.sizeNat j))

include w in
theorem initial : MemStackOr tx.pre s (fun _ => False) :=
  w.parsed.state ▸ MemStackOr.refl tx.pre _

include w in
theorem room {k : Nat} (fits : k ≤ STACK_MEM_HI.toNat) : StackRoom s k :=
  w.parsed.state ▸ (show StackRoom tx.pre k from ⟨fits, Nat.le_refl _⟩)

theorem mem_pre : s.mem = w.b.sPre.mem := (congrArg SvmState.mem w.parsed.state).trans rfl

theorem signer (i : Fin n) : s.mem (views i + ABI.accIsSignerOffset) ≠ 0 ↔ w.b.key i ∈ tx.signers := by
  rw [w.mem_pre, w.cursor i]
  exact (w.b.slot_info (w.canonical i)).2.2.2.2.2.2.2.1

theorem writable (i : Fin n) :
    s.mem (views i + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable tx.metas (w.b.key i) = true := by
  rw [w.mem_pre, w.cursor i]
  exact (w.b.slot_info (w.canonical i)).2.2.2.2.2.2.2.2.1

theorem byte_pre (i : Fin n) {off : Nat} (fit : off < (w.b.acct i).data.size) :
    byteArrayRead (w.b.acct i).data off = s.mem (w.b.dataPtr i.val + UInt64.ofNat off) := by
  rw [w.mem_pre]
  exact ((w.b.slot_info (w.canonical i)).2.2.2.2.2.2.2.2.2 off fit).symm

theorem readStruct (i : Fin n) (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (w.b.acct i).data.size) :
    codec.readBytes (w.b.acct i).data = codec.read s (w.b.dataPtr i.val) :=
  codec.readBytes_eq (w.fitSpan i fit)
    fun _ h => w.byte_pre i (Nat.lt_of_lt_of_le h fit)

theorem arrayValid (i : Fin n) (L : ArrayLayout) (fit : L.totalSize ≤ (w.b.acct i).data.size) :
    L.Valid (w.b.dataPtr i.val) :=
  ArrayLayout.Valid.of_spanValid L (w.dataSpan i) (by rwa [w.sizeNat i])

theorem readArray (i : Fin n) (L : ArrayLayout) (codec : TypedStructCodec α)
    (fit : L.totalSize ≤ (w.b.acct i).data.size) (width : codec.size.toNat ≤ L.stride) {j : Nat} (hj : j < L.cap) :
    codec.readBytes (sliceBytes (w.b.acct i).data (L.elemOff j) codec.size.toNat) =
      codec.read s (L.elemPtr (w.b.dataPtr i.val) j) :=
  (StructArrayLens.readElem_eq_readBytes_codec codec (w.arrayValid i L fit) hj width
    fun _ h => w.byte_pre i (Nat.lt_of_lt_of_le h fit)).symm

theorem owner_pre (i : Fin n) : accOwner s (w.b.slotPtr i.val) = (w.b.acct i).owner := by
  have same := congrArg (fun st => accOwner st (w.b.slotPtr i.val)) w.parsed.state
  have pre : accOwner w.b.sPre (w.b.slotPtr i.val) = (w.b.acct i).owner := (w.b.slot_info (w.canonical i)).2.2.2.2.1
  exact same.trans ((serializeTxWithCpi_accOwner ..).trans pre)

theorem len_pre (i : Fin n) : (s.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size :=
  (congrArg (fun st : SvmState => (st.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat)
    w.parsed.state).trans (lenNat (tx := tx) w.b (w.canonical i))

theorem dataLength (i : Fin n) : (T.slot i).dataLen.accepts (w.b.acct i).data.size = true := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  exact h.1.1.1.2

theorem exactLength (i : Fin n) {k : Nat} (req : (T.slot i).dataLen = .exact k) :
    (w.b.acct i).data.size = k := by
  have h := w.dataLength i
  simpa only [req, DataLen.accepts, beq_iff_eq] using h

theorem minLength (i : Fin n) {k : Nat} (req : (T.slot i).dataLen = .min k) :
    k ≤ (w.b.acct i).data.size := by
  have h := w.dataLength i
  simpa only [req, DataLen.accepts, decide_eq_true_eq] using h

theorem ownerOf (i : Fin n) {owner : Pubkey} (req : (T.slot i).owner? = some owner) :
    (w.b.acct i).owner = owner := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp (by simpa only [req, Option.all_some] using h.1.1.1.1)).symm

theorem writableOf (i : Fin n) {wr : Bool} (req : (T.slot i).writable = some wr) :
    metaIsWritable tx.metas (w.b.key i) = wr := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp (by simpa only [req, Option.all_some] using h.1.1.2)).symm

theorem signerOf (i : Fin n) {sg : Bool} (req : (T.slot i).signer = some sg) :
    tx.signers.contains (w.b.key i) = sg := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  exact (beq_iff_eq.mp (by simpa only [req, Option.all_some] using h.1.2)).symm

theorem magicOf (i : Fin n) {m : UInt32} (req : (T.slot i).magic = some m) :
    4 ≤ (w.b.acct i).data.size ∧ byteArrayReadU32 (w.b.acct i).data 0 = m := by
  have h := w.checked i
  simp only [SlotReq.accepts, Bool.and_eq_true] at h
  have magic := h.2
  simp only [req, Option.all_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at magic
  exact ⟨magic.1, magic.2.symm⟩

theorem splBalance_pre (i : Fin n) (fit : 72 ≤ (w.b.acct i).data.size) :
    splBalance s (w.b.slotPtr i.val) = (w.b.acct i).splAmount := by
  have rd := serializeTx_slot_readU64 tx.chain tx.metas tx.signers tx.ix tx.pid w.b.hB
    (Nat.lt_of_lt_of_le i.isLt w.b.hLen) (w.b.hNonDup i (w.canonical i)) 64 fit
  have same : splBalance s (w.b.slotPtr i.val) = splBalance tx.pre (w.b.slotPtr i.val) :=
    congrArg (fun st => splBalance st (w.b.slotPtr i.val)) w.parsed.state
  change splBalance w.b.sPre (w.b.slotPtr i.val) = (w.b.acct i).splAmount at rd
  exact same.trans ((splBalance_serializeTxWithCpi ..).trans rd)

/-- Slot geometry from a checked prefix supplies the usual five-account transfer witness. -/
def transferSlots (token src mint dst auth : Fin n) (ne : src ≠ dst)
    (id : w.b.key token = splTokenProgId) : TransferSlots w.b :=
  ⟨token, src, mint, dst, auth, w.canonical _, w.canonical _, w.canonical _, w.canonical _,
    w.canonical _, ne, id⟩

theorem transferContext (slots : TransferSlots w.b) :
    AgaveAuto.TransferContext s (w.b.slotPtr slots.token.val) (w.b.slotPtr slots.source.val)
      (w.b.slotPtr slots.mint.val) (w.b.slotPtr slots.destination.val)
      (w.b.slotPtr slots.authority.val) :=
  AgaveAuto.TransferContext.of_bundle (dirty := []) slots fun x _ => congrFun w.mem_pre x

/-- Commit of any writable prefix slot reads the post-state header and data at the post-state length. This
is the only readback available for a `cpiMutable` slot. -/
theorem commitSlot (t : SvmState) (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true) :
    (tx.commit t).accts (w.b.key i) =
      some (readChainAcctFromSlot t (w.b.key i) (w.b.slotPtr i.val) (w.b.acct i).executable) :=
  commitTx_writable_at_slot tx.chain tx.metas tx.signers t wr
    (Nat.lt_of_lt_of_le i.isLt w.b.hLen) rfl (w.b.hNonDup i (w.canonical i))

theorem commitAcct (t : SvmState) (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true) :
    (tx.commit t).acctOrEmpty (w.b.key i) =
      readChainAcctFromSlot t (w.b.key i) (w.b.slotPtr i.val) (w.b.acct i).executable :=
  TxCommitAuto.acctOrEmpty_eq (w.commitSlot t i wr)

/-- The committed SPL balance of a writable slot whose post-state header still declares at least 72 data
bytes. No `PrefixCommitPost` is involved, so this also holds for a `cpiMutable` token slot. -/
theorem commitSplBalance (t : SvmState) (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (len : 72 ≤ (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat) :
    ((tx.commit t).acctOrEmpty (w.b.key i)).splAmount = splBalance t (w.b.slotPtr i.val) := by
  have info := w.b.slot_info (w.canonical i)
  have pad : 72 ≤ ABI.maxPermittedDataIncrease.toNat := by decide
  have at_ := dataPtr_toNat_of_lt (a := w.b.slotPtr i.val) (by omega)
  rw [w.commitAcct t i wr]
  unfold ChainAcct.splAmount readChainAcctFromSlot
  exact byteArrayReadU64_readByteArray _ _ _ _ len (by omega)

/-- The canonical full-transaction bundle shares the same serialized input as the checked prefix. -/
def fullBundle (w : PrefixWireBundle tx T views s) : tx.Slots tx.metas.length :=
  FrameAuto.CommitCoverage.fullBundle (progId := tx.pid) w.b.hB

/-- A field write inside the original data of a dirty prefix slot lies in the commit footprint. This is the
footprint shape produced by `svm_struct_writes` and `svm_field_chain` for typed setters. -/
theorem dirty_of_field {dirty : List (Fin n)} {i : Fin n} (hi : i ∈ dirty) {off : UInt64} {width : Nat}
    (fit : off.toNat + width ≤ (w.b.acct i).data.size) :
    ∀ x, SymExec.WSpan (w.b.dataPtr i.val + off) width x → dirtyData w.b dirty x := by
  intro x hx
  have span := (w.dataSpan i).2
  rw [w.sizeNat i] at span
  have at_ : (w.b.dataPtr i.val + off).toNat = (w.b.dataPtr i.val).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have inside := (SymExec.WSpan.iff_inSpanNat (by omega)).mp hx
  exact ⟨i, List.mem_map_of_mem hi, w.canonical i, by
    unfold inSpanNat at inside ⊢
    omega⟩

end PrefixWireBundle

/-- A prefix slot the handler may mutate: writable in the transaction, owned by `owner`, and not handed to
a CPI callee that may resize or refund it. -/
structure OwnedSlot (w : PrefixWireBundle tx T views s) (owner : Pubkey) (i : Fin n) : Prop where
  writable : metaIsWritable tx.metas (w.b.key i) = true
  owned : (w.b.acct i).owner = owner
  fixed : (T.slot i).cpiMutable = false

namespace OwnedSlot

variable {w : PrefixWireBundle tx T views s} {owner : Pubkey} {i : Fin n}

/-- All three facts are read off the slot table: no handler-specific reasoning is needed. -/
theorem ofTable (wr : (T.slot i).writable = some true) (own : (T.slot i).owner? = some owner)
    (fixed : (T.slot i).cpiMutable = false := by first | rfl | assumption) :
    OwnedSlot w owner i :=
  ⟨w.writableOf i wr, w.ownerOf i own, fixed⟩

theorem writableSlot (o : OwnedSlot w owner i) : WritableSlot w.b i := ⟨w.canonical i, o.writable⟩

theorem owner_pre (o : OwnedSlot w owner i) : accOwner s (views i) = owner := by
  rw [w.cursor i]
  exact (w.owner_pre i).trans o.owned

theorem flag_pre (o : OwnedSlot w owner i) : s.mem (views i + ABI.accIsWritableOffset) ≠ 0 :=
  (w.writable i).mpr o.writable

end OwnedSlot

/-- Dirty support for a prefix handler: owned prefix slots plus any additional dirty account keys. -/
structure PrefixDirty (w : PrefixWireBundle tx T views s) where
  slots : List (Fin n)
  extraKeys : List Pubkey := []

namespace PrefixDirty

variable {w : PrefixWireBundle tx T views s}

instance : Coe (List (Fin n)) (PrefixDirty w) where
  coe slots := ⟨slots, []⟩

/-- Prefix-slot dirty keys followed by any explicitly declared extra dirty keys. -/
def keys (dirty : PrefixDirty w) : List Pubkey :=
  dirtyKeys w.b dirty.slots ++ dirty.extraKeys

theorem mem_keys_iff {dirty : PrefixDirty w} {key : Pubkey} :
    key ∈ dirty.keys ↔ key ∈ dirtyKeys w.b dirty.slots ∨ key ∈ dirty.extraKeys := by
  simp [keys]

theorem cleanPrefix {dirty : PrefixDirty w} {key : Pubkey} (clean : key ∉ dirty.keys) :
    key ∉ dirtyKeys w.b dirty.slots := by
  intro hk
  exact clean ((mem_keys_iff (dirty := dirty)).2 (Or.inl hk))

theorem cleanKeyOfSlot {dirty : PrefixDirty w} {i : Fin n} (hSlot : i ∉ dirty.slots)
    (hExtra : w.b.key i ∉ dirty.extraKeys) : w.b.key i ∉ dirty.keys := by
  intro hk
  rcases (mem_keys_iff (dirty := dirty)).1 hk with hk | hk
  · obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hk
    exact w.key_ne (fun h : j = i => hSlot (h ▸ hj)) hEq
  · exact hExtra hk

theorem mem_keys_of_slot {dirty : PrefixDirty w} {i : Fin n} (hi : i ∈ dirty.slots) :
    w.b.key i ∈ dirty.keys :=
  (mem_keys_iff (dirty := dirty)).2 (Or.inl (List.mem_map_of_mem hi))

theorem mem_keys_of_extra {dirty : PrefixDirty w} {key : Pubkey} (hi : key ∈ dirty.extraKeys) :
    key ∈ dirty.keys :=
  (mem_keys_iff (dirty := dirty)).2 (Or.inr hi)

/-- Add more dirty prefix slots while preserving the explicit trailing dirty keys. -/
def addSlots (dirty : PrefixDirty w) (more : List (Fin n)) : PrefixDirty w :=
  ⟨more ++ dirty.slots, dirty.extraKeys⟩

def slotNats (dirty : PrefixDirty w) : List Nat :=
  ((List.finRange tx.metas.length).filter fun i =>
    (w.fullBundle.nonDup i) && dirty.keys.contains (w.fullBundle.key i)).map Fin.val

/-- Full-slot footprint of every canonical transaction account whose key is dirty. -/
def footprint (dirty : PrefixDirty w) : Ptr → Prop :=
  (w.fullBundle).inDirtySlots dirty.slotNats

theorem mem_slotNats_iff {dirty : PrefixDirty w} {i : Fin tx.metas.length} :
    i.val ∈ dirty.slotNats ↔ w.fullBundle.nonDup i = true ∧ w.fullBundle.key i ∈ dirty.keys := by
  unfold slotNats
  constructor
  · intro hi
    obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hi
    have hji : j = i := Fin.ext hEq
    have hj' := List.mem_filter.mp hj
    have hPred : (w.fullBundle.nonDup j && dirty.keys.contains (w.fullBundle.key j)) = true := by
      simpa [List.mem_finRange] using hj'.2
    simpa [hji, Bool.and_eq_true, List.contains_iff_mem] using hPred
  · intro hi
    apply List.mem_map_of_mem
    apply List.mem_filter.mpr
    refine ⟨by simp, ?_⟩
    simp only [Bool.and_eq_true, List.contains_iff_mem]
    exact hi

theorem footprint_key {dirty : PrefixDirty w} {i : Fin tx.metas.length}
    (hi : i.val ∈ dirty.slotNats) : w.fullBundle.key i ∈ dirty.keys :=
  (mem_slotNats_iff (dirty := dirty)).1 hi |>.2

end PrefixDirty

/-- Commit facts of a prefix handler whose account writes stay inside the data of `dirty` prefix slots.
`written` covers every writable prefix slot that is not `cpiMutable`: a CPI callee may change the lamports
and data length of its own account, so those slots only have `PrefixWireBundle.commitSlot`. `present` and
`acct` cover every other key of the transaction, including the unchecked trailing accounts. -/
structure PrefixCommitPost (w : PrefixWireBundle tx T views s) (dirty : PrefixDirty w)
    (t : SvmState) : Prop where
  written : ∀ i, (T.slot i).cpiMutable = false → metaIsWritable tx.metas (w.b.key i) = true →
    SlotReadback w.b t i ∧ ((tx.commit t).acctOrEmpty (w.b.key i)).lamports = (w.b.acct i).lamports
  present : ∀ key ∉ dirty.keys, tx.chain.accts key ≠ none → (tx.commit t).accts key = tx.chain.accts key
  acct : ∀ key ∉ dirty.keys, (tx.commit t).acctOrEmpty key = tx.chain.acctOrEmpty key

namespace PrefixCommitPost

variable (w : PrefixWireBundle tx T views s) {dirty : PrefixDirty w}

private theorem emptyData {d : ByteArray} (zero : d.size = 0) : d = ByteArray.empty := by
  cases d with
  | mk a => exact congrArg ByteArray.mk (Array.eq_empty_of_size_eq_zero zero)

/-- Lift exact clean-key account facts plus dirty-slot readbacks to the prefix commit record. A dirty
`cpiMutable` slot needs no readback. -/
theorem ofCpiFrame
    (live : ∀ key, key ∉ dirty.keys → tx.chain.accts key ≠ none →
      (tx.commit t).accts key = tx.chain.accts key)
    (acctEq : ∀ key, key ∉ dirty.keys →
      (tx.commit t).acctOrEmpty key = tx.chain.acctOrEmpty key)
    (read : ∀ i, (T.slot i).cpiMutable = false → w.b.key i ∈ dirty.keys →
      metaIsWritable tx.metas (w.b.key i) = true → SlotReadback w.b t i ∧
        ((tx.commit t).acctOrEmpty (w.b.key i)).lamports = (w.b.acct i).lamports) :
    PrefixCommitPost w dirty t := by
  refine ⟨fun i fixed wr => ?_, live, acctEq⟩
  by_cases hk : w.b.key i ∈ dirty.keys
  · exact read i fixed hk wr
  have sameAcct : (tx.commit t).acctOrEmpty (w.b.key i) = w.b.acct i := by
    exact (acctEq (w.b.key i) hk).trans (w.acctOrEmpty_pre i)
  have committed := commitTx_writable_at_slot tx.chain tx.metas tx.signers t wr
    (Nat.lt_of_lt_of_le i.isLt w.b.hLen) rfl (w.b.hNonDup i (w.canonical i))
  have account :
      readChainAcctFromSlot t (w.b.key i) (w.b.slotPtr i.val)
        (tx.chain.acctOrEmpty (w.b.key i)).executable = w.b.acct i := by
    exact (TxCommitAuto.acctOrEmpty_eq committed).symm.trans sameAcct
  let rb := readback_of_fields ⟨w.canonical i, wr⟩ (congrArg ChainAcct.owner account) (by
    have size := congrArg (fun a : ChainAcct => a.data.size) account
    simp only [readChainAcctFromSlot, readByteArray_size] at size
    exact size)
  exact ⟨rb, rb.lamports_eq_read.trans (congrArg ChainAcct.lamports account)⟩

/-- `ofCpiFrame` with a readback for every dirty writable slot, whatever its `cpiMutable` flag. -/
theorem ofFrame
    (live : ∀ key, key ∉ dirty.keys → tx.chain.accts key ≠ none →
      (tx.commit t).accts key = tx.chain.accts key)
    (acctEq : ∀ key, key ∉ dirty.keys →
      (tx.commit t).acctOrEmpty key = tx.chain.acctOrEmpty key)
    (read : ∀ i, w.b.key i ∈ dirty.keys → metaIsWritable tx.metas (w.b.key i) = true →
      SlotReadback w.b t i ∧
        ((tx.commit t).acctOrEmpty (w.b.key i)).lamports = (w.b.acct i).lamports) :
    PrefixCommitPost w dirty t :=
  ofCpiFrame w live acctEq fun i _ => read i

/-- The one lifter: an owned-slot bundle and a single frame give every commit fact. No hypothesis mentions
the account count, the trailing accounts, or their duplicate markers. -/
theorem ofMemStackOr (frame : MemStackOr s t (dirtyData w.b dirty.slots)) :
    PrefixCommitPost w dirty t := by
  have mem : MemStackOr w.b.sPre t (dirtyData w.b dirty.slots) :=
    fun x hx => (frame x hx).trans (congrFun w.mem_pre x)
  have present {key : Pubkey} {a : ChainAcct} (clean : key ∉ dirty.keys)
      (old : tx.chain.accts key = some a) : (tx.commit t).accts key = some a := by
    have cleanPrefix : key ∉ dirtyKeys w.b dirty.slots := PrefixDirty.cleanPrefix clean
    refine commitTx_unchanged_of_not_dirtyKey_some tx.chain tx.metas tx.signers tx.ix tx.pid t
      (· ∈ dirtyKeys w.b dirty.slots) w.b.hB (fun x lo out => mem x fun region => ?_)
      cleanPrefix old
    have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    rcases region with below | data
    · omega
    · obtain ⟨i, hi, nd, inside⟩ := w.b.inDirtyDataSlots_sub_inDirtySlots data
      obtain ⟨d, hd, eq⟩ := List.mem_map.mp hi
      exact out i.val (Nat.lt_of_lt_of_le i.isLt w.b.hLen) (w.b.hNonDup i nd)
        (List.mem_map.mpr ⟨d, hd, congrArg w.b.key (Fin.ext eq)⟩) inside
  have view : ∀ key, key ∉ dirty.keys → (tx.commit t).acctOrEmpty key = tx.chain.acctOrEmpty key := by
    intro key clean
    have cleanPrefix : key ∉ dirtyKeys w.b dirty.slots := PrefixDirty.cleanPrefix clean
    cases old : tx.chain.accts key with
    | some a =>
      unfold Chain.acctOrEmpty
      rw [present clean old, old]
    | none =>
      cases wr : metaIsWritable tx.metas key with
      | false =>
        unfold Chain.acctOrEmpty
        rw [commitTx_readOnly_eq tx.chain tx.metas tx.signers t wr]
      | true =>
        obtain ⟨m, hm, hit⟩ := List.any_eq_true.mp wr
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        obtain ⟨j, hj, rfl, nd⟩ := txAccSpecs_exists_nonDup_of_mem tx.chain tx.metas tx.signers
          ⟨m, hm, hit.1⟩
        let F := w.fullBundle
        let jF : Fin tx.metas.length := ⟨j, hj⟩
        have ndF : F.nonDup jF = true := (FrameAuto.CommitCoverage.full_nonDup w.b.hB jF).2 nd
        have memF : MemStackOr F.sPre t (F.inDirtyDataSlots (dirty.slots.map Fin.val)) := by
          refine mem.weaken fun x hx => ?_
          obtain ⟨i, hi, ndi, inside⟩ := hx
          exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt w.b.hLen⟩, hi,
            (FrameAuto.CommitCoverage.full_nonDup w.b.hB _).2 (w.b.hNonDup i ndi), inside⟩
        obtain ⟨rb, lam⟩ := readback_of_header (b := F) ⟨ndF, wr⟩
          (F.hdr_unchanged_of_inDirtyDataSlots memF ndF)
        have blank : tx.chain.acctOrEmpty (tx.metas[j]'hj).key =
            { key := (tx.metas[j]'hj).key, owner := Pubkey.zero, lamports := 0,
              data := ByteArray.empty, executable := false } := by
          simp only [Chain.acctOrEmpty, old]
        have size := rb.data_size_eq
        change _ = (tx.chain.acctOrEmpty (tx.metas[j]'hj).key).data.size at size
        rw [blank]
        exact chainAcct_ext ((tx.commit t).keysConsistent _ _ rb.lookup)
          (rb.owner_eq.trans (congrArg ChainAcct.owner blank))
          (lam.trans (congrArg ChainAcct.lamports blank))
          (emptyData (size.trans (congrArg (fun a : ChainAcct => a.data.size) blank)))
          (rb.executable_eq.trans (congrArg ChainAcct.executable blank))
  exact ofFrame w
    (fun key clean live => by
      cases old : tx.chain.accts key with
      | none => exact absurd old live
      | some a => simpa [old] using present (key := key) (a := a) clean old)
    view fun i _ wr =>
    readback_of_header ⟨w.canonical i, wr⟩ (w.b.hdr_unchanged_of_inDirtyDataSlots mem (w.canonical i))

theorem ofStepFrame {k : Nat} (frame : StepFrame (dirtyData w.b dirty.slots) k s t) :
    PrefixCommitPost w dirty t :=
  ofMemStackOr w (frame.to_memStackOr (w.room (k := 0) (Nat.zero_le _)).2)

theorem ofWritesWithin {m : SolanaM α} {a : α}
    (writes : WritesWithin (stackOrRegion (dirtyData w.b dirty.slots)) m)
    (run : m s = .ok a t) : PrefixCommitPost w dirty t :=
  ofMemStackOr w (MemStackOr.of_writesWithin writes run)

theorem ofDataWrites {m : SolanaM α} {a : α} (writes : WritesWithin (dirtyData w.b dirty.slots) m)
    (run : m s = .ok a t) : PrefixCommitPost w dirty t :=
  ofMemStackOr w (MemStackOr.of_acc_writesWithin writes run)

/-- Dirty keys may write whole account frames as long as every clean key stays untouched. Header facts
are owed only for the dirty slots that are not `cpiMutable`: a callee-owned slot may come back with new
lamports and a new data length. -/
theorem ofCpiAccountWrites
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ dirty.footprint x → t.mem x = s.mem x)
    (headers : ∀ i, (T.slot i).cpiMutable = false → metaIsWritable tx.metas (w.b.key i) = true →
      w.b.key i ∈ dirty.keys →
      accOwner t (w.b.slotPtr i.val) = (w.b.acct i).owner ∧
      t.readU64 (w.b.slotPtr i.val + ABI.accLamportsOffset) = (w.b.acct i).lamports ∧
      (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size) :
    PrefixCommitPost w dirty t := by
  have memAbove : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ dirty.footprint x →
      t.mem x = tx.pre.mem x := by
    intro x lo clean
    exact (frame x lo clean).trans (congrFun w.mem_pre x)
  have live : ∀ key, key ∉ dirty.keys → tx.chain.accts key ≠ none →
      (tx.commit t).accts key = tx.chain.accts key := by
    intro key clean old
    cases hOld : tx.chain.accts key with
    | none => exact absurd hOld old
    | some a =>
      refine commitTx_unchanged_of_not_dirtyKey_some tx.chain tx.metas tx.signers tx.ix tx.pid t
        (fun k => k ∈ dirty.keys) w.b.hB ?_ clean hOld
      intro x lo out
      apply memAbove x lo
      intro hDirty
      obtain ⟨i, hi, hnd, inside⟩ := hDirty
      exact out i.val i.isLt ((FrameAuto.CommitCoverage.full_nonDup w.b.hB i).1 hnd)
        (PrefixDirty.footprint_key (w := w) (dirty := dirty) hi) inside
  have view : ∀ key, key ∉ dirty.keys → (tx.commit t).acctOrEmpty key = tx.chain.acctOrEmpty key := by
    intro key clean
    cases old : tx.chain.accts key with
    | some a =>
      unfold Chain.acctOrEmpty
      rw [live key clean (by simp [old]), old]
    | none =>
      cases wr : metaIsWritable tx.metas key with
      | false =>
        unfold Chain.acctOrEmpty
        rw [commitTx_readOnly_eq tx.chain tx.metas tx.signers t wr]
      | true =>
        obtain ⟨m, hm, hit⟩ := List.any_eq_true.mp wr
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        obtain ⟨j, hj, rfl, nd⟩ := txAccSpecs_exists_nonDup_of_mem tx.chain tx.metas tx.signers
          ⟨m, hm, hit.1⟩
        let jF : Fin tx.metas.length := ⟨j, hj⟩
        have hndF : w.fullBundle.nonDup jF = true := (FrameAuto.CommitCoverage.full_nonDup w.b.hB jF).2 nd
        have cleanJ : jF.val ∉ dirty.slotNats := by
          intro hjDirty
          exact clean (PrefixDirty.footprint_key (w := w) (dirty := dirty) hjDirty)
        have hHeader : AccMemUnchanged w.fullBundle.sPre t (w.fullBundle.slotPtr jF.val) 88 := by
          intro x hx
          have lo : ACC_MEM_LO.toNat ≤ x.toNat := by
            have base := (w.fullBundle.slot_info hndF).1
            unfold inSpan at hx
            omega
          have cleanX : ¬ dirty.footprint x := by
            intro hDirty
            obtain ⟨k, hk, hndk, hInK⟩ := hDirty
            by_cases hEq : k = jF
            · exact cleanJ (hEq ▸ hk)
            · have hNe : k.val ≠ jF.val := fun hVal => hEq (Fin.ext hVal)
              have hFullJ : inSlotFull (w.fullBundle.slotPtr jF.val) (w.fullBundle.acct jF).data.size x := by
                have hx' := hx
                have h88 : (88 : UInt64).toNat = 88 := rfl
                unfold inSpan at hx'
                rw [h88] at hx'
                unfold inSlotFull inSpanNat
                exact ⟨hx'.1, by omega⟩
              exact inSlotFull_disjoint_of_ne tx.chain tx.metas tx.signers tx.ix tx.pid w.b.hB
                k.isLt jF.isLt hNe ((FrameAuto.CommitCoverage.full_nonDup w.b.hB k).1 hndk) nd hFullJ hInK
          exact ((frame x lo cleanX).trans (congrFun w.mem_pre x)).symm
        obtain ⟨rb, lam⟩ := readback_of_header (b := w.fullBundle)
          ⟨hndF, wr⟩ hHeader
        have blank : tx.chain.acctOrEmpty (tx.metas[j]'hj).key =
            { key := (tx.metas[j]'hj).key, owner := Pubkey.zero, lamports := 0,
              data := ByteArray.empty, executable := false } := by
          simp only [Chain.acctOrEmpty, old]
        have size := rb.data_size_eq
        change _ = (tx.chain.acctOrEmpty (tx.metas[j]'hj).key).data.size at size
        rw [blank]
        exact chainAcct_ext ((tx.commit t).keysConsistent _ _ rb.lookup)
          (rb.owner_eq.trans (congrArg ChainAcct.owner blank))
          (lam.trans (congrArg ChainAcct.lamports blank))
          (emptyData (size.trans (congrArg (fun a : ChainAcct => a.data.size) blank)))
          (rb.executable_eq.trans (congrArg ChainAcct.executable blank))
  exact ofCpiFrame w live view fun i fixed hk wr =>
    let facts := headers i fixed wr hk
    let rb := readback_of_fields ⟨w.canonical i, wr⟩ facts.1 facts.2.2
    ⟨rb, rb.lamports_eq_read.trans facts.2.1⟩

/-- `ofCpiAccountWrites` with header facts for every dirty writable slot. -/
theorem ofAccountWrites
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ dirty.footprint x → t.mem x = s.mem x)
    (headers : ∀ i, metaIsWritable tx.metas (w.b.key i) = true → w.b.key i ∈ dirty.keys →
      accOwner t (w.b.slotPtr i.val) = (w.b.acct i).owner ∧
      t.readU64 (w.b.slotPtr i.val + ABI.accLamportsOffset) = (w.b.acct i).lamports ∧
      (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size) :
    PrefixCommitPost w dirty t :=
  ofCpiAccountWrites w frame fun i _ => headers i

open SplTransferAuto

/-- Specialize `ofAccountWrites` to one required SPL transfer between two checked prefix slots. -/
theorem ofSplTransfer {src dst : Fin n} {mint auth : AccountView} {amt : UInt64}
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (PrefixDirty.addSlots dirty [src, dst]).footprint x → t.mem x = s.mem x)
    (headers : ∀ i, metaIsWritable tx.metas (w.b.key i) = true →
      w.b.key i ∈ (PrefixDirty.addSlots dirty [src, dst]).keys → i ≠ src → i ≠ dst →
      accOwner t (w.b.slotPtr i.val) = (w.b.acct i).owner ∧
      t.readU64 (w.b.slotPtr i.val + ABI.accLamportsOffset) = (w.b.acct i).lamports ∧
      (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size)
    (srcLamports : ((tx.commit t).acctOrEmpty (w.b.key src)).lamports = (w.b.acct src).lamports)
    (dstLamports : ((tx.commit t).acctOrEmpty (w.b.key dst)).lamports = (w.b.acct dst).lamports)
    (spl : SplTransferPostGen s t (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amt) :
    PrefixCommitPost w (PrefixDirty.addSlots dirty [src, dst]) t := by
  apply ofAccountWrites (w := w) (dirty := PrefixDirty.addSlots dirty [src, dst]) frame
  intro i wr hk
  have aligned (j : Fin n) (owner : accOwner t (w.b.slotPtr j.val) = accOwner s (w.b.slotPtr j.val))
      (size : t.readU64 (w.b.slotPtr j.val + ABI.accDataLenOffset) =
        s.readU64 (w.b.slotPtr j.val + ABI.accDataLenOffset))
      (lamports : ((tx.commit t).acctOrEmpty (w.b.key j)).lamports = (w.b.acct j).lamports)
      (writable : metaIsWritable tx.metas (w.b.key j) = true) :
      accOwner t (w.b.slotPtr j.val) = (w.b.acct j).owner ∧
        t.readU64 (w.b.slotPtr j.val + ABI.accLamportsOffset) = (w.b.acct j).lamports ∧
        (t.readU64 (w.b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (w.b.acct j).data.size := by
    have rb := readback_of_fields ⟨w.canonical j, writable⟩ (owner.trans (w.owner_pre j))
      ((congrArg UInt64.toNat size).trans (w.len_pre j))
    exact ⟨owner.trans (w.owner_pre j), rb.lamports_eq_read.symm.trans lamports,
      (congrArg UInt64.toNat size).trans (w.len_pre j)⟩
  by_cases hs : i = src
  · subst i
    exact aligned src (spl.srcOwner.trans spl.pre.2.2.1.symm)
      (spl.srcLen.trans spl.pre.2.2.2.2.1.symm) srcLamports wr
  by_cases hd : i = dst
  · subst i
    exact aligned dst (spl.dstOwner.trans spl.pre.2.2.2.1.symm)
      (spl.dstLen.trans spl.pre.2.2.2.2.2.1.symm) dstLamports wr
  exact headers i wr hk hs hd

inductive OptionalSplTransferPostGen (s t : SvmState) (src : Ptr) (mint dst auth : AccountView)
    (amt : UInt64) : Type where
  | none
  | some (post : SplTransferPostGen s t src mint dst auth amt)

/-- The optional-transfer version adds `src` and `dst` only when the transfer postcondition is present. -/
theorem ofOptionalSplTransfer {src dst : Fin n} {mint auth : AccountView} {amt : UInt64}
    (spl : OptionalSplTransferPostGen s t (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amt)
    (frame : match spl with
      | .some _ => ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ (PrefixDirty.addSlots dirty [src, dst]).footprint x → t.mem x = s.mem x
      | .none => ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ dirty.footprint x → t.mem x = s.mem x)
    (headers : match spl with
      | .some _ => ∀ i, metaIsWritable tx.metas (w.b.key i) = true →
          w.b.key i ∈ (PrefixDirty.addSlots dirty [src, dst]).keys → i ≠ src → i ≠ dst →
          accOwner t (w.b.slotPtr i.val) = (w.b.acct i).owner ∧
            t.readU64 (w.b.slotPtr i.val + ABI.accLamportsOffset) = (w.b.acct i).lamports ∧
            (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size
      | .none => ∀ i, metaIsWritable tx.metas (w.b.key i) = true → w.b.key i ∈ dirty.keys →
          accOwner t (w.b.slotPtr i.val) = (w.b.acct i).owner ∧
            t.readU64 (w.b.slotPtr i.val + ABI.accLamportsOffset) = (w.b.acct i).lamports ∧
            (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size)
    (lamports : match spl with
      | .some _ =>
          ((tx.commit t).acctOrEmpty (w.b.key src)).lamports = (w.b.acct src).lamports ∧
            ((tx.commit t).acctOrEmpty (w.b.key dst)).lamports = (w.b.acct dst).lamports
      | .none => True) :
    PrefixCommitPost w
      (match spl with | .some _ => PrefixDirty.addSlots dirty [src, dst] | .none => dirty) t := by
  cases spl with
  | none =>
    simpa using ofAccountWrites (w := w) (dirty := dirty) frame headers
  | some spl =>
    have srcLamports := lamports.1
    have dstLamports := lamports.2
    simpa using ofSplTransfer (w := w) (dirty := dirty) (src := src) (dst := dst)
      (mint := mint) (auth := auth) (amt := amt) frame headers srcLamports dstLamports spl

variable {w} (post : PrefixCommitPost w dirty t)

theorem readOnly {key : Pubkey} (ro : metaIsWritable tx.metas key = false) :
    (tx.commit t).accts key = tx.chain.accts key :=
  commitTx_readOnly_eq tx.chain tx.metas tx.signers t ro

theorem unlisted {key : Pubkey} (outside : key ∉ tx.metas.map TxAccMeta.key) :
    (tx.commit t).accts key = tx.chain.accts key := by
  apply commitTx_readOnly_eq
  refine Bool.eq_false_iff.mpr fun wr => ?_
  obtain ⟨m, hm, hit⟩ := List.any_eq_true.mp wr
  simp only [Bool.and_eq_true, beq_iff_eq] at hit
  exact outside (List.mem_map.mpr ⟨m, hm, hit.1⟩)

include post

/-- A clean stable prefix slot keeps its database entry. -/
theorem untouched {i : Fin n}
    (stable : (T.slot i).allowMissing = false ∨ (T.slot i).writable = some false)
    (outside : i ∉ dirty.slots) (hExtra : w.b.key i ∉ dirty.extraKeys) :
    (tx.commit t).accts (w.b.key i) = tx.chain.accts (w.b.key i) := by
  exact (w.stableOfTable i stable).elim
    (post.present _ (PrefixDirty.cleanKeyOfSlot outside hExtra))
    (readOnly (t := t))

/-- Any key outside the dirty prefix slots, trailing or not, keeps its database entry if it is already
present or read-only. An absent writable trailing account is materialized as the empty account: use `acct`. -/
theorem unchanged {key : Pubkey} (clean : key ∉ dirty.keys)
    (stable : tx.chain.accts key ≠ none ∨ metaIsWritable tx.metas key = false) :
    (tx.commit t).accts key = tx.chain.accts key :=
  stable.elim (post.present key clean) (readOnly (t := t))

/-- Owner, lamports, executable bit and data length are preserved outside the dirty key set. -/
theorem metadata {key : Pubkey} (clean : key ∉ dirty.keys) :
    ((tx.commit t).acctOrEmpty key).owner = (tx.chain.acctOrEmpty key).owner ∧
      ((tx.commit t).acctOrEmpty key).lamports = (tx.chain.acctOrEmpty key).lamports ∧
      ((tx.commit t).acctOrEmpty key).executable = (tx.chain.acctOrEmpty key).executable ∧
      ((tx.commit t).acctOrEmpty key).data.size = (tx.chain.acctOrEmpty key).data.size := by
  rw [post.acct key clean]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The explicit `fixed` argument defaults to `rfl` on a concrete table. A `cpiMutable` slot has no
fixed-length readback: use `PrefixWireBundle.commitSplBalance` or `TokenCommitBridge.ofSplTransferSlots`. -/
theorem readSplBalance (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (fit : 72 ≤ (w.b.acct i).data.size)
    (fixed : (T.slot i).cpiMutable = false := by first | rfl | assumption) :
    ((tx.commit t).acctOrEmpty (w.b.key i)).splAmount = splBalance t (w.b.slotPtr i.val) := by
  have read := post.written i fixed wr
  unfold ChainAcct.splAmount
  rw [read.1.data_eq]
  have endBound := read.1.span_valid.2
  exact byteArrayReadU64_readByteArray _ _ _ _ fit (by omega)

theorem spl_balance_readback_after_commit (i : Fin n)
    (wr : metaIsWritable tx.metas (w.b.key i) = true) (fit : 72 ≤ (w.b.acct i).data.size)
    (fixed : (T.slot i).cpiMutable = false := by first | rfl | assumption) :
    TokenCommitBridge (w.b.key i) (w.b.slotPtr i.val) (w.b.acct i)
      ((tx.commit t).acctOrEmpty (w.b.key i)) s t := by
  exact ⟨post.readSplBalance i wr fit fixed, w.splBalance_pre i fit⟩

omit post in
/-- Both token accounts are read at the post-state length the transfer itself certifies, so conservation
also holds when the two slots are `cpiMutable`. -/
theorem spl_conservation (_post : PrefixCommitPost w dirty t)
    {src dst : Fin n} {mint auth : AccountView} {amt : UInt64}
    (spl : SplTransferPostGen s t (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amt) :
    ((tx.commit t).acctOrEmpty (w.b.key src)).splAmount.toNat +
      ((tx.commit t).acctOrEmpty (w.b.key dst)).splAmount.toNat =
      (w.b.acct src).splAmount.toNat + (w.b.acct dst).splAmount.toNat := by
  have transport (i : Fin n) (wr : s.mem (w.b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0)
      (len : s.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset) = 165)
      (kept : t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      TokenCommitBridge (w.b.key i) (w.b.slotPtr i.val) (w.b.acct i)
        ((tx.commit t).acctOrEmpty (w.b.key i)) s t := by
    have size := (congrArg UInt64.toNat len).symm.trans (w.len_pre i)
    have fit : 72 ≤ (w.b.acct i).data.size := size ▸ (by decide : 72 ≤ (165 : UInt64).toNat)
    have atView : s.mem (views i + ABI.accIsWritableOffset) ≠ 0 := w.cursor i ▸ wr
    exact ⟨w.commitSplBalance t i ((w.writable i).mp atView) (kept ▸ (by decide : 72 ≤ (165 : UInt64).toNat)),
      w.splBalance_pre i fit⟩
  have srcB := transport src spl.pre.1 spl.pre.2.2.2.2.1 spl.srcLen
  have dstB := transport dst spl.pre.2.1 spl.pre.2.2.2.2.2.1 spl.dstLen
  rw [srcB.postBalance, dstB.postBalance, ← srcB.preBalance, ← dstB.preBalance]
  exact spl.effect.conserves

theorem readStruct (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (w.b.acct i).data.size)
    (fixed : (T.slot i).cpiMutable = false := by first | rfl | assumption) :
    codec.readBytes ((tx.commit t).acctOrEmpty (w.b.key i)).data = codec.read t (w.b.dataPtr i.val) :=
  (post.written i fixed wr).1.readStruct codec fit

theorem readArray (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (L : ArrayLayout) (codec : TypedStructCodec α) (fit : L.totalSize ≤ (w.b.acct i).data.size)
    (width : codec.size.toNat ≤ L.stride) {j : Nat} (hj : j < L.cap)
    (fixed : (T.slot i).cpiMutable = false := by first | rfl | assumption) :
    codec.readBytes (sliceBytes ((tx.commit t).acctOrEmpty (w.b.key i)).data (L.elemOff j) codec.size.toNat) =
      codec.read t (L.elemPtr (w.b.dataPtr i.val) j) := by
  rw [(post.written i fixed wr).1.data_eq]
  exact (StructArrayLens.readElem_eq_readBytes_codec codec (w.arrayValid i L fit) hj width
    fun off h => byteArrayRead_readByteArray _ _ _ off (Nat.lt_of_lt_of_le h fit)).symm

/-- Header preservation and typed readback of an owned slot, in one record. -/
structure Owned (w : PrefixWireBundle tx T views s) (owner : Pubkey) (i : Fin n) (t : SvmState) : Prop where
  lookup : (tx.commit t).accts (w.b.key i) = some ((tx.commit t).acctOrEmpty (w.b.key i))
  owner : ((tx.commit t).acctOrEmpty (w.b.key i)).owner = owner
  lamports : ((tx.commit t).acctOrEmpty (w.b.key i)).lamports = (w.b.acct i).lamports
  executable : ((tx.commit t).acctOrEmpty (w.b.key i)).executable = (w.b.acct i).executable
  size : ((tx.commit t).acctOrEmpty (w.b.key i)).data.size = (w.b.acct i).data.size
  data : ((tx.commit t).acctOrEmpty (w.b.key i)).data = readByteArray t (w.b.dataPtr i.val) (w.b.acct i).data.size

theorem owned {owner : Pubkey} {i : Fin n} (o : OwnedSlot w owner i) : Owned w owner i t :=
  have ⟨rb, lam⟩ := post.written i o.fixed o.writable
  ⟨rb.lookup, rb.owner_eq.trans o.owned, lam, rb.executable_eq, rb.data_size_eq, rb.data_eq⟩

theorem ownedStruct {owner : Pubkey} {i : Fin n} (o : OwnedSlot w owner i)
    (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (w.b.acct i).data.size) :
    codec.readBytes ((tx.commit t).acctOrEmpty (w.b.key i)).data = codec.read t (w.b.dataPtr i.val) :=
  post.readStruct i o.writable codec fit o.fixed

end PrefixCommitPost

/-! ## SPL transfers at a mid-handler state -/

/-- The raw token fields of slot `i` at a mid-handler state `m` are still those of the chain account. -/
structure TokenFieldsAt (w : PrefixWireBundle tx T views s) (i : Fin n) (m : SvmState) : Prop where
  balance : splBalance m (w.b.slotPtr i.val) = (w.b.acct i).splAmount
  mint : splMint m (w.b.slotPtr i.val) = (w.b.acct i).splMint
  owner : splOwner m (w.b.slotPtr i.val) = (w.b.acct i).splOwner
  delegate : m.readU32 (w.b.dataPtr i.val + 72) = (w.b.acct i).splDelegateOpt

namespace PrefixWireBundle

variable (w : PrefixWireBundle tx T views s)

/-- The header and a token-sized data prefix of every prefix slot fit below the realloc padding. -/
theorem slotSpan (i : Fin n) : SpanValid (w.b.slotPtr i.val) 253 := by
  have info := w.b.slot_info (w.canonical i)
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have pad : 253 ≤ 88 + ABI.maxPermittedDataIncrease.toNat := by decide
  have width : (253 : UInt64).toNat = 253 := rfl
  exact ⟨Nat.le_trans stack info.1, by omega⟩

theorem tokenSpan (i : Fin n) : SpanValid (w.b.dataPtr i.val) 165 := by
  have info := w.b.slot_info (w.canonical i)
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have pad : 165 ≤ ABI.maxPermittedDataIncrease.toNat := by decide
  have at_ : (w.b.dataPtr i.val).toNat = (w.b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have width : (165 : UInt64).toNat = 165 := rfl
  exact ⟨by omega, by omega⟩

/-- A frame over the data of other slots leaves the header and the first 165 data bytes of slot `i`
untouched. This is the stability premise of `TokenCommitBridge.ofSplTransferSlots`. -/
theorem slotKept {a b : SvmState} {dirty : List (Fin n)} (frame : MemStackOr a b (dirtyData w.b dirty))
    {i : Fin n} (out : i ∉ dirty) : AccMemUnchanged a b (w.b.slotPtr i.val) 253 := by
  refine frame.accMemUnchanged (w.slotSpan i) ?_
  rintro x hx ⟨j, hj, nd, inside⟩
  obtain ⟨d, hd, eq⟩ := List.mem_map.mp hj
  have ne : j.val ≠ i.val := fun h => out (Fin.ext (eq.trans h) ▸ hd)
  have infoJ := w.b.slot_info nd
  have atJ : (w.b.dataPtr j.val).toNat = (w.b.slotPtr j.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have pad : 253 ≤ 88 + ABI.maxPermittedDataIncrease.toNat := by decide
  have width : (253 : UInt64).toNat = 253 := rfl
  refine inSlotFull_disjoint_of_ne tx.chain tx.metas tx.signers tx.ix tx.pid w.b.hB
    (Nat.lt_of_lt_of_le j.isLt w.b.hLen) (Nat.lt_of_lt_of_le i.isLt w.b.hLen) ne (w.b.hNonDup j nd)
    (w.b.hNonDup i (w.canonical i)) (x := x) ?_ ?_
  · change inSlotFull (w.b.slotPtr i.val) (w.b.acct i).data.size x
    unfold inSpan at hx
    unfold inSlotFull inSpanNat
    exact ⟨hx.1, by omega⟩
  · change inSlotFull (w.b.slotPtr j.val) (w.b.acct j).data.size x
    unfold inSpanNat at inside
    unfold inSlotFull inSpanNat
    exact ⟨by omega, by omega⟩

/-- The key bytes of a prefix slot at any state that kept its header. -/
theorem key_at {m : SvmState} (i : Fin n) (kept : AccMemUnchanged s m (w.b.slotPtr i.val) 253) :
    accKey m (w.b.slotPtr i.val) = w.b.key i := by
  have pre : accKey s (w.b.slotPtr i.val) = w.b.key i := w.cursor i ▸ w.key_pre i
  exact (kept.readPubkey (w.slotSpan i) (off := ABI.accKeyOffset) (by decide)).symm.trans pre

theorem readPubkey_pre (i : Fin n) (off : Nat) (fit : off + 32 ≤ (w.b.acct i).data.size) :
    readPubkey s (w.b.dataPtr i.val + UInt64.ofNat off) = byteArrayReadPubkey (w.b.acct i).data off := by
  have rd := serializeTx_slot_readPubkey tx.chain tx.metas tx.signers tx.ix tx.pid w.b.hB
    (Nat.lt_of_lt_of_le i.isLt w.b.hLen) (w.b.hNonDup i (w.canonical i)) off fit
  exact (congrArg (fun st => readPubkey st (w.b.dataPtr i.val + UInt64.ofNat off)) w.parsed.state).trans
    ((serializeTxWithCpi_readPubkey ..).trans rd)

theorem readU32_pre (i : Fin n) (off : Nat) (fit : off + 4 ≤ (w.b.acct i).data.size) :
    s.readU32 (w.b.dataPtr i.val + UInt64.ofNat off) = byteArrayReadU32 (w.b.acct i).data off := by
  have rd := serializeTx_slot_readU32 tx.chain tx.metas tx.signers tx.ix tx.pid w.b.hB
    (Nat.lt_of_lt_of_le i.isLt w.b.hLen) (w.b.hNonDup i (w.canonical i)) off fit
  exact (congrArg (fun st : SvmState => st.readU32 (w.b.dataPtr i.val + UInt64.ofNat off)) w.parsed.state).trans
    ((serializeTxWithCpi_readU32 ..).trans rd)

/-- Link the mid-handler token fields of a 165-byte slot back to the chain account. At the parse state
itself use `AccMemUnchanged.refl`. -/
theorem tokenFieldsAt {m : SvmState} (i : Fin n) (fit : 165 ≤ (w.b.acct i).data.size)
    (kept : AccMemUnchanged s m (w.b.slotPtr i.val) 253) : TokenFieldsAt w i m := by
  have data : AccMemUnchanged s m (w.b.dataPtr i.val) 165 :=
    kept.subspan (w.slotSpan i) (off := ABI.accDataOffset) (by decide)
  have dv := w.tokenSpan i
  exact ⟨(data.readU64 dv (off := 64) (by decide)).symm.trans (w.splBalance_pre i (Nat.le_trans (by decide) fit)),
    (data.readPubkey dv (off := 0) (by decide)).symm.trans (w.readPubkey_pre i 0 (Nat.le_trans (by decide) fit)),
    (data.readPubkey dv (off := 32) (by decide)).symm.trans (w.readPubkey_pre i 32 (Nat.le_trans (by decide) fit)),
    (data.readU32 dv (off := 72) (by decide)).symm.trans (w.readU32_pre i 72 (Nat.le_trans (by decide) fit))⟩

/-- Committed token fields of a writable slot whose post-state header declares a 165-byte account. -/
theorem commitToken (t : SvmState) (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
    (len : t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
    ((tx.commit t).acctOrEmpty (w.b.key i)).owner = accOwner t (w.b.slotPtr i.val) ∧
      ((tx.commit t).acctOrEmpty (w.b.key i)).data.size = 165 ∧
      ((tx.commit t).acctOrEmpty (w.b.key i)).splAmount = splBalance t (w.b.slotPtr i.val) ∧
      ((tx.commit t).acctOrEmpty (w.b.key i)).splMint = splMint t (w.b.slotPtr i.val) ∧
      ((tx.commit t).acctOrEmpty (w.b.key i)).splOwner = splOwner t (w.b.slotPtr i.val) ∧
      ((tx.commit t).acctOrEmpty (w.b.key i)).splDelegateOpt = t.readU32 (w.b.dataPtr i.val + 72) ∧
      ((tx.commit t).acctOrEmpty (w.b.key i)).splState = splState t (w.b.slotPtr i.val) := by
  have info := w.b.slot_info (w.canonical i)
  have pad : 165 ≤ ABI.maxPermittedDataIncrease.toNat := by decide
  have at_ := dataPtr_toNat_of_lt (a := w.b.slotPtr i.val) (by omega)
  have size : (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = 165 := congrArg UInt64.toNat len
  rw [w.commitAcct t i wr]
  unfold ChainAcct.splAmount ChainAcct.splMint ChainAcct.splOwner ChainAcct.splDelegateOpt ChainAcct.splState
    readChainAcctFromSlot
  dsimp only
  rw [size]
  exact ⟨rfl, readByteArray_size _ _ _, byteArrayReadU64_readByteArray _ _ _ 64 (by decide) (by omega),
    byteArrayReadPubkey_readByteArray _ _ _ 0 (by decide) (by omega),
    byteArrayReadPubkey_readByteArray _ _ _ 32 (by decide) (by omega),
    byteArrayReadU32_readByteArray _ _ _ 72 (by decide) (by omega),
    byteArrayRead_readByteArray _ _ _ 108 (by decide)⟩

end PrefixWireBundle

/-- One SPL transfer `m → u` between two checked prefix slots, taken anywhere inside a handler. The key
facts tie the mid-handler headers to the parsed slots (`PrefixWireBundle.key_at`). Writability is the
transaction-level privilege (`w.writableOf i rfl`). -/
structure SplTransferSlots (w : PrefixWireBundle tx T views s) (m u : SvmState) where
  src : Fin n
  dst : Fin n
  mint : AccountView
  auth : AccountView
  amt : UInt64
  ne : src ≠ dst
  srcWritable : metaIsWritable tx.metas (w.b.key src) = true
  dstWritable : metaIsWritable tx.metas (w.b.key dst) = true
  srcKey : accKey m (w.b.slotPtr src.val) = w.b.key src
  dstKey : accKey m (w.b.slotPtr dst.val) = w.b.key dst
  post : SplTransferAuto.SplTransferPostGen m u (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amt

namespace SplTransferSlots

variable {w : PrefixWireBundle tx T views s} {m u : SvmState}

abbrev srcPtr (x : SplTransferSlots w m u) : AccountView := w.b.slotPtr x.src.val
abbrev dstPtr (x : SplTransferSlots w m u) : AccountView := w.b.slotPtr x.dst.val
abbrev srcPost (x : SplTransferSlots w m u) (t : SvmState) : ChainAcct := (tx.commit t).acctOrEmpty (w.b.key x.src)
abbrev dstPost (x : SplTransferSlots w m u) (t : SvmState) : ChainAcct := (tx.commit t).acctOrEmpty (w.b.key x.dst)

/-- Reuse the slot geometry already built for the call site by `PrefixWireBundle.transferSlots`. -/
def ofTransferSlots (slots : TransferSlots w.b)
    (srcWritable : metaIsWritable tx.metas (w.b.key slots.source) = true)
    (dstWritable : metaIsWritable tx.metas (w.b.key slots.destination) = true)
    (srcKey : accKey m (w.b.slotPtr slots.source.val) = w.b.key slots.source)
    (dstKey : accKey m (w.b.slotPtr slots.destination.val) = w.b.key slots.destination)
    {mint auth : AccountView} {amt : UInt64}
    (post : SplTransferAuto.SplTransferPostGen m u (w.b.slotPtr slots.source.val) mint
      (w.b.slotPtr slots.destination.val) auth amt) : SplTransferSlots w m u :=
  ⟨slots.source, slots.destination, mint, auth, amt, slots.source_ne_destination, srcWritable, dstWritable,
    srcKey, dstKey, post⟩

end SplTransferSlots

/-- Committed token accounts of the transfer `x`, stated against the mid-handler state `m` it started from.
Lamports are not mentioned: a native transfer moves them. The source delegate is only known to stay absent,
because a delegated transfer may consume and clear the allowance. -/
structure SplTransferCommit (w : PrefixWireBundle tx T views s) {m u : SvmState} (x : SplTransferSlots w m u)
    (t : SvmState) : Prop where
  srcLookup : (tx.commit t).accts (w.b.key x.src) = some (x.srcPost t)
  dstLookup : (tx.commit t).accts (w.b.key x.dst) = some (x.dstPost t)
  srcBalance : (x.srcPost t).splAmount = splBalance t x.srcPtr
  dstBalance : (x.dstPost t).splAmount = splBalance t x.dstPtr
  debit : (x.srcPost t).splAmount.toNat + x.amt.toNat = (splBalance m x.srcPtr).toNat
  credit : (x.dstPost t).splAmount.toNat = (splBalance m x.dstPtr).toNat + x.amt.toNat
  srcInit : (x.srcPost t).isInitSplTokenV1
  dstInit : (x.dstPost t).isInitSplTokenV1
  srcMint : (x.srcPost t).splMint = splMint m x.srcPtr
  dstMint : (x.dstPost t).splMint = splMint m x.dstPtr
  srcOwner : (x.srcPost t).splOwner = splOwner m x.srcPtr
  dstOwner : (x.dstPost t).splOwner = splOwner m x.dstPtr
  srcDelegate : m.readU32 (w.b.dataPtr x.src.val + 72) = 0 → (x.srcPost t).splDelegateOpt = 0
  dstDelegate : (x.dstPost t).splDelegateOpt = m.readU32 (w.b.dataPtr x.dst.val + 72)

namespace TokenCommitBridge

variable {w : PrefixWireBundle tx T views s} {m u : SvmState}

/-- Commit bridge for an SPL transfer at an arbitrary mid-handler state. `srcKept` and `dstKept` say the
rest of the handler left both token accounts alone (`PrefixWireBundle.slotKept`, or `AccMemUnchanged.refl`
when the transfer is the last step). Both slots are read at the post-state length the transfer certifies,
so they may be `cpiMutable`. -/
theorem ofSplTransferSlots (x : SplTransferSlots w m u)
    (srcKept : AccMemUnchanged u t x.srcPtr 253) (dstKept : AccMemUnchanged u t x.dstPtr 253) :
    SplTransferCommit w x t := by
  have token (i : Fin n) (wr : metaIsWritable tx.metas (w.b.key i) = true)
      (kept : AccMemUnchanged u t (w.b.slotPtr i.val) 253)
      (len : u.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      ((tx.commit t).acctOrEmpty (w.b.key i)).owner = accOwner u (w.b.slotPtr i.val) ∧
        ((tx.commit t).acctOrEmpty (w.b.key i)).data.size = 165 ∧
        ((tx.commit t).acctOrEmpty (w.b.key i)).splAmount = splBalance u (w.b.slotPtr i.val) ∧
        ((tx.commit t).acctOrEmpty (w.b.key i)).splMint = splMint u (w.b.slotPtr i.val) ∧
        ((tx.commit t).acctOrEmpty (w.b.key i)).splOwner = splOwner u (w.b.slotPtr i.val) ∧
        ((tx.commit t).acctOrEmpty (w.b.key i)).splDelegateOpt = u.readU32 (w.b.dataPtr i.val + 72) ∧
        ((tx.commit t).acctOrEmpty (w.b.key i)).splState = splState u (w.b.slotPtr i.val) := by
    have hv := w.slotSpan i
    have data : AccMemUnchanged u t (w.b.dataPtr i.val) 165 :=
      kept.subspan hv (off := ABI.accDataOffset) (by decide)
    have dv := w.tokenSpan i
    have fields := w.commitToken t i wr ((kept.readU64 hv (off := ABI.accDataLenOffset) (by decide)).symm.trans len)
    exact ⟨fields.1.trans (kept.readPubkey hv (off := ABI.accOwnerOffset) (by decide)).symm, fields.2.1,
      fields.2.2.1.trans (data.readU64 dv (off := 64) (by decide)).symm,
      fields.2.2.2.1.trans (data.readPubkey dv (off := 0) (by decide)).symm,
      fields.2.2.2.2.1.trans (data.readPubkey dv (off := 32) (by decide)).symm,
      fields.2.2.2.2.2.1.trans (data.readU32 dv (off := 72) (by decide)).symm,
      fields.2.2.2.2.2.2.trans (data.readU8 dv (off := 108) (by decide)).symm⟩
  have spl := x.post
  have srcLen := (srcKept.readU64 (w.slotSpan x.src) (off := ABI.accDataLenOffset) (by decide)).symm.trans
    spl.srcLen
  have dstLen := (dstKept.readU64 (w.slotSpan x.dst) (off := ABI.accDataLenOffset) (by decide)).symm.trans
    spl.dstLen
  obtain ⟨srcOwner, srcSize, srcAmount, srcMint, srcAuth, srcDelegate, srcState⟩ :=
    token x.src x.srcWritable srcKept spl.srcLen
  obtain ⟨dstOwner, dstSize, dstAmount, dstMint, dstAuth, dstDelegate, dstState⟩ :=
    token x.dst x.dstWritable dstKept spl.dstLen
  have distinct : accKey m x.srcPtr ≠ accKey m x.dstPtr := by
    rw [x.srcKey, x.dstKey]
    exact w.key_ne x.ne
  obtain ⟨_, le, room, debit, credit⟩ := spl.effect.2.resolve_left fun self => distinct self.1
  have mintAt (p : AccountView) : readPubkey m (AccountView.dataPtr p) = splMint m p :=
    congrArg (readPubkey m) (UInt64.add_zero _).symm
  refine ⟨(w.commitSlot t x.src x.srcWritable).trans (congrArg some (w.commitAcct t x.src x.srcWritable).symm),
    (w.commitSlot t x.dst x.dstWritable).trans (congrArg some (w.commitAcct t x.dst x.dstWritable).symm),
    w.commitSplBalance t x.src x.srcWritable (srcLen ▸ (by decide : 72 ≤ (165 : UInt64).toNat)),
    w.commitSplBalance t x.dst x.dstWritable (dstLen ▸ (by decide : 72 ≤ (165 : UInt64).toNat)), ?_, ?_,
    ⟨srcOwner.trans spl.srcOwner, srcSize, srcState.trans spl.srcState⟩,
    ⟨dstOwner.trans spl.dstOwner, dstSize, dstState.trans spl.dstState⟩,
    srcMint.trans (spl.srcMint.trans (spl.pre.2.2.2.2.2.2.2.2.1.symm.trans (mintAt _))),
    dstMint.trans (spl.dstMint.trans (spl.pre.2.2.2.2.2.2.2.2.2.symm.trans (mintAt _))),
    srcAuth.trans spl.srcOwnerKept, dstAuth.trans spl.dstOwnerKept,
    fun none => srcDelegate.trans (spl.srcNoDelegate none), dstDelegate.trans spl.dstDelegate⟩
  · change ((tx.commit t).acctOrEmpty (w.b.key x.src)).splAmount.toNat + x.amt.toNat =
      (splBalance m (w.b.slotPtr x.src.val)).toNat
    rw [srcAmount, debit, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]
    omega
  · change ((tx.commit t).acctOrEmpty (w.b.key x.dst)).splAmount.toNat =
      (splBalance m (w.b.slotPtr x.dst.val)).toNat + x.amt.toNat
    rw [dstAmount, credit, UInt64.toNat_add, Nat.mod_eq_of_lt room]

end TokenCommitBridge

namespace SplTransferCommit

variable {w : PrefixWireBundle tx T views s} {m u : SvmState} {x : SplTransferSlots w m u}

/-- Post-commit balance delta against the chain accounts, once both token slots are known to be
unmodified between the parse state and `m`. -/
theorem delta (c : SplTransferCommit w x t) (srcPre : TokenFieldsAt w x.src m)
    (dstPre : TokenFieldsAt w x.dst m) :
    (x.srcPost t).splAmount.toNat + x.amt.toNat = (w.b.acct x.src).splAmount.toNat ∧
      (x.dstPost t).splAmount.toNat = (w.b.acct x.dst).splAmount.toNat + x.amt.toNat :=
  ⟨c.debit.trans (congrArg UInt64.toNat srcPre.balance),
    c.credit.trans (congrArg (·.toNat + x.amt.toNat) dstPre.balance)⟩

/-- Mint, token owner and delegate tag of both committed accounts against the chain accounts. -/
theorem preserved (c : SplTransferCommit w x t) (srcPre : TokenFieldsAt w x.src m)
    (dstPre : TokenFieldsAt w x.dst m) :
    (x.srcPost t).splMint = (w.b.acct x.src).splMint ∧ (x.dstPost t).splMint = (w.b.acct x.dst).splMint ∧
      (x.srcPost t).splOwner = (w.b.acct x.src).splOwner ∧
      (x.dstPost t).splOwner = (w.b.acct x.dst).splOwner ∧
      ((w.b.acct x.src).splDelegateOpt = 0 → (x.srcPost t).splDelegateOpt = 0) ∧
      (x.dstPost t).splDelegateOpt = (w.b.acct x.dst).splDelegateOpt :=
  ⟨c.srcMint.trans srcPre.mint, c.dstMint.trans dstPre.mint, c.srcOwner.trans srcPre.owner,
    c.dstOwner.trans dstPre.owner, fun none => c.srcDelegate (srcPre.delegate.trans none),
    c.dstDelegate.trans dstPre.delegate⟩

/-- The balance bridge record of either token slot, anchored at the mid-handler state. -/
theorem srcBridge (c : SplTransferCommit w x t) (srcPre : TokenFieldsAt w x.src m) :
    TokenCommitBridge (w.b.key x.src) x.srcPtr (w.b.acct x.src) (x.srcPost t) m t :=
  ⟨c.srcBalance, srcPre.balance⟩

theorem dstBridge (c : SplTransferCommit w x t) (dstPre : TokenFieldsAt w x.dst m) :
    TokenCommitBridge (w.b.key x.dst) x.dstPtr (w.b.acct x.dst) (x.dstPost t) m t :=
  ⟨c.dstBalance, dstPre.balance⟩

end SplTransferCommit

/-- Signed change of an `acctOrEmpty`-based observable on a finite accounting domain. -/
def ChainAccountViewDelta (c c' : Chain) (f : Pubkey → ChainAcct → Int) (keys : List Pubkey) : Int :=
  (keys.map (fun k => f k (c'.acctOrEmpty k))).sum - (keys.map (fun k => f k (c.acctOrEmpty k))).sum

/-- Only dirty keys contribute to an `acctOrEmpty`-based delta in prefix mode. -/
theorem prefix_sum_delta_lift {w : PrefixWireBundle tx T views s} {dirty : PrefixDirty w}
    (post : PrefixCommitPost w dirty t) (f : Pubkey → ChainAcct → Int) (keys : List Pubkey) :
    ChainAccountViewDelta tx.chain (tx.commit t) f keys =
      ChainAccountViewDelta tx.chain (tx.commit t) f (keys.filter dirty.keys.contains) := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    unfold ChainAccountViewDelta at *
    by_cases mem : k ∈ dirty.keys
    · simp only [List.filter_cons_of_pos (List.contains_iff_mem.mpr mem), List.map_cons, List.sum_cons]
      omega
    · have no : ¬ dirty.keys.contains k = true := mem ∘ List.contains_iff_mem.mp
      simp only [List.filter_cons_of_neg no, List.map_cons, List.sum_cons, post.acct k mem]
      omega

theorem prefix_sum_invariant_lift {w : PrefixWireBundle tx T views s} {dirty : PrefixDirty w}
    (post : PrefixCommitPost w dirty t) (f : Pubkey → ChainAcct → Int) (keys : List Pubkey)
    (balanced : ChainAccountViewDelta tx.chain (tx.commit t) f (keys.filter dirty.keys.contains) = 0) :
    (keys.map (fun k => f k ((tx.commit t).acctOrEmpty k))).sum =
      (keys.map (fun k => f k (tx.chain.acctOrEmpty k))).sum := by
  exact Int.sub_eq_zero.mp ((prefix_sum_delta_lift post f keys).trans balanced)

/-- A finite ledger may interleave clean keys with a prefix SPL transfer and extra dirty accounts. -/
theorem prefix_spl_sum_lift (w : PrefixWireBundle tx T views s) {dirty : PrefixDirty w}
    {src dst : Fin n} {mint auth : AccountView} {amt : UInt64}
    (post : PrefixCommitPost w (PrefixDirty.addSlots dirty [src, dst]) t)
    (spl : SplTransferAuto.SplTransferPostGen s t (w.b.slotPtr src.val) mint (w.b.slotPtr dst.val) auth amt)
    (keys : List Pubkey)
    (domain : keys.filter (PrefixDirty.keys (PrefixDirty.addSlots dirty [src, dst])).contains =
      [w.b.key src, w.b.key dst]) :
    (keys.map (fun k => tokenUnits k ((tx.commit t).accts k))).sum =
      (keys.map (fun k => tokenUnits k (tx.chain.accts k))).sum := by
  have stable : (keys.map (fun k => (((tx.commit t).acctOrEmpty k).splAmount.toNat : Int))).sum =
      (keys.map (fun k => (((tx.chain.acctOrEmpty k).splAmount.toNat : Int)))).sum := by
    exact prefix_sum_invariant_lift (post := post) (f := fun _ a => (a.splAmount.toNat : Int)) keys <| by
      rw [domain]
      have balance := congrArg Int.ofNat (PrefixCommitPost.spl_conservation post spl)
      simp only [ChainAccountViewDelta, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Int.add_zero]
      exact Int.sub_eq_zero.mpr balance
  simpa [tokenUnits_lookup] using stable

/-- Close a `PrefixCommitPost` goal from a frame in the local context. -/
macro "svm_wire_commit_prefix" ppSpace colGt w:term : tactic => `(tactic| first
  | exact PrefixCommitPost.ofOptionalSplTransfer $w (by assumption) (by assumption) (by assumption) (by assumption)
  | exact PrefixCommitPost.ofSplTransfer $w (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)
  | exact PrefixCommitPost.ofFrame $w (by assumption) (by assumption) (by assumption)
  | exact PrefixCommitPost.ofAccountWrites $w (by assumption) (by assumption)
  | exact PrefixCommitPost.ofStepFrame $w (by assumption)
  | exact PrefixCommitPost.ofMemStackOr $w (by assumption)
  | exact PrefixCommitPost.ofWritesWithin $w (by assumption) (by assumption)
  | exact PrefixCommitPost.ofDataWrites $w (by assumption) (by assumption)
  | exact PrefixCommitPost.ofCpiFrame $w (by assumption) (by assumption) (by assumption)
  | exact PrefixCommitPost.ofCpiAccountWrites $w (by assumption) (by assumption))

namespace Benchmark

svm_struct Record where
  | counter : u64
  | epoch : u64

private def records : ArrayLayout := ⟨16, 16, 4, by decide, by decide⟩

private def four (pid : Pubkey) : WireSlotTable 4 where
  slot i := match i.val with
    | 0 => { owner? := some pid, dataLen := .min 16, writable := some true }
    | 1 => { owner? := some pid, dataLen := .min 80, magic := some 41, writable := some false }
    | 2 => { dataLen := .exact 32, signer := some true }
    | _ => { dataLen := .min 1, writable := some false }

private def six : WireSlotTable 6 where
  slot i := match i.val with
    | 1 | 3 => { owner? := some splTokenProgId, dataLen := .exact 165, writable := some true }
    | 2 => { owner? := some splTokenProgId, dataLen := .exact 82 }
    | 5 => { dataLen := .min 16, writable := some false }
    | _ => { writable := some false }

private def two (pid : Pubkey) : WireSlotTable 2 where
  slot i := match i.val with
    | 0 => { owner? := some pid, dataLen := .min 16, writable := some true }
    | _ => { owner? := some pid, dataLen := .min 80, magic := some 41, writable := some false }

private def five (pid : Pubkey) : WireSlotTable 5 where
  slot i := match i.val with
    | 0 => { owner? := some pid, dataLen := .min 16, writable := some true }
    | 1 => { owner? := some pid, writable := some false }
    | 2 | 3 => { allowMissing := true, writable := some false, signer := some true }
    | _ => { owner? := some pid, dataLen := .min 8, writable := some false }

open Lean Elab Command in
local elab "measure_wire " label:str decl:command : command => do
  let start ← IO.getNumHeartbeats
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand decl)
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ 1500000 then throwError "{label.getString} used {used} raw heartbeats, limit 1500000"
  logInfo m!"{label.getString} used {used / 1000} heartbeats ({used} raw)"

measure_wire "4-account record update and array lookup"
theorem four_write (tx : WireInput) {v : Fin 4 → AccountView} (bounds : tx.Bounds)
    (parse : parseAccounts (four tx.pid) ACC_MEM_LO tx.pre = .ok v s) (amount : UInt64)
    (write : Record.set_counter (AccountView.dataPtr (v 0)) amount s = .ok () t) (j : Fin 4) :
    Record.readBytes ((tx.commit t).acctOrEmpty (accKey s (v 0))).data =
        { Record.read s (AccountView.dataPtr (v 0)) with counter := amount } ∧
      Record.readBytes (sliceBytes ((tx.commit t).acctOrEmpty (accKey s (v 1))).data (records.elemOff j) 16) =
        Record.read s (records.elemPtr (AccountView.dataPtr (v 1)) j) ∧
      (tx.commit t).accts (accKey s (v 3)) = tx.chain.accts (accKey s (v 3)) := by
  let w : WireBundle tx (four tx.pid) v s := by svm_wire_extract
  have size := w.minLength 0 (k := 16) rfl
  have hv := w.fitSpan 0 (width := Record.size) size
  rw [w.data_cursor 0] at write
  have raw : storeU64 (w.b.dataPtr 0) 0 amount s = .ok () t := write
  have fr := StepFrame.of_storeU64 raw
  rw [UInt64.add_zero] at fr
  have frame : StepFrame (dirtyData w.b [0]) 0 s t :=
    fr.weaken (inDirtyDataSlots_of_wspan w.b List.mem_cons_self (w.canonical 0)
      (Nat.le_trans (by decide : 8 ≤ 16) size))
  have post : WireCommitPost w [0] t := by svm_wire_commit
  rw [w.key_pre 0, w.key_pre 1, w.key_pre 3, w.data_cursor 0, w.data_cursor 1]
  have read := post.readStruct 0 (w.writableOf 0 rfl) (svm_codec Record) size
  have clean := TxCommitAuto.acctOrEmpty_congr (post.untouched (i := 1) (by decide))
  rw [clean]
  exact ⟨read.trans (Record.set_counter_read _ _ hv write),
    w.readArray 1 records (svm_codec Record) (w.minLength 1 (k := 80) rfl) (by decide) j.isLt,
    post.untouched (by decide)⟩

measure_wire "6-account signed SPL transfer and ledger sum"
theorem six_signed (tx : WireInput) {v : Fin 6 → AccountView} (bounds : tx.Bounds)
    (parse : parseAccounts six ACC_MEM_LO tx.pre = .ok v s) (empty : EmptyEvidence tx six)
    (policy : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler) (token : accKey s (v 0) = splTokenProgId)
    {amt seed : UInt64} {dec bump : UInt8} {tag : UInt32}
    (seedLo : ACC_MEM_LO.toNat ≤ seed.toNat) (seedEnd : seed.toNat + 32 < 2 ^ 64)
    (run : CPI.tokenTransferCheckedSigned (v 0) (v 1) (v 2) (v 3) (v 4) amt dec tag seed bump s = .ok () t)
    (keys : List Pubkey)
    (domain : keys.filter [accKey s (v 1), accKey s (v 3)].contains = [accKey s (v 1), accKey s (v 3)]) :
    (keys.map (fun k => tokenUnits k ((tx.commit t).accts k))).sum =
      (keys.map (fun k => tokenUnits k (tx.chain.accts k))).sum ∧
      (tx.commit t).accts (accKey s (v 5)) = tx.chain.accts (accKey s (v 5)) := by
  let w : WireBundle tx six v s := by svm_wire_extract
  let slots := w.transferSlots 0 1 2 3 4 (by decide) ((w.key_pre 0).symm.trans token)
  obtain ⟨geo, _, disj⟩ := SplTransferAuto.TransferGeometry.of_context (w.transferContext slots)
  simp only [w.cursor] at run
  have spl := (SplTransferAuto.spl_transfer_checked_signed_postgen_spec policy (w.room (by decide)) geo
    seedLo seedEnd (fun _ => disj) run).1
  have post : WireCommitPost w [1, 3] t := by svm_wire_commit w
  rw [w.key_pre 1, w.key_pre 3] at domain
  rw [w.key_pre 5]
  exact ⟨spl_sum_lift w spl keys domain, post.untouched (by decide)⟩

measure_wire "2-account checked prefix with unchecked trailing accounts"
theorem prefix_write (tx : WireInput) {v : Fin 2 → AccountView} (bounds : tx.Bounds)
    (parse : parseAccountsPrefix (two tx.pid) ACC_MEM_LO tx.pre = .ok v s) (amount : UInt64)
    (write : Record.set_counter (AccountView.dataPtr (v 0)) amount s = .ok () t)
    {extra : Pubkey} (other : extra ≠ accKey s (v 0)) :
    Record.readBytes ((tx.commit t).acctOrEmpty (accKey s (v 0))).data =
        { Record.read s (AccountView.dataPtr (v 0)) with counter := amount } ∧
      ((tx.commit t).acctOrEmpty (accKey s (v 0))).owner = tx.pid ∧
      ((tx.commit t).acctOrEmpty (accKey s (v 0))).lamports = (tx.chain.acctOrEmpty (accKey s (v 0))).lamports ∧
      (tx.commit t).accts (accKey s (v 1)) = tx.chain.accts (accKey s (v 1)) ∧
      (tx.commit t).acctOrEmpty extra = tx.chain.acctOrEmpty extra := by
  let w : PrefixWireBundle tx (two tx.pid) v s := by svm_wire_extract_prefix
  let dirty0 : PrefixDirty w := ([0] : List (Fin 2))
  have own : OwnedSlot w tx.pid 0 := .ofTable rfl rfl
  have size := w.minLength 0 (k := 16) rfl
  have hv := w.fitSpan 0 (width := Record.size) size
  rw [w.data_cursor 0] at write
  have raw : storeU64 (w.b.dataPtr 0) 0 amount s = .ok () t := write
  have fr := StepFrame.of_storeU64 raw
  rw [UInt64.add_zero] at fr
  have frame : StepFrame (dirtyData w.b [0]) 0 s t :=
    fr.weaken (inDirtyDataSlots_of_wspan w.b List.mem_cons_self (w.canonical 0)
      (Nat.le_trans (by decide : 8 ≤ 16) size))
  have post : PrefixCommitPost w dirty0 t := by
    change PrefixCommitPost w (([0] : List (Fin 2)) : PrefixDirty w) t
    svm_wire_commit_prefix w
  rw [w.key_pre 0] at other
  rw [w.key_pre 0, w.key_pre 1, w.data_cursor 0]
  have kept := post.owned own
  have clean1 : (1 : Fin 2) ∉ dirty0.slots := by simp [dirty0]
  have extra1 : w.b.key (1 : Fin 2) ∉ dirty0.extraKeys := by simp [dirty0]
  exact ⟨(post.ownedStruct own (svm_codec Record) size).trans (Record.set_counter_read _ _ hv write),
    kept.owner, kept.lamports, post.untouched (i := 1) (Or.inl rfl) clean1 extra1,
    post.acct extra fun mem => other (List.mem_singleton.mp mem)⟩

measure_wire "5-account prefix with unchecked signers and symbolic owner"
example (tx : WireInput) (pidNe : tx.pid ≠ Pubkey.zero)
    {v : Fin 5 → AccountView} (bounds : tx.Bounds)
    (parse : parseAccountsPrefix (five tx.pid) ACC_MEM_LO tx.pre = .ok v s) :
    PrefixWireBundle tx (five tx.pid) v s := by
  exact PrefixWireBundle.ofParse bounds parse (present := by
    apply PrefixPresenceEvidence.ofOwnerWitness
    intro i need
    cases i using Fin.cases with
    | zero =>
        exact Or.inl ⟨tx.pid, by simp [five], pidNe⟩
    | succ i1 =>
        cases i1 using Fin.cases with
        | zero =>
            exact Or.inl ⟨tx.pid, by simp [five], pidNe⟩
        | succ i2 =>
            cases i2 using Fin.cases with
            | zero =>
                cases need
            | succ i3 =>
                cases i3 using Fin.cases with
                | zero =>
                    cases need
                | succ i4 =>
                    cases i4 using Fin.cases with
                    | zero =>
                        exact Or.inl ⟨tx.pid, by simp [five], pidNe⟩
                    | succ i5 =>
                        exact False.elim (Nat.not_lt_zero _ i5.isLt))

section PrefixSoundness

variable {tx : WireInput} {v : Fin 2 → AccountView} {w : PrefixWireBundle tx (two tx.pid) v s}

local notation "dirty0" => ((([0] : List (Fin 2)) : PrefixDirty w))

/-- A clean key keeps its database entry once it is known to be present. -/
example (post : PrefixCommitPost w dirty0 t) {key : Pubkey} (clean : key ∉ PrefixDirty.keys dirty0)
    (live : tx.chain.accts key ≠ none) : (tx.commit t).accts key = tx.chain.accts key := by
  exact post.unchanged clean (Or.inl live)

/-- Without presence the same script must fail: `commitTx` materializes an absent writable trailing account. -/
example (_post : PrefixCommitPost w dirty0 t) {key : Pubkey}
    (_clean : key ∉ PrefixDirty.keys dirty0) : True := by
  fail_if_success
    have : (tx.commit t).accts key = tx.chain.accts key := by
      first
        | exact _post.present key _clean (by assumption)
        | exact _post.unchanged _clean (by assumption)
  trivial

/-- A prefix bundle bounds the account count from below only. -/
example : 2 ≤ tx.metas.length := by
  first
    | exact w.parsed.count
    | exact Nat.le_of_eq w.parsed.count

example : True := by
  fail_if_success
    have : 2 = tx.metas.length := by
      first
        | exact w.parsed.count
        | exact Nat.le_antisymm w.parsed.count (by assumption)
        | omega
  trivial

/-- The exact-count bundle cannot be extracted from a prefix parse. -/
example (bounds : tx.Bounds) (parse : parseAccountsPrefix (two tx.pid) ACC_MEM_LO tx.pre = .ok v s) : True := by
  have _ : PrefixWireBundle tx (two tx.pid) v s := by svm_wire_extract_prefix
  fail_if_success
    have _ : WireBundle tx (two tx.pid) v s := by svm_wire_extract
  trivial

/-- The lifter accepts a frame over the dirty data and rejects one over a wider footprint. -/
example (frame : MemStackOr s t (dirtyData w.b [0])) : PrefixCommitPost w dirty0 t := by
  change PrefixCommitPost w (([0] : List (Fin 2)) : PrefixDirty w) t
  svm_wire_commit_prefix w

example (_frame : MemStackOr s t (fun _ => True)) : True := by
  fail_if_success
    have _ : PrefixCommitPost w dirty0 t := by
      change PrefixCommitPost w (([0] : List (Fin 2)) : PrefixDirty w) t
      svm_wire_commit_prefix w
  trivial

/-- Ownership of a slot is read from the table: the read-only slot is not an owned slot. -/
example : OwnedSlot w tx.pid 0 := .ofTable rfl rfl

example : True := by
  fail_if_success
    have _ : OwnedSlot w tx.pid 1 := .ofTable rfl rfl
  trivial

end PrefixSoundness

section OptionalPrefixSoundness

variable {tx : WireInput} {v : Fin 5 → AccountView} {t : SvmState}
  {w : PrefixWireBundle tx (five tx.pid) v s}

local notation "dirty0" => ((([0] : List (Fin 5)) : PrefixDirty w))

/-- A read-only unchecked slot still transports through `untouched` without a manual presence proof. -/
example (post : PrefixCommitPost w dirty0 t) :
    (tx.commit t).accts (w.b.key 2) = tx.chain.accts (w.b.key 2) := by
  have _ : tx.chain.accts (w.b.key 2) ≠ none ∨ metaIsWritable tx.metas (w.b.key 2) = false := by
    exact w.stableOfTable 2 (Or.inr rfl)
  have clean2 : (2 : Fin 5) ∉ ((([0] : List (Fin 5)) : PrefixDirty w)).slots := by
    simp
  have extra2 : w.b.key (2 : Fin 5) ∉ ((([0] : List (Fin 5)) : PrefixDirty w)).extraKeys := by
    simp
  exact post.untouched (i := 2) (Or.inr rfl) clean2 extra2

/-- The unchecked signer slot has no owner witness, so it cannot become an `OwnedSlot`. -/
example : True := by
  fail_if_success
    have _ : OwnedSlot w tx.pid 2 := .ofTable rfl rfl
  trivial

end OptionalPrefixSoundness

private def loose : WireSlotTable 2 where
  noDup := false
  slot i := if i.val = 0 then { dataLen := .min 1, writable := some true } else { dataLen := .min 1 }

/-- Marker checks disabled: distinct keys are needed inside the prefix only. -/
example (tx : WireInput) {v : Fin 2 → AccountView} {s : SvmState} (bounds : tx.Bounds)
    (run : parseAccountsPrefix loose ACC_MEM_LO tx.pre = .ok v s)
    (keys : ((tx.metas.take 2).map TxAccMeta.key).Nodup) : PrefixWireBundle tx loose v s := by
  exact PrefixWireBundle.ofParse bounds run (by svm_prefix_presence) (fun _ => by assumption)

example (tx : WireInput) {v : Fin 2 → AccountView} {s : SvmState} (_bounds : tx.Bounds)
    (_run : parseAccountsPrefix loose ACC_MEM_LO tx.pre = .ok v s) : True := by
  fail_if_success
    have _ : PrefixWireBundle tx loose v s := by
      exact PrefixWireBundle.ofParse _bounds _run (by svm_prefix_presence) (fun _ => by assumption)
  trivial

/-- Slot 1 is handed to a CPI callee. Slot 2 is its twin without the flag. -/
private def mixed (pid : Pubkey) : WireSlotTable 3 where
  slot i := match i.val with
    | 0 => { owner? := some pid, dataLen := .min 16, writable := some true }
    | 1 => { owner? := some pid, dataLen := .min 16, writable := some true, cpiMutable := true }
    | _ => { owner? := some pid, dataLen := .min 16, writable := some true }

section CpiMutable

variable {tx : WireInput} {v : Fin 3 → AccountView} {t : SvmState} {w : PrefixWireBundle tx (mixed tx.pid) v s}

local notation "dirty01" => (⟨[0, 1], []⟩ : PrefixDirty w)

measure_wire "3-account prefix commit with a CPI-mutable slot"
theorem cpi_mutable_commit
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ PrefixDirty.footprint dirty01 x → t.mem x = s.mem x)
    (header : accOwner t (w.b.slotPtr (0 : Fin 3).val) = (w.b.acct 0).owner ∧
      t.readU64 (w.b.slotPtr (0 : Fin 3).val + ABI.accLamportsOffset) = (w.b.acct 0).lamports ∧
      (t.readU64 (w.b.slotPtr (0 : Fin 3).val + ABI.accDataLenOffset)).toNat = (w.b.acct 0).data.size)
    {extra : Pubkey} (clean : extra ∉ PrefixDirty.keys dirty01) :
    Record.readBytes ((tx.commit t).acctOrEmpty (w.b.key 0)).data = Record.read t (w.b.dataPtr (0 : Fin 3).val) ∧
      ((tx.commit t).acctOrEmpty (w.b.key 0)).lamports = (w.b.acct 0).lamports ∧
      (tx.commit t).acctOrEmpty extra = tx.chain.acctOrEmpty extra ∧
      ((tx.commit t).acctOrEmpty extra).lamports = (tx.chain.acctOrEmpty extra).lamports ∧
      (tx.commit t).accts (w.b.key 1) = some (readChainAcctFromSlot t (w.b.key 1)
        (w.b.slotPtr (1 : Fin 3).val) (w.b.acct 1).executable) := by
  have post : PrefixCommitPost w dirty01 t := by
    refine .ofCpiAccountWrites w frame fun i fixed wr mem => ?_
    match i with
    | ⟨0, _⟩ => exact header
    | ⟨1, _⟩ => cases fixed
    | ⟨2, _⟩ =>
      simp only [PrefixDirty.keys, dirtyKeys, List.map_cons, List.map_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at mem
      have ne0 : (2 : Nat) ≠ 0 := by decide
      have ne1 : (2 : Nat) ≠ 1 := by decide
      exact (mem.elim (w.key_ne (Fin.ne_of_val_ne ne0)) (w.key_ne (Fin.ne_of_val_ne ne1))).elim
  have own : OwnedSlot w tx.pid 0 := .ofTable rfl rfl
  exact ⟨post.ownedStruct own (svm_codec Record) (w.minLength 0 (k := 16) rfl), (post.owned own).lamports,
    post.acct extra clean, (post.metadata clean).2.1, w.commitSlot t 1 (w.writableOf 1 rfl)⟩

/-- The twin slot without the flag is an owned slot. -/
example : OwnedSlot w tx.pid 2 := .ofTable rfl rfl

/-- A `cpiMutable` slot cannot be promoted to `OwnedSlot`, although the table gives it the program as
owner and makes it writable: neither the table constructor nor the raw structure accepts it. -/
example : True := by
  have _wr : metaIsWritable tx.metas (w.b.key 1) = true := w.writableOf 1 rfl
  have _own : (w.b.acct 1).owner = tx.pid := w.ownerOf 1 rfl
  fail_if_success
    have _ : OwnedSlot w tx.pid 1 := .ofTable rfl rfl
  fail_if_success
    have _ : OwnedSlot w tx.pid 1 := .ofTable rfl rfl rfl
  fail_if_success
    have _ : OwnedSlot w tx.pid 1 := ⟨_wr, _own⟩
  fail_if_success
    have _ : OwnedSlot w tx.pid 1 := ⟨_wr, _own, rfl⟩
  fail_if_success
    have _ : (mixed tx.pid |>.slot 1).cpiMutable = false := by first | assumption | rfl
  trivial

/-- Fixed-header readback is refused on the `cpiMutable` slot and kept on its twin. -/
example (post : PrefixCommitPost w dirty01 t) : True := by
  have _fit1 : Record.size.toNat ≤ (w.b.acct 1).data.size := w.minLength 1 (k := 16) rfl
  have _ : Record.readBytes ((tx.commit t).acctOrEmpty (w.b.key 2)).data =
      Record.read t (w.b.dataPtr (2 : Fin 3).val) :=
    post.readStruct 2 (w.writableOf 2 rfl) (svm_codec Record) (w.minLength 2 (k := 16) rfl)
  have _ : ((tx.commit t).acctOrEmpty (w.b.key 2)).lamports = (w.b.acct 2).lamports :=
    (post.written 2 rfl (w.writableOf 2 rfl)).2
  fail_if_success
    have _ : Record.readBytes ((tx.commit t).acctOrEmpty (w.b.key 1)).data =
        Record.read t (w.b.dataPtr (1 : Fin 3).val) :=
      post.readStruct 1 (w.writableOf 1 rfl) (svm_codec Record) _fit1
  fail_if_success
    have _ : ((tx.commit t).acctOrEmpty (w.b.key 1)).lamports = (w.b.acct 1).lamports :=
      (post.written 1 rfl (w.writableOf 1 rfl)).2
  trivial

/-- Without the flag the lifter still owes header facts for every dirty writable slot. -/
example (_frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ PrefixDirty.footprint dirty01 x → t.mem x = s.mem x)
    (_headers : ∀ i, (mixed tx.pid |>.slot i).cpiMutable = false → metaIsWritable tx.metas (w.b.key i) = true →
      w.b.key i ∈ PrefixDirty.keys dirty01 →
      accOwner t (w.b.slotPtr i.val) = (w.b.acct i).owner ∧
      t.readU64 (w.b.slotPtr i.val + ABI.accLamportsOffset) = (w.b.acct i).lamports ∧
      (t.readU64 (w.b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (w.b.acct i).data.size) : True := by
  have _ : PrefixCommitPost w dirty01 t := by svm_wire_commit_prefix w
  fail_if_success
    have _ : PrefixCommitPost w dirty01 t := PrefixCommitPost.ofAccountWrites w _frame (by assumption)
  trivial

end CpiMutable

private def seven : WireSlotTable 7 where
  slot i := match i.val with
    | 0 => { dataLen := .min 16, writable := some true }
    | _ => { allowMissing := true }

measure_wire "7-account strict parse bridged into a prefix bundle"
theorem strict_seven (tx : WireInput) {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : tx.Bounds)
    (parse : Input.parseStrict7 ACC_MEM_LO Err.invalidAccountData tx.pre = .ok (a0, a1, a2, a3, a4, a5, a6, ix, pid) s)
    (header : ∀ i, (seven.slot i).header tx.pre (StrictParseAdapter.pack [a0, a1, a2, a3, a4, a5, a6] i) = true) :
    accKey s a0 ≠ accKey s a6 ∧ tx.chain.accts (accKey s a0) ≠ none ∧
      16 ≤ (tx.chain.acctOrEmpty (accKey s a0)).data.size ∧ 7 ≤ tx.metas.length ∧
      spansDisjoint (AccountView.dataPtr a0) 16 (AccountView.dataPtr a3) 0 := by
  let w : PrefixWireBundle tx seven _ s := .ofStrictN bounds (.ofParseStrict7 parse header)
  have size := w.minLength 0 (k := 16) rfl
  have k0 : accKey s a0 = w.b.key 0 := w.key_pre 0
  have k6 : accKey s a6 = w.b.key 6 := w.key_pre 6
  have d0 : AccountView.dataPtr a0 = w.b.dataPtr (0 : Fin 7).val := w.data_cursor 0
  have d3 : AccountView.dataPtr a3 = w.b.dataPtr (3 : Fin 7).val := w.data_cursor 3
  rw [k0, k6, d0, d3, w.acctOrEmpty_pre 0]
  exact ⟨w.key_ne (by decide), w.present 0 rfl, size, w.parsed.count,
    w.data_disjoint (i := 0) (j := 3) (by decide) size (Nat.zero_le _)⟩

private def strictPair : WireSlotTable 2 where
  slot i := if i.val = 0 then { dataLen := .min 8, writable := some true } else { allowMissing := true }

/-- End to end: the header premise is discharged from the two guards the handler ran on its first view. -/
example (tx : WireInput) {a0 a1 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} (bounds : tx.Bounds)
    (parse : Input.parseStrict2 ACC_MEM_LO Err.invalidAccountData tx.pre = .ok (a0, a1, ix, pid) s)
    (wr : tx.pre.mem (a0 + ABI.accIsWritableOffset) ≠ 0)
    (len : 8 ≤ (tx.pre.readU64 (a0 + ABI.accDataLenOffset)).toNat) :
    metaIsWritable tx.metas (accKey s a0) = true ∧ 8 ≤ (tx.chain.acctOrEmpty (accKey s a0)).data.size := by
  have header : ∀ i, (strictPair.slot i).header tx.pre (StrictParseAdapter.pack [a0, a1] i) = true := by
    intro i
    svm_fin_cases i =>
      simp [strictPair, SlotReq.header, SlotReq.accepts, DataLen.accepts, StrictParseAdapter.pack, wr, len]
  let w : PrefixWireBundle tx strictPair _ s := .ofStrictN bounds (.ofParseStrict2 parse header)
  have k0 : accKey s a0 = w.b.key 0 := w.key_pre 0
  rw [k0, w.acctOrEmpty_pre 0]
  exact ⟨w.writableOf 0 rfl, w.minLength 0 (k := 8) rfl⟩

/-- A hand-written `firstAccount` / `nextCursor` chain with its own marker checks uses the same adapter,
and the tactic finds it. -/
example (tx : WireInput) {a0 a1 : AccountView} (bounds : tx.Bounds)
    (count : 2 ≤ (tx.pre.readU64 ACC_MEM_LO).toNat) (first : a0 = Input.firstAccount ACC_MEM_LO)
    (next : AccountView.nextCursor a0 tx.pre = .ok a1 tx.pre)
    (m0 : tx.pre.mem a0 = ABI.nonDupMarker) (m1 : tx.pre.mem a1 = ABI.nonDupMarker)
    (header : ∀ i, ((two tx.pid).slot i).header tx.pre (StrictParseAdapter.pack [a0, a1] i) = true) :
    PrefixWireBundle tx (two tx.pid) (StrictParseAdapter.pack [a0, a1]) tx.pre := by
  have adapter : StrictParseAdapter tx (two tx.pid) (StrictParseAdapter.pack [a0, a1]) tx.pre :=
    .ofWalk a0 [a1] rfl count first m0 ⟨next, m1, trivial⟩ header
  svm_wire_extract_prefix

/-- The strict adapter needs the strict parser: a plain `parse2` run carries no marker facts. A strict run
bounds the count from below only, so it never yields the exact-count bundle. -/
example (tx : WireInput) {a0 a1 : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr} (_bounds : tx.Bounds)
    (_loose : Input.parse2 ACC_MEM_LO tx.pre = .ok (a0, a1, ix, pid) s)
    (_strict : Input.parseStrict2 ACC_MEM_LO Err.invalidAccountData tx.pre = .ok (a0, a1, ix, pid) s)
    (_header : ∀ i, ((two tx.pid).slot i).header tx.pre (StrictParseAdapter.pack [a0, a1] i) = true) : True := by
  have _ : StrictParseAdapter tx (two tx.pid) (StrictParseAdapter.pack [a0, a1]) s :=
    .ofParseStrict2 _strict _header
  fail_if_success
    have _ : StrictParseAdapter tx (two tx.pid) (StrictParseAdapter.pack [a0, a1]) s :=
      .ofParseStrict2 _loose _header
  fail_if_success
    have _ : StrictParseAdapter tx (two tx.pid) (StrictParseAdapter.pack [a0, a1]) s :=
      .ofParseStrict1 _strict _header
  fail_if_success
    have _ : WireBundle tx (two tx.pid) (StrictParseAdapter.pack [a0, a1]) s := by
      first
        | svm_wire_extract
        | exact WireBundle.ofParsed _bounds ⟨by assumption, by assumption, by assumption, by assumption,
            by assumption⟩
  trivial

/-- An owned record account followed by two token accounts that the token program may refund or resize. -/
private def vault (pid : Pubkey) : WireSlotTable 3 where
  slot i := match i.val with
    | 0 => { owner? := some pid, dataLen := .min 16, writable := some true }
    | _ => { owner? := some splTokenProgId, dataLen := .exact 165, writable := some true, cpiMutable := true }

section MidTransfer

variable {tx : WireInput} {v : Fin 3 → AccountView} {m u t : SvmState} {w : PrefixWireBundle tx (vault tx.pid) v s}

measure_wire "mid-handler SPL transfer between CPI-mutable slots, committed"
theorem mid_transfer {mint auth : AccountView} {amt : UInt64}
    (before : MemStackOr s m (dirtyData w.b [0]))
    (spl : SplTransferAuto.SplTransferPostGen m u (w.b.slotPtr (1 : Fin 3).val) mint
      (w.b.slotPtr (2 : Fin 3).val) auth amt)
    (after : MemStackOr u t (dirtyData w.b [0])) :
    ((tx.commit t).acctOrEmpty (w.b.key 1)).splAmount.toNat + amt.toNat = (w.b.acct 1).splAmount.toNat ∧
      ((tx.commit t).acctOrEmpty (w.b.key 2)).splAmount.toNat = (w.b.acct 2).splAmount.toNat + amt.toNat ∧
      ((tx.commit t).acctOrEmpty (w.b.key 1)).isInitSplTokenV1 ∧
      ((tx.commit t).acctOrEmpty (w.b.key 2)).isInitSplTokenV1 ∧
      ((tx.commit t).acctOrEmpty (w.b.key 1)).splMint = (w.b.acct 1).splMint ∧
      ((tx.commit t).acctOrEmpty (w.b.key 1)).splOwner = (w.b.acct 1).splOwner ∧
      ((tx.commit t).acctOrEmpty (w.b.key 2)).splDelegateOpt = (w.b.acct 2).splDelegateOpt := by
  have kept1 := w.slotKept before (i := 1) (by decide)
  have kept2 := w.slotKept before (i := 2) (by decide)
  let x : SplTransferSlots w m u := ⟨1, 2, mint, auth, amt, by decide, w.writableOf 1 rfl, w.writableOf 2 rfl,
    w.key_at 1 kept1, w.key_at 2 kept2, spl⟩
  have c := TokenCommitBridge.ofSplTransferSlots x (w.slotKept after (i := 1) (by decide))
    (w.slotKept after (i := 2) (by decide))
  have pre1 := w.tokenFieldsAt 1 (Nat.le_of_eq (w.exactLength 1 rfl).symm) kept1
  have pre2 := w.tokenFieldsAt 2 (Nat.le_of_eq (w.exactLength 2 rfl).symm) kept2
  have kept := c.preserved pre1 pre2
  exact ⟨(c.delta pre1 pre2).1, (c.delta pre1 pre2).2, c.srcInit, c.dstInit, kept.1, kept.2.2.1, kept.2.2.2.2.2⟩

/-- The call-site geometry from `transferSlots` seeds the bridge, and a transfer that ends the handler
needs no later frame. Both balance bridge records are anchored at the mid-handler state. -/
example {mint auth : AccountView} {amt : UInt64} (slots : TransferSlots w.b)
    (srcWr : metaIsWritable tx.metas (w.b.key slots.source) = true)
    (dstWr : metaIsWritable tx.metas (w.b.key slots.destination) = true)
    (srcKept : AccMemUnchanged s m (w.b.slotPtr slots.source.val) 253)
    (dstKept : AccMemUnchanged s m (w.b.slotPtr slots.destination.val) 253)
    (srcFit : 165 ≤ (w.b.acct slots.source).data.size) (dstFit : 165 ≤ (w.b.acct slots.destination).data.size)
    (spl : SplTransferAuto.SplTransferPostGen m u (w.b.slotPtr slots.source.val) mint
      (w.b.slotPtr slots.destination.val) auth amt) :
    TokenCommitBridge (w.b.key slots.source) (w.b.slotPtr slots.source.val) (w.b.acct slots.source)
        ((tx.commit u).acctOrEmpty (w.b.key slots.source)) m u ∧
      TokenCommitBridge (w.b.key slots.destination) (w.b.slotPtr slots.destination.val)
        (w.b.acct slots.destination) ((tx.commit u).acctOrEmpty (w.b.key slots.destination)) m u := by
  let x : SplTransferSlots w m u := .ofTransferSlots slots srcWr dstWr (w.key_at _ srcKept) (w.key_at _ dstKept) spl
  have c := TokenCommitBridge.ofSplTransferSlots x (AccMemUnchanged.refl u _ _) (AccMemUnchanged.refl u _ _)
  exact ⟨c.srcBridge (w.tokenFieldsAt _ srcFit srcKept), c.dstBridge (w.tokenFieldsAt _ dstFit dstKept)⟩

/-- The bridge states only what a transfer guarantees: the source delegate tag is conditional, lamports are
not mentioned, and a slot inside the dirty list is not a kept slot. -/
example (x : SplTransferSlots w m u) (_c : SplTransferCommit w x t) (_srcPre : TokenFieldsAt w x.src m)
    (_dstPre : TokenFieldsAt w x.dst m) (_after : MemStackOr u t (dirtyData w.b [0])) : True := by
  have _ : (w.b.acct x.src).splDelegateOpt = 0 → (x.srcPost t).splDelegateOpt = 0 :=
    (_c.preserved _srcPre _dstPre).2.2.2.2.1
  have _ : AccMemUnchanged u t (w.b.slotPtr (1 : Fin 3).val) 253 := w.slotKept _after (by decide)
  fail_if_success
    have _ : (x.srcPost t).splDelegateOpt = (w.b.acct x.src).splDelegateOpt := by
      first
        | exact (_c.preserved _srcPre _dstPre).2.2.2.2.1
        | exact _c.srcDelegate
        | assumption
  fail_if_success
    have _ : (x.srcPost t).lamports = (w.b.acct x.src).lamports := by
      first
        | exact (_c.delta _srcPre _dstPre).1
        | exact congrArg ChainAcct.lamports (Option.some.inj _c.srcLookup)
        | assumption
  fail_if_success
    have _ : AccMemUnchanged u t (w.b.slotPtr (0 : Fin 3).val) 253 := w.slotKept _after (by decide)
  trivial

end MidTransfer

open Harness

private def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def fourFixture : HarnessTx where
  programId := testPubkey 9
  accounts := [
    { key := testPubkey 1, owner := testPubkey 9, data := zeroBytes 16, isWritable := true },
    { key := testPubkey 2, owner := testPubkey 9, data := (zeroBytes 80).set! 0 41 },
    { key := testPubkey 3, data := zeroBytes 32, isSigner := true },
    { key := testPubkey 4, data := zeroBytes 1 }]

private def writeRecord (pid : Pubkey) (input : Ptr) : SolanaM Unit := do
  let v ← parseAccounts (four pid) input
  Record.set_counter (AccountView.dataPtr (v 0)) 37

private def runFour (metas : List TxAccMeta) (signers : List Pubkey) : UInt64 :=
  let c := fourFixture.toChain
  let pid := fourFixture.programId
  let next := executeChainTxn c pid (writeRecord pid) metas signers .empty
  (Record.readBytes (next.acctOrEmpty (testPubkey 1)).data).counter

#guard runFour fourFixture.toMetas fourFixture.toSigners == 37
#guard runFour fourFixture.toMetas [] == 0
#guard runFour (fourFixture.toMetas.set 3 ⟨testPubkey 2, false⟩) fourFixture.toSigners == 0

private def writePrefix (pid : Pubkey) (input : Ptr) : SolanaM Unit := do
  let v ← parseAccountsPrefix (two pid) input
  Record.set_counter (AccountView.dataPtr (v 0)) 37

private def runWith (entry : Pubkey → Ptr → SolanaM Unit) (metas : List TxAccMeta) : Chain :=
  executeChainTxn fourFixture.toChain fourFixture.programId (entry fourFixture.programId) metas
    fourFixture.toSigners .empty

private def counterOf (c : Chain) : UInt64 := (Record.readBytes (c.acctOrEmpty (testPubkey 1)).data).counter

-- The prefix parser accepts exactly 2 accounts, 2 + 2 trailing accounts, and a trailing duplicate of slot 0.
#guard counterOf (runWith writePrefix (fourFixture.toMetas.take 2)) == 37
#guard counterOf (runWith writePrefix fourFixture.toMetas) == 37
#guard counterOf (runWith writePrefix (fourFixture.toMetas ++ [⟨testPubkey 1, false⟩])) == 37
-- It rejects a transaction with fewer accounts than the prefix.
#guard counterOf (runWith writePrefix (fourFixture.toMetas.take 1)) == 0
-- The exact-count parser rejects one extra account.
#guard counterOf (runWith writeRecord (fourFixture.toMetas ++ [⟨testPubkey 2, false⟩])) == 0
-- An absent writable trailing account is materialized by the commit, as the empty account.
#guard (fourFixture.toChain.accts (testPubkey 7)).isNone &&
  ((runWith writePrefix (fourFixture.toMetas ++ [⟨testPubkey 7, true⟩])).accts (testPubkey 7)).isSome &&
  ((runWith writePrefix (fourFixture.toMetas ++ [⟨testPubkey 7, true⟩])).acctOrEmpty (testPubkey 7)).data.size == 0

private def tokenData (mint authority : Pubkey) (amount : UInt64) : ByteArray :=
  (bytesOfList (pubkeyToBytes mint ++ pubkeyToBytes authority ++ u64LeBytes amount ++ List.replicate 93 0)).set! 108 1

/-- Execute a real PDA-signed debit and credit and read both token accounts from the committed chain. -/
private def runSix : Bool := Id.run do
  let pid := testPubkey 20
  let seed := testPubkey 21
  let mint := testPubkey 22
  let derive := fun bump => pdaDerive (pda3SeedsBytes 7 seed bump) (pubkeyToBytes pid)
  let some bump := ([255, 254, 253, 252] : List UInt8).find? (fun b => Ed25519.isOffCurveBytes (derive b))
    | return false
  let authority := bytesToPubkey (derive bump)
  let fixture : HarnessTx := { programId := pid, accounts := [
    { key := splTokenProgId, executable := true },
    { key := testPubkey 1, owner := splTokenProgId, data := tokenData mint authority 9, isWritable := true },
    { key := mint, owner := splTokenProgId, data := (zeroBytes 82).set! 45 1 },
    { key := testPubkey 3, owner := splTokenProgId, data := tokenData mint authority 2, isWritable := true },
    { key := authority }, { key := seed, data := zeroBytes 16 }] }
  let entry := fun input => do
    let v ← parseAccounts six input
    CPI.tokenTransferCheckedSigned (v 0) (v 1) (v 2) (v 3) (v 4) 4 0 7 (AccountView.keyPtr (v 5)) bump
  let post := executeChainTxn fixture.toChain pid entry fixture.toMetas [] .empty
  return (post.acctOrEmpty (testPubkey 1)).splAmount == 5 && (post.acctOrEmpty (testPubkey 3)).splAmount == 6

#guard runSix

end Benchmark

end LeanSVM.Verify.HandlerWireAuto

open LeanSVM.Verify in
#eval Hygiene.auditNamespace "LeanSVM.Verify.HandlerWireAuto."

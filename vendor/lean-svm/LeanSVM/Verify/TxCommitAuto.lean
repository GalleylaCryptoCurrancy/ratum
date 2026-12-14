import LeanSVM.Verify.DispatchAuto
import LeanSVM.Verify.AccountFrameAuto

/-! Lift successful serialized runs and data-only frames to account database observations. -/

namespace LeanSVM.Verify.TxCommitAuto

open LeanSVM TxCommitFrame AccountFrameAuto

variable {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {progId : Pubkey} {n : Nat} {entry : Ptr → SolanaM Unit}

/-- The canonical serialization, successful handler run and commit for one transaction.
The slot bundle can cover the entire meta list or just a prefix. Serialization always uses all metas. -/
structure ChainWireEnv (c : Chain) (progId : Pubkey) (entry : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (n : Nat) (c' : Chain) where
  slots : TxSlotBundle c metas signers ix progId n
  post : SvmState
  run : entry ACC_MEM_LO slots.sPre = .ok () post
  committed : c' = commitTx c metas signers post

namespace ChainWireEnv

variable (b : TxSlotBundle c metas signers ix progId n)

/-- Recover the successful run when an atomic transaction changed the chain. -/
abbrev of_execute (exec : executeChainTxn c progId entry metas signers ix = c') (changed : c' ≠ c) :
    ChainWireEnv c progId entry metas signers ix n c' := by
  let post := match entry ACC_MEM_LO b.sPre with
    | .ok _ s | .err _ s => s
  have facts : entry ACC_MEM_LO b.sPre = .ok () post ∧ c' = commitTx c metas signers post := by
    unfold executeChainTxn at exec
    dsimp only at exec
    change (match entry ACC_MEM_LO b.sPre with
      | .ok () s => commitTx c metas signers s
      | .err _ _ => c) = c' at exec
    dsimp only [post]
    cases run : entry ACC_MEM_LO b.sPre with
    | err err s =>
      rw [run] at exec
      exact (changed exec.symm).elim
    | ok result s =>
      cases result
      rw [run] at exec
      exact ⟨rfl, exec.symm⟩
  exact ⟨b, post, facts.1, facts.2⟩

/-- Bundle a known successful run, including successful transactions that leave the chain unchanged. -/
abbrev of_run {post : SvmState} (exec : executeChainTxn c progId entry metas signers ix = c')
    (run : entry ACC_MEM_LO b.sPre = .ok () post) : ChainWireEnv c progId entry metas signers ix n c' :=
  ⟨b, post, run, by
    have run' : entry ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post := run
    simpa only [executeChainTxn, run'] using exec.symm⟩

/-- Abstract the post-state while retaining its successful execution and commit equations. -/
theorem unpack (wire : ChainWireEnv c progId entry metas signers ix n c') :
    ∃ post : SvmState, entry ACC_MEM_LO wire.slots.sPre = .ok () post ∧
      c' = commitTx c metas signers post :=
  ⟨wire.post, wire.run, wire.committed⟩

end ChainWireEnv

variable {wire : ChainWireEnv c progId entry metas signers ix n c'} {dirty : List Nat} {k : Nat}
  {j : Fin n} {pk : Pubkey}

/-- A data-only effect of a successful transaction. The footprint uses canonical slot indices. -/
structure CommitEffect (wire : ChainWireEnv c progId entry metas signers ix n c')
    (dirty : List Nat) : Prop where
  frame : MemStackOr wire.slots.sPre wire.post (wire.slots.inDirtyDataSlots dirty)

namespace CommitEffect

theorem ofStepFrame
    (frame : StepFrame (wire.slots.inDirtyDataSlots dirty) k wire.slots.sPre wire.post) :
    CommitEffect wire dirty :=
  ⟨frame.to_memStackOr StepFrame.sPre_stackHi⟩

theorem weaken (effect : CommitEffect wire dirty) {more : List Nat}
    (sub : ∀ i ∈ dirty, i ∈ more) : CommitEffect wire more :=
  ⟨effect.frame.weaken fun _ ⟨i, hi, nd, span⟩ => ⟨i, sub i.val hi, nd, span⟩⟩

end CommitEffect

/-- A key is clean if none of the canonical, writable slots in the footprint has that key. -/
def CleanKey (b : TxSlotBundle c metas signers ix progId n) (dirty : List Nat) (pk : Pubkey) : Prop :=
  ∀ i : Fin n, b.nonDup i = true → b.key i = pk → metaIsWritable metas pk = true → i.val ∉ dirty

theorem CleanKey.of_key_ne {b : TxSlotBundle c metas signers ix progId n}
    (clean : ∀ i : Fin n, i.val ∈ dirty → b.key i ≠ pk) : CleanKey b dirty pk :=
  fun i _ eq _ mem => clean i mem eq

variable (wire)

include wire in
theorem commit_unchanged_readOnly (readOnly : metaIsWritable metas pk = false) :
    c'.accts pk = c.accts pk :=
  (congrArg (fun chain => chain.accts pk) wire.committed).trans
    (commitTx_readOnly_eq c metas signers wire.post readOnly)

/-- An absent writable account is materialized at commit, even when its data is outside the footprint. -/
theorem commit_unchanged_other (effect : CommitEffect wire dirty)
    (clean : CleanKey wire.slots dirty pk)
    (notNew : c.accts pk = none → metaIsWritable metas pk = false) :
    c'.accts pk = c.accts pk := by
  cases writable : metaIsWritable metas pk with
  | false => exact commit_unchanged_readOnly wire writable
  | true =>
    exact wire.committed.symm ▸ wire.slots.commitTx_untouched_of_memStackOr rfl
      (effect.frame.weaken fun _ => wire.slots.inDirtyDataSlots_sub_inDirtySlots)
      (fun i nd key => clean i nd key writable) notNew

theorem commit_unchanged_clean_slot (effect : CommitEffect wire dirty)
    (nd : wire.slots.nonDup j = true) (clean : j.val ∉ dirty)
    (notNew : c.accts (wire.slots.key j) = none → metaIsWritable metas (wire.slots.key j) = false) :
    c'.accts (wire.slots.key j) = c.accts (wire.slots.key j) := by
  apply commit_unchanged_other wire effect _ notNew
  intro i ni eq _ mem
  have same : i = j := Classical.byContradiction fun ne => wire.slots.key_ne ne ni nd eq
  exact clean (same ▸ mem)

theorem notNew_of_present {a : ChainAcct} (present : c.accts pk = some a) :
    c.accts pk = none → metaIsWritable metas pk = false :=
  fun missing => by cases present.symm.trans missing

theorem acctOrEmpty_eq {a : ChainAcct} (lookup : c'.accts pk = some a) : c'.acctOrEmpty pk = a := by
  simp only [Chain.acctOrEmpty, lookup]

theorem acctOrEmpty_congr (same : c'.accts pk = c.accts pk) :
    c'.acctOrEmpty pk = c.acctOrEmpty pk := by
  simp only [Chain.acctOrEmpty, same]

/-- Exact readback of a canonical slot. Metadata is compared against its serialized pre-account. -/
structure CommitReadback (wire : ChainWireEnv c progId entry metas signers ix n c')
    (j : Fin n) (account : ChainAcct) : Prop where
  data_eq : account.data = readByteArray wire.post (wire.slots.dataPtr j.val) (wire.slots.acct j).data.size
  owner_eq : account.owner = (wire.slots.acct j).owner
  lamports_eq : account.lamports = (wire.slots.acct j).lamports
  executable_eq : account.executable = (wire.slots.acct j).executable
  span_valid : STACK_MEM_HI.toNat ≤ (wire.slots.dataPtr j.val).toNat ∧
    (wire.slots.dataPtr j.val).toNat + (wire.slots.acct j).data.size < 2 ^ 64

theorem commit_lookup (nd : wire.slots.nonDup j = true) (writable : metaIsWritable metas (wire.slots.key j) = true) :
    c'.accts (wire.slots.key j) = some (c'.acctOrEmpty (wire.slots.key j)) := by
  have lookup := commitTx_writable_at_slot c metas signers wire.post writable
    (Nat.lt_of_lt_of_le j.isLt wire.slots.hLen) rfl (wire.slots.hNonDup j nd)
  have same := congrArg (fun chain => chain.accts (wire.slots.key j)) wire.committed
  have committed := same.trans lookup
  exact committed.trans (congrArg some (acctOrEmpty_eq committed).symm)

private theorem data_span (nd : wire.slots.nonDup j = true) :
    STACK_MEM_HI.toNat ≤ (wire.slots.dataPtr j.val).toNat ∧
      (wire.slots.dataPtr j.val).toNat + (wire.slots.acct j).data.size < 2 ^ 64 := by
  have info := wire.slots.slot_info nd
  have base := dataPtr_toNat_of_lt (a := wire.slots.slotPtr j.val) (by omega)
  have stack : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  change (wire.slots.dataPtr j.val).toNat = _ at base
  omega

private theorem clean_byte (effect : CommitEffect wire dirty) (nd : wire.slots.nonDup j = true)
    (clean : j.val ∉ dirty) {off : Nat} (fit : off < (wire.slots.acct j).data.size) :
    byteArrayRead (wire.slots.acct j).data off =
      wire.post.mem (wire.slots.dataPtr j.val + UInt64.ofNat off) := by
  have geom := data_span wire nd
  have addr := u64_add_ofNat_toNat_noWrap (a := wire.slots.dataPtr j.val) (k := off) (by omega)
  rw [← (wire.slots.slot_info nd).2.2.2.2.2.2.2.2.2 off fit]
  symm
  apply effect.frame
  rintro (stack | ⟨i, mem, ni, inside⟩)
  · omega
  · have ne : i ≠ j := fun eq => clean (eq ▸ mem)
    have disj := slotDisjoint ne ni nd
    have gi := wire.slots.slot_info ni
    have gj := wire.slots.slot_info nd
    have bi := dataPtr_toNat_of_lt (a := wire.slots.slotPtr i.val) (by omega)
    have bj := dataPtr_toNat_of_lt (a := wire.slots.slotPtr j.val) (by omega)
    change (wire.slots.dataPtr i.val).toNat = _ at bi
    change (wire.slots.dataPtr j.val).toNat = _ at bj
    unfold inSpanNat at inside
    rcases disj with h | h <;> omega

/-- Read the committed data from post-state memory. Writable canonical slots are read back from
the serialized writeback. A clean canonical slot can also be read when it is read-only. -/
theorem commit_mem_to_acct (effect : CommitEffect wire dirty) (nd : wire.slots.nonDup j = true)
    (access : metaIsWritable metas (wire.slots.key j) = true ∨ j.val ∉ dirty) :
    CommitReadback wire j (c'.acctOrEmpty (wire.slots.key j)) := by
  cases writable : metaIsWritable metas (wire.slots.key j) with
  | true =>
    have ⟨read, lamports⟩ := readback_of_header ⟨nd, writable⟩
      (wire.slots.hdr_unchanged_of_inDirtyDataSlots effect.frame nd)
    have same := congrArg (fun chain => chain.acctOrEmpty (wire.slots.key j)) wire.committed
    rw [same]
    exact ⟨read.data_eq, read.owner_eq, lamports, read.executable_eq, read.span_valid⟩
  | false =>
    have clean := access.resolve_left (fun yes => Bool.false_ne_true (writable.symm.trans yes))
    have lookup := commit_unchanged_readOnly wire writable
    have same : c'.acctOrEmpty (wire.slots.key j) = wire.slots.acct j := by
      unfold TxSlotBundle.acct Chain.acctOrEmpty
      rw [lookup]
    refine ⟨?_, congrArg ChainAcct.owner same, congrArg ChainAcct.lamports same,
      congrArg ChainAcct.executable same, data_span wire nd⟩
    rw [same]
    exact byteArray_ext_of_read_eq (readByteArray_size _ _ _).symm fun off fit =>
      (clean_byte wire effect nd clean fit).trans (byteArrayRead_readByteArray _ _ _ _ fit).symm

namespace CommitReadback

variable {wire}

variable {a : ChainAcct} (read : CommitReadback wire j a)

theorem of_lookup (read : CommitReadback wire j (c'.acctOrEmpty (wire.slots.key j)))
    (lookup : c'.accts (wire.slots.key j) = some a) : CommitReadback wire j a :=
  acctOrEmpty_eq lookup ▸ read

include read

theorem data_size_eq : a.data.size = (wire.slots.acct j).data.size :=
  read.data_eq ▸ readByteArray_size _ _ _

theorem byte (off : Nat) (fit : off < (wire.slots.acct j).data.size) :
    byteArrayRead a.data off = wire.post.readU8 (wire.slots.dataPtr j.val + UInt64.ofNat off) :=
  read.data_eq ▸ byteArrayRead_readByteArray _ _ _ _ fit

theorem u32 (off : Nat) (fit : off + 4 ≤ (wire.slots.acct j).data.size) :
    byteArrayReadU32 a.data off = wire.post.readU32 (wire.slots.dataPtr j.val + UInt64.ofNat off) :=
  read.data_eq ▸ byteArrayReadU32_readByteArray _ _ _ _ fit (by have := read.span_valid.2; omega)

theorem u64 (off : Nat) (fit : off + 8 ≤ (wire.slots.acct j).data.size) :
    byteArrayReadU64 a.data off = wire.post.readU64 (wire.slots.dataPtr j.val + UInt64.ofNat off) :=
  read.data_eq ▸ byteArrayReadU64_readByteArray _ _ _ _ fit (by have := read.span_valid.2; omega)

theorem pubkey (off : Nat) (fit : off + 32 ≤ (wire.slots.acct j).data.size) :
    byteArrayReadPubkey a.data off = readPubkey wire.post (wire.slots.dataPtr j.val + UInt64.ofNat off) :=
  read.data_eq ▸ byteArrayReadPubkey_readByteArray _ _ _ _ fit (by have := read.span_valid.2; omega)

theorem struct (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (wire.slots.acct j).data.size) :
    codec.readBytes a.data = codec.read wire.post (wire.slots.dataPtr j.val) := by
  have span := read.span_valid
  exact codec.readBytes_eq ⟨span.1, by omega⟩ fun off h => read.byte off (Nat.lt_of_lt_of_le h fit)

end CommitReadback

/-- Lift a typed record equation using the generated byte reader. -/
theorem commit_read_struct {a : ChainAcct} {α : Type} (read : CommitReadback wire j a)
    (codec : TypedStructCodec α) (fit : codec.size.toNat ≤ (wire.slots.acct j).data.size) {value : α}
    (eq : codec.read wire.post (wire.slots.dataPtr j.val) = value) :
    codec.readBytes a.data = value :=
  (read.struct codec fit).trans eq

theorem commit_spl_balance {a : ChainAcct} (read : CommitReadback wire j a)
    (fit : 72 ≤ (wire.slots.acct j).data.size) :
    a.splAmount = splBalance wire.post (wire.slots.slotPtr j.val) :=
  read.u64 64 fit

/-- Classic SPL Token account metadata, read from the same slot used for the amount. -/
structure SplMetaReadback (s : SvmState) (p : Ptr) (a : ChainAcct) : Prop where
  mint : a.splMint = readPubkey s (p + 0)
  owner : a.splOwner = readPubkey s (p + 32)
  state : a.splState = s.readU8 (p + 108)
  delegateOpt : a.splDelegateOpt = s.readU32 (p + 72)
  delegate : a.splDelegate = readPubkey s (p + 76)
  delegatedAmount : a.splDelegatedAmount = s.readU64 (p + 121)
  closeAuthOpt : a.splCloseAuthOpt = s.readU32 (p + 129)
  closeAuth : a.splCloseAuth = readPubkey s (p + 133)

theorem commit_spl_meta {a : ChainAcct} (read : CommitReadback wire j a)
    (fit : 165 ≤ (wire.slots.acct j).data.size) :
    SplMetaReadback wire.post (wire.slots.dataPtr j.val) a :=
  ⟨read.pubkey 0 (Nat.le_trans (by decide) fit),
    read.pubkey 32 (Nat.le_trans (by decide) fit),
    read.byte 108 (Nat.lt_of_lt_of_le (by decide) fit),
    read.u32 72 (Nat.le_trans (by decide) fit),
    read.pubkey 76 (Nat.le_trans (by decide) fit),
    read.u64 121 (Nat.le_trans (by decide) fit),
    read.u32 129 (Nat.le_trans (by decide) fit),
    read.pubkey 133 fit⟩

section Tactic

open Lean Meta Elab Tactic

private def wireArgs (wire : Expr) : MetaM (Array Expr) := do
  let type ← whnfR (← inferType wire)
  unless type.isAppOfArity ``ChainWireEnv 8 do
    throwError "expected a ChainWireEnv, got {type}"
  return type.getAppArgs

private def localFact? (type : Expr) : MetaM (Option Expr) := do
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let factType ← instantiateMVars decl.type
      if factType.getAppFn == type.getAppFn then
        if ← withReducible (isDefEq factType type) then return some decl.toExpr
  return none

private def proveSide (type : Expr) (fallback : TSyntax `tactic) : TacticM Expr := do
  if let some fact ← localFact? type then return fact
  let saved ← getGoals
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  setGoals [proof.mvarId!]
  try
    withoutRecover (evalTactic fallback)
    unless (← getGoals).isEmpty do throwError "unsolved commit side condition"
    instantiateMVars proof
  finally
    setGoals saved

private def wireEffect (wire : Expr) : MetaM (Expr × Expr) := do
  let wireArgs := ← wireArgs wire
  let slots := mkAppN (mkConst ``ChainWireEnv.slots) (wireArgs.push wire)
  let post := mkAppN (mkConst ``ChainWireEnv.post) (wireArgs.push wire)
  let effectArgs := #[wireArgs[0]!, wireArgs[7]!, wireArgs[3]!, wireArgs[4]!, wireArgs[5]!,
    wireArgs[1]!, wireArgs[6]!, wireArgs[2]!, wire]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    let args := type.getAppArgs
    if type.isAppOfArity ``CommitEffect 10 then
      if ← withReducible (isDefEq args[8]! wire) then return (args[9]!, decl.toExpr)
    let step := type.isAppOfArity ``StepFrame 4
    unless step || type.isAppOfArity ``MemStackOr 3 do continue
    let wall := args[if step then 0 else 2]!
    let before := args[if step then 2 else 0]!
    let after := args[if step then 3 else 1]!
    unless wall.isAppOfArity ``TxSlotBundle.inDirtyDataSlots 8 do continue
    let pre ← mkAppM ``TxSlotBundle.sPre #[slots]
    let wallSlots := wall.getArg! 6
    unless (← withReducible (isDefEq wallSlots slots <&&> isDefEq before pre <&&> isDefEq after post)) do
      continue
    let dirty := wall.appArg!
    let effectPrefix := effectArgs.push dirty
    let effect := if step then mkAppN (mkConst ``CommitEffect.ofStepFrame) (effectPrefix ++ #[args[1]!, decl.toExpr])
      else mkAppN (mkConst ``CommitEffect.mk) (effectPrefix.push decl.toExpr)
    return (dirty, effect)
  throwError "svm_commit_wire needs a matching CommitEffect, StepFrame or MemStackOr over inDirtyDataSlots"

private def writableTest (metas key : Expr) (writable : Bool) : MetaM Expr :=
  mkEq (mkApp2 (mkConst ``metaIsWritable) metas key) (toExpr writable)

private def proveCanonical (slots j : Expr) : TacticM Expr := do
  let nd ← mkAppM ``TxSlotBundle.nonDup #[slots, j]
  proveSide (← mkEq nd (toExpr true)) (← `(tactic| first | rfl | decide))

private def proveCleanIndex (dirty j : Expr) : TacticM Expr := do
  let index ← mkAppM ``Fin.val #[j]
  let member ← mkAppM ``Membership.mem #[dirty, index]
  proveSide (mkNot member) (← `(tactic| decide))

private def accountLookup? (chain : Expr) (account : Expr) : MetaM (Option (Expr × Option Expr)) := do
  if account.isAppOfArity ``Chain.acctOrEmpty 2 then
    if ← withReducible (isDefEq (account.getArg! 0) chain) then
      return some (account.appArg!, none)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | continue
    if lhs.isAppOfArity ``Chain.accts 2 && rhs.isAppOf ``Option.some then
      if ← withReducible (isDefEq (lhs.getArg! 0) chain <&&> isDefEq rhs.appArg! account) then
        return some (lhs.appArg!, some decl.toExpr)
  return none

private def proveNotNew (c metas key : Expr) : TacticM Expr := do
  let lookup := mkApp2 (mkConst ``Chain.accts) c key
  let missing ← mkEq lookup (← mkAppOptM ``Option.none #[some (mkConst ``ChainAcct)])
  let type ← mkArrow missing (← writableTest metas key false)
  if let some fact ← localFact? type then return fact
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | continue
    if rhs.isAppOf ``Option.some && (← withReducible (isDefEq lhs lookup)) then
      return ← mkAppOptM ``notNew_of_present #[c, metas, key, rhs.appArg!, decl.toExpr]
  proveSide type (← `(tactic| (intro h; contradiction)))

private def preserveLookup (wire key : Expr) : TacticM Expr := do
  let args := ← wireArgs wire
  let c := args[0]!
  let metas := args[3]!
  let writable ← writableTest metas key false
  if let some readOnly ← localFact? writable then
    return ← mkAppOptM ``commit_unchanged_readOnly
      #[c, args[7]!, metas, args[4]!, args[5]!, args[1]!, args[6]!, args[2]!, wire, key, readOnly]
  let (dirty, effect) ← wireEffect wire
  let slots ← mkAppM ``ChainWireEnv.slots #[wire]
  let notNew ← proveNotNew c metas key
  let clean ← mkAppM ``CleanKey #[slots, dirty, key]
  if let some clean ← localFact? clean then
    return ← mkAppM ``commit_unchanged_other #[wire, effect, clean, notNew]
  unless key.isAppOf ``TxSlotBundle.key do
    throwError "svm_commit_wire needs a CleanKey proof for {key}"
  let j := key.appArg!
  let nd ← proveCanonical slots j
  let clean ← proveCleanIndex dirty j
  mkAppM ``commit_unchanged_clean_slot #[wire, effect, nd, clean, notNew]

private def slotReadback (wire account : Expr) : TacticM Expr := do
  let args := ← wireArgs wire
  let some (key, lookup) ← accountLookup? args[7]! account |
    throwError "svm_commit_wire needs an acctOrEmpty expression or an account lookup for {account}"
  unless key.isAppOf ``TxSlotBundle.key do
    throwError "svm_commit_wire readback needs the key of a canonical transaction slot"
  let j := key.appArg!
  let (dirty, effect) ← wireEffect wire
  let slots ← mkAppM ``ChainWireEnv.slots #[wire]
  let nd ← proveCanonical slots j
  let writable ← writableTest args[3]! key true
  let index ← mkAppM ``Fin.val #[j]
  let clean := mkNot (← mkAppM ``Membership.mem #[dirty, index])
  let access ← if let some fact ← localFact? (mkOr writable clean) then pure fact
    else if let some hw ← localFact? writable then mkAppOptM ``Or.inl #[writable, clean, hw]
    else
      let proof ← proveSide (mkOr writable clean) (← `(tactic| first
        | right; first | assumption | decide
        | left; first | assumption | rfl))
      pure proof
  let cert ← mkAppM ``commit_mem_to_acct #[wire, effect, nd, access]
  if let some lookup := lookup then
    mkAppM ``CommitReadback.of_lookup #[cert, lookup]
  else
    pure cert

private def finishRead (goal : MVarId) (proof : Expr) : TacticM Unit := do
  let type ← inferType proof
  if ← withReducible (isDefEq type (← goal.getType)) then
    goal.assign proof
  else
    let some (_, _, mid) := type.eq? | throwError "expected a readback equation"
    let target ← instantiateMVars (← goal.getType)
    let some (_, _, rhs) := target.consumeMData.eq? | throwError "expected an equality goal"
    let eq ← proveSide (← mkEq mid rhs) (← `(tactic| first | rfl | assumption))
    let result ← mkAppM ``Eq.trans #[proof, eq]
    unless ← isDefEq (← inferType result) (← goal.getType) do
      throwError "committed readback does not match the goal"
    goal.assign result

private def withFit (rule : Name) (args : Array Expr) : TacticM Expr := do
  let fn ← mkAppM rule args
  let type ← whnfR (← inferType fn)
  let bound := type.bindingDomain!
  if let some fit ← localFact? bound then return mkApp fn fit
  let bound ← if bound.isAppOfArity ``LE.le 4 || bound.isAppOfArity ``LT.lt 4 then
      let width := bound.getArg! 2
      if width.hasFVar then pure bound
      else pure (mkAppN bound.getAppFn (bound.getAppArgs.set! 2 (← whnf width)))
    else pure bound
  let fit ← proveSide bound (← `(tactic| omega))
  return mkApp fn fit

private def metadataProof (wire account : Expr) (rule : Name) (observe : Expr) : TacticM Expr := do
  let saved ← saveState
  try
    mkAppM rule #[← slotReadback wire account]
  catch ex =>
    saved.restore
    let args ← wireArgs wire
    let some (key, lookup) ← accountLookup? args[7]! account | throw ex
    let same ← mkAppM ``acctOrEmpty_congr #[← preserveLookup wire key]
    let same ← if let some lookup := lookup then
        mkAppM ``Eq.trans #[← mkAppM ``Eq.symm #[← mkAppM ``acctOrEmpty_eq #[lookup]], same]
      else pure same
    mkAppM ``congrArg #[observe, same]

private def readProof (wire lhs : Expr) : TacticM Expr := do
  let head := lhs.getAppFn.constName?.getD .anonymous
  let args := lhs.getAppArgs
  let useField := fun rule => metadataProof wire args.back! rule (mkConst head)
  match head with
  | ``ChainAcct.owner => useField ``CommitReadback.owner_eq
  | ``ChainAcct.lamports => useField ``CommitReadback.lamports_eq
  | ``ChainAcct.executable => useField ``CommitReadback.executable_eq
  | ``ByteArray.size =>
    unless args.back!.isAppOf ``ChainAcct.data do throwError "expected committed account data"
    let size ← withLocalDeclD `a (mkConst ``ChainAcct) fun a =>
      mkLambdaFVars #[a] (mkApp (mkConst ``ByteArray.size) (mkApp (mkConst ``ChainAcct.data) a))
    metadataProof wire args.back!.appArg! ``CommitReadback.data_size_eq size
  | ``ChainAcct.splAmount =>
    withFit ``commit_spl_balance #[wire, ← slotReadback wire args.back!]
  | _ =>
    let primitive := match head with
      | ``byteArrayRead => some ``CommitReadback.byte
      | ``byteArrayReadU32 => some ``CommitReadback.u32
      | ``byteArrayReadU64 => some ``CommitReadback.u64
      | ``byteArrayReadPubkey => some ``CommitReadback.pubkey
      | _ => none
    if let some rule := primitive then
      let data := args[0]!
      unless data.isAppOf ``ChainAcct.data do throwError "expected committed account data"
      withFit rule #[← slotReadback wire data.appArg!, args[1]!]
    else
      let projection := match head with
        | ``ChainAcct.splMint => some ``SplMetaReadback.mint
        | ``ChainAcct.splOwner => some ``SplMetaReadback.owner
        | ``ChainAcct.splState => some ``SplMetaReadback.state
        | ``ChainAcct.splDelegateOpt => some ``SplMetaReadback.delegateOpt
        | ``ChainAcct.splDelegate => some ``SplMetaReadback.delegate
        | ``ChainAcct.splDelegatedAmount => some ``SplMetaReadback.delegatedAmount
        | ``ChainAcct.splCloseAuthOpt => some ``SplMetaReadback.closeAuthOpt
        | ``ChainAcct.splCloseAuth => some ``SplMetaReadback.closeAuth
        | _ => none
      if let some field := projection then
        mkAppM field #[← withFit ``commit_spl_meta #[wire, ← slotReadback wire args.back!]]
      else
        unless args.size > 0 && args.back!.isAppOf ``ChainAcct.data do
          throwError "svm_commit_wire does not recognize the readback expression {lhs}"
        let codec ← if head == ``TypedStructCodec.readBytes then pure args[1]!
          else
            let .str name "readBytes" := head |
              throwError "svm_commit_wire does not recognize the byte reader {head}"
            let structName := mkIdent name
            let type := mkApp (mkConst ``TypedStructCodec) (← inferType lhs)
            let codec ← Term.elabTermEnsuringType (← `(svm_codec $structName)) type
            Term.synthesizeSyntheticMVarsNoPostponing
            instantiateMVars codec
        withFit ``CommitReadback.struct #[← slotReadback wire args.back!.appArg!, codec]

private def closeWire (goal : MVarId) (wire : Expr) : TacticM Unit := do
  let target ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := target.consumeMData.eq? | throwError "svm_commit_wire expects an equality goal: {target}"
  let proof ← if lhs.isAppOfArity ``Chain.accts 2 then
      if rhs.isAppOf ``Option.some then
        let key := lhs.appArg!
        unless key.isAppOf ``TxSlotBundle.key do throwError "expected a canonical slot key"
        let slots ← mkAppM ``ChainWireEnv.slots #[wire]
        let args := ← wireArgs wire
        let writable ← proveSide (← writableTest args[3]! key true) (← `(tactic| rfl))
        mkAppM ``commit_lookup #[wire, ← proveCanonical slots key.appArg!, writable]
      else
        preserveLookup wire lhs.appArg!
    else if lhs.isAppOfArity ``Chain.acctOrEmpty 2 then
      mkAppM ``acctOrEmpty_congr #[← preserveLookup wire lhs.appArg!]
    else
      readProof wire lhs
  finishRead goal proof

private def solveWire (wire : Expr) : TacticM Unit := do
  closeWire (← getMainGoal) wire
  replaceMainGoal []

/-- Close a database equality using a local chain wire and data-only frame. -/
elab "svm_commit_wire" : tactic => withMainContext do
  for decl in (← getLCtx).decls.toArray.reverse do
    if let some decl := decl then
      if !decl.isImplementationDetail && (← instantiateMVars decl.type).isAppOf ``ChainWireEnv then
        return ← solveWire decl.toExpr
  throwError "svm_commit_wire needs a local ChainWireEnv"

/-- Select the environment when several transactions are in scope. -/
elab "svm_commit_wire" " with " wire:ident : tactic => withMainContext do
  solveWire (mkFVar (← getFVarId wire))

end Tactic

namespace Benchmark

svm_struct Counter where
  | value : u64

private def key (i : UInt64) : Pubkey := ⟨i, 0, 0, 0⟩

private def benchMetas : List TxAccMeta :=
  [⟨key 1, false⟩, ⟨key 2, true⟩, ⟨key 3, true⟩, ⟨key 4, true⟩,
   ⟨key 5, false⟩, ⟨key 6, false⟩, ⟨key 7, false⟩, ⟨key 1, true⟩]

private def update (a b c : Ptr) : SolanaM Unit := do
  storeU64 a 0 1
  storeU64 b 0 2
  storeU64 c 0 3

private def handler (input : Ptr) : SolanaM Unit := do
  let (a, b, c, _, _, _, _) ← Input.parseStrict5 input
  checkWritable a
  checkWritable b
  checkWritable c
  update a.dataPtr b.dataPtr c.dataPtr

private theorem update_frame {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState} (b : TxSlotBundle c m sg ix pid 5)
    (nd : ∀ j, b.nonDup j = true)
    (fit : ∀ j : Fin 5, j.val ∈ [0, 1, 2] → 8 ≤ (b.acct j).data.size)
    (run : update (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) b.sPre = .ok () s) :
    StepFrame (b.inDirtyDataSlots [0, 1, 2]) 0 b.sPre s := by
  unfold update at run
  obtain ⟨_, s₁, one, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, two, three⟩ := (bind_ok_iff ..).mp run
  have includeWrite (i : Fin 5) (hi : i.val ∈ [0, 1, 2]) :
      ∀ x, SymExec.WSpan (b.dataPtr i.val + 0) 8 x → b.inDirtyDataSlots [0, 1, 2] x := by
    rw [UInt64.add_zero]
    exact inDirtyDataSlots_of_wspan b hi (nd i) (fit i hi)
  exact ((StepFrame.of_storeU64 one).weaken (includeWrite 0 (by decide))).trans_same
    (((StepFrame.of_storeU64 two).weaken (includeWrite 1 (by decide))).trans_same
      ((StepFrame.of_storeU64 three).weaken (includeWrite 2 (by decide))))

private abbrev slots (bounds : AgaveTxBounds c benchMetas signers ix) :
    TxSlotBundle c benchMetas signers ix progId 5 :=
  mkStrictBundle bounds (by decide) (fun
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl)

open Lean Elab Tactic in
local elab "check_commit_budget " limit:num proof:tacticSeq : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic proof
  let used := (← IO.getNumHeartbeats) - start
  if used ≥ limit.getNat * 1000 then
    throwError "commit wire proof used {used / 1000} heartbeats (limit {limit.getNat})"
  logInfo m!"commit wire proof: {used / 1000} heartbeats (limit {limit.getNat})"

/-- Three program records are written. The token accounts are included in the readback, and the
suffix has two read-only keys and a duplicate that grants the first record writable privilege. -/
private theorem wire_eight (bounds : AgaveTxBounds c benchMetas signers ix)
    (exec : executeChainTxn c progId handler benchMetas signers ix = c') (changed : c' ≠ c)
    (fit : ∀ j : Fin 5, j.val ∈ [0, 1, 2] → 8 ≤ ((slots (progId := progId) bounds).acct j).data.size)
    (srcFit : 165 ≤ ((slots (progId := progId) bounds).acct 3).data.size)
    (dstFit : 165 ≤ ((slots (progId := progId) bounds).acct 4).data.size) :
    let b := slots (progId := progId) bounds
    ∃ post : SvmState, handler ACC_MEM_LO b.sPre = .ok () post ∧
      Counter.readBytes (c'.acctOrEmpty (b.key 0)).data = Counter.read post (b.dataPtr 0) ∧
      Counter.readBytes (c'.acctOrEmpty (b.key 1)).data = Counter.read post (b.dataPtr 1) ∧
      Counter.readBytes (c'.acctOrEmpty (b.key 2)).data = Counter.read post (b.dataPtr 2) ∧
      (c'.acctOrEmpty (b.key 3)).splAmount = splBalance post (b.slotPtr 3) ∧
      (c'.acctOrEmpty (b.key 4)).splCloseAuth = readPubkey post (b.dataPtr 4 + 133) ∧
      (c'.acctOrEmpty (b.key 0)).owner = (b.acct 0).owner ∧
      (c'.acctOrEmpty (b.key 1)).data.size = (b.acct 1).data.size ∧
      (c'.acctOrEmpty (b.key 2)).lamports = (b.acct 2).lamports ∧
      c'.accts (key 6) = c.accts (key 6) ∧ c'.accts (key 7) = c.accts (key 7) := by
  check_commit_budget 5000
    let b := slots (progId := progId) bounds
    let wire := ChainWireEnv.of_execute b exec changed
    have run := wire.run
    have original := run
    unfold handler at run
    svm_peel_prefix run with b
    have frame : StepFrame (b.inDirtyDataSlots [0, 1, 2]) 0 b.sPre wire.post :=
      update_frame b (fun _ => rfl) fit run
    have fit0 : 8 ≤ (b.acct 0).data.size := fit 0 (by decide)
    have fit1 : 8 ≤ (b.acct 1).data.size := fit 1 (by decide)
    have fit2 : 8 ≤ (b.acct 2).data.size := fit 2 (by decide)
    have fit3 : 72 ≤ (b.acct 3).data.size := Nat.le_trans (by decide) srcFit
    have w0 : metaIsWritable benchMetas (b.key 0) = true := (b.slot_info (i := 0) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_0
    have w1 : metaIsWritable benchMetas (b.key 1) = true := (b.slot_info (i := 1) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_1
    have w2 : metaIsWritable benchMetas (b.key 2) = true := (b.slot_info (i := 2) rfl).2.2.2.2.2.2.2.2.1.mp h_wr_2
    have clean3 : (3 : Nat) ∉ [0, 1, 2] := by decide
    have clean4 : (4 : Nat) ∉ [0, 1, 2] := by decide
    have ro6 : metaIsWritable benchMetas (key 6) = false := rfl
    have ro7 : metaIsWritable benchMetas (key 7) = false := rfl
    refine ⟨wire.post, original, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    check_commit_budget 3000
      all_goals svm_commit_wire with wire

end Benchmark

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM (Hygiene.auditNamespace "LeanSVM.Verify.TxCommitAuto.")

end LeanSVM.Verify.TxCommitAuto

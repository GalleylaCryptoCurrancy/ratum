/-
  LeanSVM.Verify.ChainLiveness
  Generic Constructive Single-Transaction Liveness, Agave `SanitizedTx` Builder,
  `serializeTx`/`commitTx` Slot Precondition & Post-State Readback Helpers, and
  Bounded Multi-Step `DispatchTrace`.

  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
  ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `bv_decide`, ZERO heartbeat bumps.
-/
import LeanSVM.Verify.MessageLayer
import LeanSVM.Verify.CommitLift

namespace LeanSVM.Verify.ChainLiveness

open LeanSVM LeanSVM.Verify

/-! ### 1. Constructive Single-Instruction `SolanaMessage` & `CompiledIx` Builder -/

/-- Writable/read-only signer and non-signer buckets in exact Agave header order. -/
def writableSigners (signers : List Pubkey) (metas : List TxAccMeta) : List Pubkey :=
  signers.filter (fun k => metaIsWritable metas k)
def readonlySigners (signers : List Pubkey) (metas : List TxAccMeta) : List Pubkey :=
  signers.filter (fun k => !metaIsWritable metas k)
def writableNonSigners (signers : List Pubkey) (metas : List TxAccMeta) : List Pubkey :=
  (metas.filter (fun m => m.isWritable && !signers.contains m.key)).map TxAccMeta.key
def readonlyNonSigners (signers : List Pubkey) (metas : List TxAccMeta) : List Pubkey :=
  (metas.filter (fun m => !m.isWritable && !signers.contains m.key)).map TxAccMeta.key

/-- Canonical Agave account-key table:
    `writableSigners ++ readonlySigners ++ writableNonSigners ++ readonlyNonSigners ++ [progId]`. -/
def canonicalAccountKeys (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta) : List Pubkey :=
  writableSigners signers metas ++ readonlySigners signers metas ++
  writableNonSigners signers metas ++ readonlyNonSigners signers metas ++ [progId]

/-- Canonical compiled instruction indexing into `canonicalAccountKeys`. -/
def mkSingleIxCompiledIx (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta)
    (ixData : ByteArray) : CompiledIx :=
  let keys := canonicalAccountKeys progId signers metas
  { programIdIdx := keys.length - 1
    acctIdxs     := metas.map (fun m => (findKeyIdx m.key keys).getD 0)
    data         := ixData }

/-- Canonical single-instruction `SolanaMessage` with exact Agave header counters. -/
def mkSingleIxMessage (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta)
    (ixData : ByteArray) : SolanaMessage :=
  { numRequiredSignatures := signers.length
    numReadonlySigned     := (readonlySigners signers metas).length
    numReadonlyUnsigned   := (readonlyNonSigners signers metas).length + 1
    accountKeys           := canonicalAccountKeys progId signers metas
    instructions          := [mkSingleIxCompiledIx progId signers metas ixData] }

private theorem signers_partition_len (signers : List Pubkey) (metas : List TxAccMeta) :
    (writableSigners signers metas).length + (readonlySigners signers metas).length = signers.length := by
  unfold writableSigners readonlySigners
  induction signers with
  | nil => rfl
  | cons x _ ih => simp only [List.filter_cons]; cases metaIsWritable metas x <;> simp <;> omega
private theorem nonSigners_partition_len (signers : List Pubkey) (metas : List TxAccMeta) :
    (writableNonSigners signers metas).length + (readonlyNonSigners signers metas).length =
      (metas.filter (fun m => !signers.contains m.key)).length := by
  unfold writableNonSigners readonlyNonSigners; simp only [List.length_map]
  induction metas with
  | nil => rfl
  | cons m _ ih =>
    simp only [List.filter_cons]
    cases signers.contains m.key <;> cases m.isWritable <;>
      simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
private theorem findKeyIdx_some_getD {k : Pubkey} {xs : List Pubkey} {idx : Nat}
    (h : findKeyIdx k xs = some idx) : idx < xs.length ∧ xs.getD idx Pubkey.zero = k := by
  induction xs generalizing idx with
  | nil => simp [findKeyIdx] at h
  | cons x _ ih =>
    unfold findKeyIdx at h; by_cases hxk : x = k
    · subst hxk; simp at h; subst h; exact ⟨Nat.zero_lt_succ _, rfl⟩
    · simp only [beq_false_of_ne hxk, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h; obtain ⟨hlt, hget⟩ := ih hj; exact ⟨Nat.succ_lt_succ hlt, by simpa using hget⟩
private theorem findKeyIdx_some_of_mem {k : Pubkey} {xs : List Pubkey} (hk : k ∈ xs) :
    ∃ idx, idx < xs.length ∧ findKeyIdx k xs = some idx := by
  induction xs with
  | nil => cases hk
  | cons x _ ih =>
    unfold findKeyIdx; by_cases hxk : x = k
    · subst hxk; exact ⟨0, Nat.zero_lt_succ _, by simp⟩
    · rcases List.mem_cons.mp hk with hEq | hm
      · exact absurd hEq.symm hxk
      · obtain ⟨idx, hidx, hf⟩ := ih hm; exact ⟨idx + 1, Nat.succ_lt_succ hidx, by simp [beq_false_of_ne hxk, hf]⟩
private theorem findKeyIdx_none_of_not_mem {k : Pubkey} {xs : List Pubkey} (hk : k ∉ xs) :
    findKeyIdx k xs = none := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    have hne : x ≠ k := fun h => hk (h ▸ List.mem_cons_self)
    unfold findKeyIdx; simp [beq_false_of_ne hne, ih (fun h => hk (List.mem_cons_of_mem x h))]
private theorem findKeyIdx_append_left {k : Pubkey} {a b : List Pubkey} (hk : k ∈ a) :
    findKeyIdx k (a ++ b) = findKeyIdx k a := by
  induction a with
  | nil => cases hk
  | cons x _ ih =>
    simp only [List.cons_append, findKeyIdx]; by_cases hxk : x = k
    · subst hxk; simp
    · rcases List.mem_cons.mp hk with hEq | hm
      · exact absurd hEq.symm hxk
      · simp [beq_false_of_ne hxk, ih hm]
private theorem findKeyIdx_append_right {k : Pubkey} {a b : List Pubkey} (hk : k ∉ a) :
    findKeyIdx k (a ++ b) = (findKeyIdx k b).map (· + a.length) := by
  induction a with
  | nil => simp
  | cons x _ ih =>
    have hne : x ≠ k := fun h => hk (h ▸ List.mem_cons_self)
    simp only [List.cons_append, findKeyIdx, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
      ih (fun h => hk (List.mem_cons_of_mem x h)), List.length_cons, Option.map_map]
    cases findKeyIdx k b <;> simp [Function.comp_def, Nat.add_assoc]
private theorem nodup_map_key_inj {metas : List TxAccMeta} (hNd : (metas.map TxAccMeta.key).Nodup)
    {m1 m2 : TxAccMeta} (h1 : m1 ∈ metas) (h2 : m2 ∈ metas) (hk : m1.key = m2.key) : m1 = m2 := by
  induction metas with
  | nil => cases h1
  | cons _ _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd (hk ▸ List.mem_map.mpr ⟨m2, h2', rfl⟩) hNd.1
    · exact absurd (hk.symm ▸ List.mem_map.mpr ⟨m1, h1', rfl⟩) hNd.1
    · exact ih hNd.2 h1' h2'
private theorem metaIsWritable_eq_of_nodup {metas : List TxAccMeta} (hNd : (metas.map TxAccMeta.key).Nodup)
    {m : TxAccMeta} (hm : m ∈ metas) : metaIsWritable metas m.key = m.isWritable := by
  unfold metaIsWritable
  cases hw : m.isWritable with
  | true => rw [List.any_eq_true]; exact ⟨m, hm, by simp [hw]⟩
  | false =>
    rw [List.any_eq_false]; intro m' hm' hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [nodup_map_key_inj hNd hm' hm hc.1, hw] at hc; cases hc.2
private theorem nodup_map_filter_key {metas : List TxAccMeta} (p : TxAccMeta → Bool)
    (hNd : (metas.map TxAccMeta.key).Nodup) : ((metas.filter p).map TxAccMeta.key).Nodup := by
  induction metas with
  | nil => simp
  | cons m _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hNd; simp only [List.filter_cons]
    cases p m with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hNd.2
    | true =>
      simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      exact ⟨fun hm => hNd.1 (let ⟨m', hm', hk⟩ := List.mem_map.mp hm; List.mem_map.mpr ⟨m', (List.mem_filter.mp hm').1, hk⟩), ih hNd.2⟩

/-- `canonicalAccountKeys` is `Nodup` when `metas` keys and `signers` are `Nodup` and `progId` is fresh. -/
theorem canonicalAccountKeys_nodup (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta)
    (hMetasNodup : (metas.map TxAccMeta.key).Nodup) (hSignersNodup : signers.Nodup)
    (hProgNotMeta : progId ∉ metas.map TxAccMeta.key) (hProgNotSigner : progId ∉ signers) :
    (canonicalAccountKeys progId signers metas).Nodup := by
  have app : ∀ {a b : List Pubkey}, a.Nodup → b.Nodup → (∀ x ∈ a, x ∉ b) → (a ++ b).Nodup :=
    fun ha hb hd => List.nodup_append.mpr ⟨ha, hb, fun x hx _ hy heq => hd x hx (heq ▸ hy)⟩
  unfold canonicalAccountKeys
  have hS : (writableSigners signers metas ++ readonlySigners signers metas).Nodup :=
    app (hSignersNodup.filter _) (hSignersNodup.filter _) fun x h1 h2 => by
      have ha := (List.mem_filter.mp h1).2; have hb := (List.mem_filter.mp h2).2; simp [ha] at hb
  have hSWN : (writableSigners signers metas ++ readonlySigners signers metas ++ writableNonSigners signers metas).Nodup :=
    app hS (nodup_map_filter_key _ hMetasNodup) fun x hxS hxW => by
      have hxInS : x ∈ signers := by rcases List.mem_append.mp hxS with h | h <;> exact (List.mem_filter.mp h).1
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hxW
      have hNS := (List.mem_filter.mp hm).2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNS
      rw [List.contains_iff_mem.mpr hxInS] at hNS; cases hNS.2
  have hAll4 : (writableSigners signers metas ++ readonlySigners signers metas ++
      writableNonSigners signers metas ++ readonlyNonSigners signers metas).Nodup :=
    app hSWN (nodup_map_filter_key _ hMetasNodup) fun x hx3 hxR => by
      obtain ⟨m2, hm2, rfl⟩ := List.mem_map.mp hxR
      have hf2 := List.mem_filter.mp hm2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf2
      rcases List.mem_append.mp hx3 with hxS | hxW
      · have hxInS : m2.key ∈ signers := by rcases List.mem_append.mp hxS with h | h <;> exact (List.mem_filter.mp h).1
        rw [List.contains_iff_mem.mpr hxInS] at hf2; cases hf2.2.2
      · obtain ⟨m1, hm1, hkEq⟩ := List.mem_map.mp hxW
        have hf1 := List.mem_filter.mp hm1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf1
        rw [nodup_map_key_inj hMetasNodup hf1.1 hf2.1 hkEq, hf2.2.1] at hf1; cases hf1.2.1
  exact app hAll4 (by simp) fun x hx4 hxP => by
    have hxEq : x = progId := List.mem_singleton.mp hxP; subst hxEq
    rcases List.mem_append.mp hx4 with hx3 | hxR
    · rcases List.mem_append.mp hx3 with hxS | hxW
      · rcases List.mem_append.mp hxS with h | h <;> exact hProgNotSigner (List.mem_filter.mp h).1
      · obtain ⟨m, hm, hk⟩ := List.mem_map.mp hxW; exact hProgNotMeta (List.mem_map.mpr ⟨m, (List.mem_filter.mp hm).1, hk⟩)
    · obtain ⟨m, hm, hk⟩ := List.mem_map.mp hxR; exact hProgNotMeta (List.mem_map.mpr ⟨m, (List.mem_filter.mp hm).1, hk⟩)

theorem canonicalAccountKeys_length_le (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta) :
    (canonicalAccountKeys progId signers metas).length ≤ signers.length + metas.length + 1 := by
  unfold canonicalAccountKeys; simp only [List.length_append, List.length_singleton]
  have := signers_partition_len signers metas; have := nonSigners_partition_len signers metas
  have := List.length_filter_le (fun m : TxAccMeta => !signers.contains m.key) metas; omega
theorem canonicalAccountKeys_length_single_le (progId signer : Pubkey) (metas : List TxAccMeta) :
    (canonicalAccountKeys progId [signer] metas).length ≤ metas.length + 2 := by
  have := canonicalAccountKeys_length_le progId [signer] metas; simp only [List.length_singleton] at this; omega
theorem canonicalAccountKeys_length_single_le_of_mem (progId signer : Pubkey) (metas : List TxAccMeta)
    (hMem : signer ∈ metas.map TxAccMeta.key) : (canonicalAccountKeys progId [signer] metas).length ≤ metas.length + 1 := by
  obtain ⟨m, hm, hmk⟩ := List.mem_map.mp hMem
  have hDrop : ∀ {p : TxAccMeta → Bool} {xs : List TxAccMeta}, m ∈ xs → p m = false → (xs.filter p).length + 1 ≤ xs.length := by
    intro p xs hmx hp; induction xs with
    | nil => cases hmx
    | cons y rest ih =>
      rcases List.mem_cons.mp hmx with rfl | hr
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]; have := List.length_filter_le p rest; omega
      · have := ih hr; simp only [List.filter_cons, List.length_cons]; cases p y <;> simp <;> omega
  unfold canonicalAccountKeys; simp only [List.length_append, List.length_singleton]
  have hS := signers_partition_len [signer] metas; have := nonSigners_partition_len [signer] metas
  have := hDrop hm (p := fun m' => !([signer].contains m'.key)) (by simp [hmk]); simp only [List.length_singleton] at hS; omega
theorem mkSingleIx_msgSigners_eq (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta) (ixData : ByteArray) :
    msgSigners (mkSingleIxMessage progId signers metas ixData) = writableSigners signers metas ++ readonlySigners signers metas := by
  unfold msgSigners mkSingleIxMessage canonicalAccountKeys; dsimp only
  have hLen : (writableSigners signers metas ++ readonlySigners signers metas).length = signers.length := by
    rw [List.length_append]; exact signers_partition_len signers metas
  rw [← hLen, List.append_assoc (writableSigners signers metas ++ readonlySigners signers metas),
      List.append_assoc (writableSigners signers metas ++ readonlySigners signers metas), List.take_left]
theorem mkSingleIx_msgSigners_mem (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta) (ixData : ByteArray) (k : Pubkey) :
    k ∈ msgSigners (mkSingleIxMessage progId signers metas ixData) ↔ k ∈ signers := by
  rw [mkSingleIx_msgSigners_eq, List.mem_append]; unfold writableSigners readonlySigners
  simp only [List.mem_filter, Bool.not_eq_true']; cases metaIsWritable metas k <;> simp
/-- For a single signer `[signer]`, `msgSigners (mkSingleIxMessage progId [signer] metas ixData) = [signer]`. -/
theorem mkSingleIx_msgSigners (progId signer : Pubkey) (metas : List TxAccMeta) (ixData : ByteArray) :
    msgSigners (mkSingleIxMessage progId [signer] metas ixData) = [signer] := by
  rw [mkSingleIx_msgSigners_eq]; unfold writableSigners readonlySigners
  simp only [List.filter_cons, List.filter_nil]; cases metaIsWritable metas signer <;> rfl
/-- `ixProgramId` of `mkSingleIxMessage` / `mkSingleIxCompiledIx` resolves to `progId`. -/
theorem mkSingleIx_ixProgramId (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta) (ixData : ByteArray) :
    ixProgramId (mkSingleIxMessage progId signers metas ixData) (mkSingleIxCompiledIx progId signers metas ixData) = progId := by
  unfold ixProgramId mkSingleIxMessage mkSingleIxCompiledIx canonicalAccountKeys; dsimp only
  let pfx := writableSigners signers metas ++ readonlySigners signers metas ++
    writableNonSigners signers metas ++ readonlyNonSigners signers metas
  change (pfx ++ [progId]).getD ((pfx ++ [progId]).length - 1) Pubkey.zero = progId
  rw [show (pfx ++ [progId]).length - 1 = pfx.length by simp,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_append_right (Nat.le_refl _)]; simp

private theorem mkSingleIx_meta_decode (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta)
    (ixData : ByteArray) (hMetasNodup : (metas.map TxAccMeta.key).Nodup) {m : TxAccMeta} (hm : m ∈ metas) :
    let msg := mkSingleIxMessage progId signers metas ixData
    let idx := (findKeyIdx m.key msg.accountKeys).getD 0
    idx < msg.accountKeys.length ∧ msg.accountKeys.getD idx Pubkey.zero = m.key ∧ msg.isWritableIndex idx = m.isWritable := by
  intro msg idx
  let wS := writableSigners signers metas; let roS := readonlySigners signers metas
  let wN := writableNonSigners signers metas; let roN := readonlyNonSigners signers metas
  have hSLen : wS.length + roS.length = signers.length := signers_partition_len signers metas
  have hTotalLen : msg.accountKeys.length = wS.length + roS.length + wN.length + roN.length + 1 := by
    change (wS ++ roS ++ wN ++ roN ++ [progId]).length = _; simp only [List.length_append, List.length_singleton]
  have hWrtRule : ∀ i : Nat, msg.isWritableIndex i =
      (decide (i < wS.length) || (decide (wS.length + roS.length ≤ i) && decide (i < wS.length + roS.length + wN.length))) := fun i => by
    unfold SolanaMessage.isWritableIndex
    have h1 : msg.numRequiredSignatures - msg.numReadonlySigned = wS.length := by change signers.length - roS.length = wS.length; omega
    have h3 : msg.accountKeys.length - msg.numReadonlyUnsigned = wS.length + roS.length + wN.length := by
      rw [hTotalLen]; change (wS.length + roS.length + wN.length + roN.length + 1) - (roN.length + 1) = _; omega
    rw [h1, show msg.numRequiredSignatures = wS.length + roS.length from hSLen.symm, h3]
  have hKeyAssoc : msg.accountKeys = wS ++ (roS ++ (wN ++ (roN ++ [progId]))) := by
    change wS ++ roS ++ wN ++ roN ++ [progId] = _; simp [List.append_assoc]
  have finish : ∀ (j : Nat) (b : Bool), findKeyIdx m.key msg.accountKeys = some j → msg.isWritableIndex j = b →
      idx < msg.accountKeys.length ∧ msg.accountKeys.getD idx Pubkey.zero = m.key ∧ msg.isWritableIndex idx = b :=
    fun j _ hF hW =>
      let hG := findKeyIdx_some_getD hF; let hI : idx = j := by dsimp only [idx]; rw [hF]; rfl
      ⟨hI ▸ hG.1, hI ▸ hG.2, hI ▸ hW⟩
  have hMW := metaIsWritable_eq_of_nodup hMetasNodup hm
  by_cases hInS : m.key ∈ signers
  · cases hW : m.isWritable with
    | true =>
      have hMem : m.key ∈ wS := List.mem_filter.mpr ⟨hInS, by rw [hMW, hW]⟩
      obtain ⟨j, hj, hfj⟩ := findKeyIdx_some_of_mem hMem
      exact finish j true (by rw [hKeyAssoc, findKeyIdx_append_left hMem, hfj]) (by rw [hWrtRule]; simp [hj])
    | false =>
      have hNotWS : m.key ∉ wS := fun hc => by have h := (List.mem_filter.mp hc).2; rw [hMW, hW] at h; cases h
      have hMem : m.key ∈ roS := List.mem_filter.mpr ⟨hInS, by simp [hMW, hW]⟩
      obtain ⟨j, hj, hfj⟩ := findKeyIdx_some_of_mem hMem
      exact finish (j + wS.length) false (by rw [hKeyAssoc, findKeyIdx_append_right hNotWS, findKeyIdx_append_left hMem, hfj]; rfl)
        (by rw [hWrtRule]; simp [show ¬ (j + wS.length < wS.length) by omega, show ¬ (wS.length + roS.length ≤ j + wS.length) by omega])
  · have hNotWS : m.key ∉ wS := fun hc => hInS (List.mem_filter.mp hc).1
    have hNotROS : m.key ∉ roS := fun hc => hInS (List.mem_filter.mp hc).1
    cases hW : m.isWritable with
    | true =>
      have hMem : m.key ∈ wN := List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp [hW, hInS]⟩, rfl⟩
      obtain ⟨j, hj, hfj⟩ := findKeyIdx_some_of_mem hMem
      exact finish (j + roS.length + wS.length) true
        (by rw [hKeyAssoc, findKeyIdx_append_right hNotWS, findKeyIdx_append_right hNotROS, findKeyIdx_append_left hMem, hfj]; rfl)
        (by rw [hWrtRule]; simp [show wS.length + roS.length ≤ j + roS.length + wS.length by omega, show j + roS.length + wS.length < wS.length + roS.length + wN.length by omega])
    | false =>
      have hNotWN : m.key ∉ wN := fun hc => by
        obtain ⟨m', hm', hk⟩ := List.mem_map.mp hc; have hf := List.mem_filter.mp hm'
        rw [nodup_map_key_inj hMetasNodup hf.1 hm hk, hW] at hf; simp at hf
      have hMem : m.key ∈ roN := List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by simp [hW, hInS]⟩, rfl⟩
      obtain ⟨j, hj, hfj⟩ := findKeyIdx_some_of_mem hMem
      exact finish (j + wN.length + roS.length + wS.length) false
        (by rw [hKeyAssoc, findKeyIdx_append_right hNotWS, findKeyIdx_append_right hNotROS, findKeyIdx_append_right hNotWN, findKeyIdx_append_left hMem, hfj]; rfl)
        (by rw [hWrtRule]; simp [show ¬ (j + wN.length + roS.length + wS.length < wS.length) by omega, show ¬ (j + wN.length + roS.length + wS.length < wS.length + roS.length + wN.length) by omega])

/-- `toTxAccMetas` of `mkSingleIxMessage` / `mkSingleIxCompiledIx` recovers `metas` verbatim. -/
theorem mkSingleIx_toTxAccMetas (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta)
    (ixData : ByteArray) (hMetasNodup : (metas.map TxAccMeta.key).Nodup) :
    toTxAccMetas (mkSingleIxMessage progId signers metas ixData) (mkSingleIxCompiledIx progId signers metas ixData) = metas := by
  unfold toTxAccMetas mkSingleIxCompiledIx; dsimp only; rw [List.map_map]
  apply List.ext_getElem (by simp)
  intro i _ hi2; simp only [List.getElem_map, Function.comp_def]
  have hDec := mkSingleIx_meta_decode progId signers metas ixData hMetasNodup (List.getElem_mem hi2)
  cases hm : metas[i]'hi2 with
  | mk k w => rw [hm] at hDec; dsimp only at hDec ⊢; congr 1; exact hDec.2.1; exact hDec.2.2

/-- Multi-signer `SanitizedTx` builder for duplicate-free `signers` and `metas`. -/
theorem mkSingleIx_sanitizedTx_multi {verifySig : Ed25519Verifier} {msgBytes : ByteArray} {c : Chain}
    (progId : Pubkey) (signers : List Pubkey) (metas : List TxAccMeta) (ixData : ByteArray) (sigOf : Pubkey → ByteArray)
    (hMetasNodup : (metas.map TxAccMeta.key).Nodup) (hSignersNodup : signers.Nodup)
    (hProgNotMeta : progId ∉ metas.map TxAccMeta.key) (hProgNotSigner : progId ∉ signers)
    (hKeysBound : (canonicalAccountKeys progId signers metas).length ≤ MAX_TX_ACCOUNTS)
    (hMetasBound : metas.length ≤ MAX_TX_ACCOUNTS) (hDataBound : ixData.size ≤ PACKET_DATA_SIZE)
    (hChainBound : ChainDataBounded c) (hSigsValid : ∀ s ∈ signers, verifySig s msgBytes (sigOf s)) :
    let msg := mkSingleIxMessage progId signers metas ixData
    SanitizedTx verifySig msgBytes c msg ((msgSigners msg).map sigOf) := by
  intro msg
  have hSLen := signers_partition_len signers metas
  have hKeyLen : msg.accountKeys.length = (writableSigners signers metas).length + (readonlySigners signers metas).length +
      (writableNonSigners signers metas).length + (readonlyNonSigners signers metas).length + 1 := by
    unfold msg mkSingleIxMessage canonicalAccountKeys; simp only [List.length_append, List.length_singleton]
  have hNumSigsLe : msg.numRequiredSignatures ≤ msg.accountKeys.length := by change signers.length ≤ msg.accountKeys.length; omega
  have hSigsLen : ((msgSigners msg).map sigOf).length = msg.numRequiredSignatures := by rw [List.length_map, msgSigners_length msg hNumSigsLe]
  exact
    { keysNodup      := canonicalAccountKeys_nodup progId signers metas hMetasNodup hSignersNodup hProgNotMeta hProgNotSigner
      keysBounded    := hKeysBound
      numSigsLeKeys  := hNumSigsLe
      roSignedLeSigs := by change (readonlySigners signers metas).length ≤ signers.length; omega
      roUnsignedLeUn := by change (readonlyNonSigners signers metas).length + 1 ≤ msg.accountKeys.length - signers.length; omega
      sigsLenEq      := hSigsLen
      sigsValid      := fun i hi => by
        have hiMsg : i < (msgSigners msg).length := by rw [msgSigners_length msg hNumSigsLe]; exact hi
        have hKeyEq : (msgSigners msg)[i]'hiMsg = msg.accountKeys[i]'(Nat.lt_of_lt_of_le hi hNumSigsLe) := List.getElem_take
        rw [List.getElem_map, hKeyEq]
        exact hSigsValid _ (by rw [← hKeyEq]; exact (mkSingleIx_msgSigners_mem progId signers metas ixData _).mp (List.getElem_mem hiMsg))
      ixsValid       := fun ix' hix' => by
        simp only [msg, mkSingleIxMessage, List.mem_singleton] at hix'; subst hix'
        refine ⟨by change msg.accountKeys.length - 1 < msg.accountKeys.length; omega, fun idx hidx => ?_, by simp [mkSingleIxCompiledIx, hMetasBound], hDataBound⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hidx; exact (mkSingleIx_meta_decode progId signers metas ixData hMetasNodup hm).1
      chainDataBound := hChainBound }
/-- Single-signer `SanitizedTx` builder. -/
theorem mkSingleIx_sanitizedTx {verifySig : Ed25519Verifier} {msgBytes sig : ByteArray} {c : Chain}
    (progId signer : Pubkey) (metas : List TxAccMeta) (ixData : ByteArray)
    (hMetasNodup : (metas.map TxAccMeta.key).Nodup) (hProgNotMeta : progId ∉ metas.map TxAccMeta.key) (hProgNeSigner : progId ≠ signer)
    (hKeysBound : (canonicalAccountKeys progId [signer] metas).length ≤ MAX_TX_ACCOUNTS)
    (hMetasBound : metas.length ≤ MAX_TX_ACCOUNTS) (hDataBound : ixData.size ≤ PACKET_DATA_SIZE)
    (hChainBound : ChainDataBounded c) (hSig : verifySig signer msgBytes sig) :
    SanitizedTx verifySig msgBytes c (mkSingleIxMessage progId [signer] metas ixData) [sig] := by
  simpa [mkSingleIx_msgSigners] using mkSingleIx_sanitizedTx_multi (verifySig := verifySig) (msgBytes := msgBytes)
    (c := c) progId [signer] metas ixData (fun _ => sig) hMetasNodup (by simp) hProgNotMeta (by simpa using hProgNeSigner)
    hKeysBound hMetasBound hDataBound hChainBound (fun s hs => by rw [List.mem_singleton.mp hs]; exact hSig)

/-! ### 2. Constructive `executeChainTxn` Liveness & `SanitizedTx` Combinators -/

private theorem txAccSpecsAux_signers_ext (c : Chain) (allMetas : List TxAccMeta)
    {s1 s2 : List Pubkey} (hExt : ∀ k, k ∈ s1 ↔ k ∈ s2) :
    ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      txAccSpecsAux c allMetas s1 seenRev ms = txAccSpecsAux c allMetas s2 seenRev ms := by
  intro seenRev ms; induction ms generalizing seenRev with
  | nil => rfl
  | cons m _ ih =>
    unfold txAccSpecsAux
    have hCont : s1.contains m.key = s2.contains m.key := by
      cases h1 : s1.contains m.key with
      | true => exact (List.contains_iff_mem.mpr ((hExt m.key).mp (List.contains_iff_mem.mp h1))).symm
      | false =>
        cases h2 : s2.contains m.key with
        | false => rfl
        | true => rw [List.contains_iff_mem.mpr ((hExt m.key).mpr (List.contains_iff_mem.mp h2))] at h1; cases h1
    rw [hCont, ih (m.key :: seenRev)]

theorem serializeTx_signers_ext (c : Chain) (metas : List TxAccMeta) {s1 s2 : List Pubkey}
    (hExt : ∀ k, k ∈ s1 ↔ k ∈ s2) (ix : ByteArray) (progId : Pubkey) :
    serializeTx c metas s1 ix progId = serializeTx c metas s2 ix progId := by
  unfold serializeTx serializeMem txAccSpecs; rw [txAccSpecsAux_signers_ext c metas hExt [] metas]
theorem commitTx_signers_ext (c : Chain) (metas : List TxAccMeta) {s1 s2 : List Pubkey}
    (hExt : ∀ k, k ∈ s1 ↔ k ∈ s2) (sPost : SvmState) : commitTx c metas s1 sPost = commitTx c metas s2 sPost := by
  unfold commitTx txAccSpecs; simp only [txAccSpecsAux_signers_ext c metas hExt [] metas]
/-- When `entrypoint` succeeds with `.ok () sPost`, `executeChainTxn` reduces to `commitTx`. -/
theorem executeChainTxn_of_ok (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) {sPost : SvmState}
    (hOk : entrypoint ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    executeChainTxn c progId entrypoint metas signers ix = commitTx c metas signers sPost := by
  unfold executeChainTxn; dsimp only; rw [hOk]
theorem executeChainTxnWithCpi_of_ok (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler) {sPost : SvmState}
    (hOk : entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    executeChainTxnWithCpi c progId entrypoint metas signers ix hCpi = commitTx c metas signers sPost := by
  unfold executeChainTxnWithCpi; dsimp only; rw [hOk]
theorem execMultiIxTx_single_of_ok (c : Chain) (progId : Pubkey) (entrypoint : Ptr → SolanaM Unit)
    (hCpi : VerifyCpiHandler) (extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain)
    (msg : SolanaMessage) (cix : CompiledIx) {sPost : SvmState} (hIxs : msg.instructions = [cix])
    (hPid : ixProgramId msg cix = progId)
    (hOk : entrypoint ACC_MEM_LO (serializeTxWithCpi c (toTxAccMetas msg cix) (msgSigners msg) cix.data progId hCpi) = .ok () sPost) :
    execMultiIxTx progId entrypoint hCpi extExec msg c = commitTx c (toTxAccMetas msg cix) (msgSigners msg) sPost := by
  unfold execMultiIxTx; rw [hIxs]; unfold execCompiledIxs execCompiledIx
  simp only [hPid, beq_self_eq_true, ↓reduceIte, hOk, execCompiledIxs]

/-- **MASTER SINGLE-TX `SanitizedTx` LIVENESS COMBINATOR (`sanitized_singleIx_liveness`)**. -/
theorem sanitized_singleIx_liveness {verifySig : Ed25519Verifier} {msgBytes sig : ByteArray}
    {c : Chain} {progId u : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {metas : List TxAccMeta} {ixData : ByteArray} {sPost : SvmState}
    (hMetasNodup : (metas.map TxAccMeta.key).Nodup)
    (hProgNotMeta : progId ∉ metas.map TxAccMeta.key) (hProgNeSigner : progId ≠ u)
    (hLen : metas.length + 2 ≤ MAX_TX_ACCOUNTS) (hDataBound : ixData.size ≤ PACKET_DATA_SIZE)
    (hChainBound : ChainDataBounded c) (hSig : verifySig u msgBytes sig)
    (hOk : entrypoint ACC_MEM_LO (serializeTx c metas [u] ixData progId) = .ok () sPost) :
    ∃ (msg : SolanaMessage) (cix : CompiledIx),
      SanitizedTx verifySig msgBytes c msg [sig] ∧ msg.instructions = [cix] ∧
      msgSigners msg = [u] ∧ ixProgramId msg cix = progId ∧ toTxAccMetas msg cix = metas ∧ cix.data = ixData ∧
      entrypoint ACC_MEM_LO (serializeTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data (ixProgramId msg cix)) = .ok () sPost ∧
      executeChainTxn c (ixProgramId msg cix) entrypoint (toTxAccMetas msg cix) (msgSigners msg) cix.data = commitTx c metas [u] sPost := by
  let msg := mkSingleIxMessage progId [u] metas ixData; let cix := mkSingleIxCompiledIx progId [u] metas ixData
  have hSan := mkSingleIx_sanitizedTx progId u metas ixData hMetasNodup hProgNotMeta hProgNeSigner
    (Nat.le_trans (canonicalAccountKeys_length_single_le progId u metas) hLen) (by omega) hDataBound hChainBound hSig
  have hS := mkSingleIx_msgSigners progId u metas ixData; have hP := mkSingleIx_ixProgramId progId [u] metas ixData
  have hM := mkSingleIx_toTxAccMetas progId [u] metas ixData hMetasNodup
  exact ⟨msg, cix, hSan, rfl, hS, hP, hM, rfl, by rw [hM, hS, hP]; exact hOk,
    by rw [hM, hS, hP]; exact executeChainTxn_of_ok c progId entrypoint metas [u] ixData hOk⟩

/-- Multi-signer `SanitizedTx` liveness combinator for arbitrary duplicate-free `signers`. -/
theorem sanitized_singleIx_liveness_multi {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {progId : Pubkey} {entrypoint : Ptr → SolanaM Unit}
    {signers : List Pubkey} {metas : List TxAccMeta} {ixData : ByteArray} (sigOf : Pubkey → ByteArray) {sPost : SvmState}
    (hMetasNodup : (metas.map TxAccMeta.key).Nodup) (hSignersNodup : signers.Nodup)
    (hProgNotMeta : progId ∉ metas.map TxAccMeta.key) (hProgNotSigner : progId ∉ signers)
    (hLen : signers.length + metas.length + 1 ≤ MAX_TX_ACCOUNTS)
    (hDataBound : ixData.size ≤ PACKET_DATA_SIZE) (hChainBound : ChainDataBounded c)
    (hSigsValid : ∀ s ∈ signers, verifySig s msgBytes (sigOf s))
    (hOk : entrypoint ACC_MEM_LO (serializeTx c metas signers ixData progId) = .ok () sPost) :
    ∃ (msg : SolanaMessage) (cix : CompiledIx),
      SanitizedTx verifySig msgBytes c msg ((msgSigners msg).map sigOf) ∧ msg.instructions = [cix] ∧
      (∀ k, k ∈ msgSigners msg ↔ k ∈ signers) ∧ ixProgramId msg cix = progId ∧ toTxAccMetas msg cix = metas ∧ cix.data = ixData ∧
      entrypoint ACC_MEM_LO (serializeTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data (ixProgramId msg cix)) = .ok () sPost ∧
      executeChainTxn c (ixProgramId msg cix) entrypoint (toTxAccMetas msg cix) (msgSigners msg) cix.data = commitTx c metas signers sPost := by
  let msg := mkSingleIxMessage progId signers metas ixData; let cix := mkSingleIxCompiledIx progId signers metas ixData
  have hSan := mkSingleIx_sanitizedTx_multi progId signers metas ixData sigOf hMetasNodup hSignersNodup
    hProgNotMeta hProgNotSigner (Nat.le_trans (canonicalAccountKeys_length_le progId signers metas) hLen)
    (by omega) hDataBound hChainBound hSigsValid
  have hMem := mkSingleIx_msgSigners_mem progId signers metas ixData; have hP := mkSingleIx_ixProgramId progId signers metas ixData
  have hM := mkSingleIx_toTxAccMetas progId signers metas ixData hMetasNodup
  have hSer := serializeTx_signers_ext c metas hMem ixData progId; have hCom := commitTx_signers_ext c metas hMem sPost
  have hD : cix.data = ixData := rfl
  exact ⟨msg, cix, hSan, rfl, hMem, hP, hM, hD, by rw [hM, hP, hD, hSer]; exact hOk,
    by rw [hM, hP, hD, executeChainTxn_of_ok c progId entrypoint metas (msgSigners msg) ixData (by rw [hSer]; exact hOk), hCom]⟩

/-! ### 3. `serializeTx` Slot Precondition & `commitTx` Post-State Readback Helpers -/

/-- When `(metas.map TxAccMeta.key).Nodup`, every slot `j < metas.length` is non-duplicate. -/
theorem txAccSpecs_all_nonDup_of_nodup (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (hNodup : (metas.map TxAccMeta.key).Nodup) :
    ∀ (j : Nat) (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
  have hAux : ∀ (ms : List TxAccMeta) (seenRev : List Pubkey), (seenRev.reverse ++ ms.map TxAccMeta.key).Nodup →
      ∀ sp ∈ txAccSpecsAux c metas signers seenRev ms, sp.isDup = false := by
    intro ms; induction ms with
    | nil => intro _ _ _ h; cases h
    | cons m tl ih =>
      intro seenRev hnd sp hsp
      have hNotSeen : m.key ∉ seenRev.reverse := fun hin => (List.nodup_append.mp hnd).2.2 m.key hin m.key List.mem_cons_self rfl
      unfold txAccSpecsAux at hsp; dsimp only at hsp; rw [findKeyIdx_none_of_not_mem hNotSeen] at hsp
      rcases List.mem_cons.mp hsp with rfl | htl
      · rfl
      · exact ih (m.key :: seenRev) (by simpa [List.reverse_cons, List.append_assoc] using hnd) sp htl
  intro j hj; exact hAux metas [] (by simpa using hNodup) _ (List.getElem_mem _)

/-- Derive `AgaveTxBounds` directly from `ChainDataBounded`, `metas.length ≤ 255`, and `ix.size ≤ 1232`. -/
theorem agaveTxBounds_of_chainDataBounded (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hBound : ChainDataBounded c) (hLen : metas.length ≤ MAX_TX_ACCOUNTS) (hIx : ix.size ≤ PACKET_DATA_SIZE) :
    AgaveTxBounds c metas signers ix := by
  have hEach : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH := fun k => by
    unfold Chain.acctOrEmpty; cases h : c.accts k with | none => exact Nat.zero_le _ | some a => exact hBound k a h
  have hCons : ∀ sp rest, totalAccsBytes (sp :: rest) = sp.stride.toNat + totalAccsBytes rest := fun _ _ => rfl
  have hM : MAX_PERMITTED_DATA_LENGTH = 10 * 1024 * 1024 := rfl; have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hTotAux : ∀ (seenRev : List Pubkey) (ms : List TxAccMeta),
      totalAccsBytes (txAccSpecsAux c metas signers seenRev ms) ≤ ms.length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) := by
    intro seenRev ms; induction ms generalizing seenRev with
    | nil => simp [txAccSpecsAux, totalAccsBytes, accOffsetNat]
    | cons m _ ih =>
      unfold txAccSpecsAux; dsimp only; rw [hCons, List.length_cons, Nat.succ_mul]; have hRest := ih (m.key :: seenRev)
      cases findKeyIdx m.key seenRev.reverse with
      | some _ => change (8 : UInt64).toNat + _ ≤ _; have : (8 : UInt64).toNat = 8 := rfl; rw [hM, hR] at hRest ⊢; omega
      | none =>
        have hSz := hEach m.key
        have hDN : (UInt64.ofNat (c.acctOrEmpty m.key).data.size).toNat = (c.acctOrEmpty m.key).data.size := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hM] at hSz; omega)]
        have hBd := (accStride_bounds (UInt64.ofNat (c.acctOrEmpty m.key).data.size) (by rw [hDN, hR]; rw [hM] at hSz; omega)).2
        rw [hDN] at hBd; change (((UInt64.ofNat (c.acctOrEmpty m.key).data.size) + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat + _ ≤ _; omega
  have hTot := hTotAux [] metas
  have hLo : ACC_MEM_LO.toNat = 0x400000000 := rfl; have hP : PACKET_DATA_SIZE = 1232 := rfl; have hMax : MAX_TX_ACCOUNTS = 255 := rfl
  refine ⟨hLen, fun m _ => by have := hEach m.key; rw [hM] at this; rw [hR]; omega, ?_⟩
  have hMul : metas.length * (MAX_PERMITTED_DATA_LENGTH + ABI.accStrideRoundAdd.toNat) ≤ 255 * (10 * 1024 * 1024 + 10343) := by
    rw [hM, hR]; exact Nat.mul_le_mul_right _ (by rw [hMax] at hLen; exact hLen)
  change ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecsAux c metas signers [] metas) + 8 + ix.size + 32 < 2 ^ 64
  rw [hP] at hIx; rw [hLo]; omega

theorem metaIsWritable_of_getElem (metas : List TxAccMeta) {j : Nat} (hj : j < metas.length)
    (hw : (metas[j]'hj).isWritable = true) : metaIsWritable metas (metas[j]'hj).key = true := by
  unfold metaIsWritable; rw [List.any_eq_true]; exact ⟨metas[j]'hj, List.getElem_mem hj, by simp [hw]⟩

section SlotReadback
variable (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)

theorem serializeTx_slot_nonDup (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (serializeTx c metas signers ix progId).readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = ABI.nonDupMarker :=
  (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.1
theorem serializeTx_slot_accKey (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    accKey (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = (metas[j]'hj).key :=
  (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.1
theorem serializeTx_slot_accOwner (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    accOwner (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = (c.acctOrEmpty (metas[j]'hj).key).owner :=
  (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.2.1
theorem serializeTx_slot_accDataLen (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size :=
  (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.2.2.2.1
theorem serializeTx_slot_accIsSigner (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (serializeTx c metas signers ix progId).readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsSignerOffset) ≠ 0 ↔
      (metas[j]'hj).key ∈ signers :=
  (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.2.2.2.2.1
theorem serializeTx_slot_accIsWritable (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    (serializeTx c metas signers ix progId).readU8 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ≠ 0 ↔
      metaIsWritable metas (metas[j]'hj).key = true :=
  (serializeTx_slot_info c metas signers ix progId hB hj hnd).2.2.2.2.2.2.2.2.1
theorem serializeTx_slot_readU8_at (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {acct : ChainAcct} (hAcct : c.accts (metas[j]'hj).key = some acct) (off : UInt64) (hfit : off.toNat < acct.data.size) :
    (serializeTx c metas signers ix progId).readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) = byteArrayRead acct.data off.toNat := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = acct := by unfold Chain.acctOrEmpty; rw [hAcct]
  have h := serializeTx_slot_readU8 c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact hfit); rw [UInt64.ofNat_toNat, hOr] at h; exact h
theorem serializeTx_slot_readU32_at (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {acct : ChainAcct} (hAcct : c.accts (metas[j]'hj).key = some acct) (off : UInt64) (hfit : off.toNat + 4 ≤ acct.data.size) :
    (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) = byteArrayReadU32 acct.data off.toNat := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = acct := by unfold Chain.acctOrEmpty; rw [hAcct]
  have h := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact hfit); rw [UInt64.ofNat_toNat, hOr] at h; exact h
theorem serializeTx_slot_readU64_at (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {acct : ChainAcct} (hAcct : c.accts (metas[j]'hj).key = some acct) (off : UInt64) (hfit : off.toNat + 8 ≤ acct.data.size) :
    (serializeTx c metas signers ix progId).readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) = byteArrayReadU64 acct.data off.toNat := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = acct := by unfold Chain.acctOrEmpty; rw [hAcct]
  have h := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact hfit); rw [UInt64.ofNat_toNat, hOr] at h; exact h
theorem serializeTx_slot_readPubkey_at (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {acct : ChainAcct} (hAcct : c.accts (metas[j]'hj).key = some acct) (off : UInt64) (hfit : off.toNat + 32 ≤ acct.data.size) :
    readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) = byteArrayReadPubkey acct.data off.toNat := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = acct := by unfold Chain.acctOrEmpty; rw [hAcct]
  have h := serializeTx_slot_readPubkey c metas signers ix progId hB hj hnd off.toNat (by rw [hOr]; exact hfit); rw [UInt64.ofNat_toNat, hOr] at h; exact h
theorem serializeTx_slot_splAmount (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {acct : ChainAcct} (hAcct : c.accts (metas[j]'hj).key = some acct) (hSz : 72 ≤ acct.data.size) :
    splBalance (serializeTx c metas signers ix progId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = acct.splAmount :=
  serializeTx_slot_readU64_at c metas signers ix progId hB hj hnd hAcct SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega)
theorem serializeTx_ix_readU8 (hB : AgaveTxBounds c metas signers ix) (off : Nat) (hfit : off < ix.size) :
    (serializeTx c metas signers ix progId).readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat off) = byteArrayRead ix off :=
  serializeTx_ix_byte c metas signers ix progId hB.2.2 hfit

/-- Any data write `[dataPtr p_i + off .. + len)` in non-dup slot `i` is disjoint from
    `inSlotOwnerDataLen` of ANY non-dup slot `j` (`i = j` or `i ≠ j`). -/
theorem inSlotOwnerDataLen_disj_data_write (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (off : UInt64) (len : Nat) (hfit : off.toNat + len ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    {x : UInt64} (hx : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + off) len x := by
  intro hin
  have hPiHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (serializeTx_slot_info c metas signers ix Pubkey.zero hB hi hndi).2.1
  have hPjHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (serializeTx_slot_info c metas signers ix Pubkey.zero hB hj hndj).2.1
  have hDi : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hBase : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + off).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 88 + off.toNat := by
    rw [u64_add_toNat_noWrap (by omega), hDi]
  have h40 : (40 : UInt64).toNat = 40 := rfl; have h80 : (80 : UInt64).toNat = 80 := rfl
  have hxB : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 := by
    rcases hx with h | h
    · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega), h40] at h1 h2; exact ⟨by omega, by omega⟩
    · have h1 := h.1; have h2 := h.2; rw [u64_add_toNat_noWrap (by omega), h80] at h1 h2; exact ⟨by omega, by omega⟩
  have hin1 := hin.1; have hin2 := hin.2
  by_cases hij : j = i
  · subst hij; omega
  · have hD := serializeTx_nonDup_disj_slots c metas signers ix Pubkey.zero hB hj hi hij hndj hndi; dsimp only at hD; rcases hD with h | h <;> omega
theorem inSlotOwnerDataLen_disj_data_span (hB : AgaveTxBounds c metas signers ix)
    {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (off len : UInt64) (hfit : off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size)
    {x : UInt64} (hx : inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x) :
    ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) + off) len x := fun hin =>
  inSlotOwnerDataLen_disj_data_write c metas signers ix hB hi hj hndi hndj off len.toNat hfit hx ⟨hin.1, hin.2⟩
/-- Post-commit `UInt64` data-offset readback on a writable non-dup slot. -/
theorem commitTx_writable_slot_u64 (sPost : SvmState) {k : Pubkey} {oldAcct : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) (hw : (metas[j]'hj).isWritable = true)
    (hMetaEq : ∀ x : UInt64, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (off : UInt64) (hfit : off.toNat + 8 ≤ oldAcct.data.size) {val : UInt64}
    (hPost : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) = val) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ byteArrayReadU64 a'.data off.toNat = val := by
  have hWrt : metaIsWritable metas k = true := by rw [← hkj]; exact metaIsWritable_of_getElem metas hj hw
  obtain ⟨a', hGet', hOwn', hSz', _, _, _, _, hU64', _⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost k oldAcct hB hOld j hj hkj hnd hWrt (fun x hx => hMetaEq x (Or.inl hx)) (fun x hx => hMetaEq x (Or.inr hx))
  have hR := hU64' off.toNat hfit; rw [UInt64.ofNat_toNat] at hR; exact ⟨a', hGet', hOwn', hSz', hR.trans hPost⟩
/-- Post-commit SPL `splAmount` readback on a writable non-dup slot. -/
theorem commitTx_writable_slot_splAmount (sPost : SvmState) {k : Pubkey} {oldAcct : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct) (hSz : 72 ≤ oldAcct.data.size)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) (hw : (metas[j]'hj).isWritable = true)
    (hMetaEq : ∀ x : UInt64, inSlotOwnerDataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) x → sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {val : UInt64} (hPost : splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = val) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.splAmount = val :=
  commitTx_writable_slot_u64 c metas signers ix progId sPost hB hOld hj hkj hnd hw hMetaEq SPL_TOKEN_AMOUNT_OFF (by have : SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; omega) hPost

end SlotReadback

/-! ### 4. Generic Bounded Multi-Step Trace Liveness (`DispatchTrace`) -/

/-- Generic bounded multi-step entrypoint trace tracking exact succeeding tx count `n : Nat`
    interleaved with zero-cost non-decreasing slot advances (`tick`). -/
inductive DispatchTrace (entrypoint : Ptr → SolanaM Unit) : SvmState → SvmState → Nat → Prop where
  | refl (s : SvmState) : DispatchTrace entrypoint s s 0
  | tick {s s' : SvmState} {n : Nat} (newSlot : UInt64) (hGe : s.slot.toNat ≤ newSlot.toNat)
      (hRest : DispatchTrace entrypoint { s with slot := newSlot } s' n) : DispatchTrace entrypoint s s' n
  | step {s s1 s2 : SvmState} {n : Nat} (input : Ptr) (hOk : entrypoint input s = .ok () s1)
      (hRest : DispatchTrace entrypoint s1 s2 n) : DispatchTrace entrypoint s s2 (n + 1)

theorem DispatchTrace.single {entrypoint : Ptr → SolanaM Unit} {s s1 : SvmState}
    (input : Ptr) (hOk : entrypoint input s = .ok () s1) : DispatchTrace entrypoint s s1 1 := .step input hOk (.refl s1)
theorem DispatchTrace.singleTick {entrypoint : Ptr → SolanaM Unit} {s : SvmState}
    (newSlot : UInt64) (hGe : s.slot.toNat ≤ newSlot.toNat) : DispatchTrace entrypoint s { s with slot := newSlot } 0 :=
  .tick newSlot hGe (.refl _)
theorem DispatchTrace.trans {entrypoint : Ptr → SolanaM Unit} {s0 s1 s2 : SvmState} {n1 n2 : Nat}
    (h1 : DispatchTrace entrypoint s0 s1 n1) (h2 : DispatchTrace entrypoint s1 s2 n2) : DispatchTrace entrypoint s0 s2 (n1 + n2) := by
  induction h1 with
  | refl => simpa using h2
  | tick ns hGe _ ih => exact .tick ns hGe (ih h2)
  | step input hOk _ ih => simpa [Nat.add_assoc, Nat.add_comm 1 n2] using DispatchTrace.step input hOk (ih h2)
theorem DispatchTrace.snoc {entrypoint : Ptr → SolanaM Unit} {s0 s1 s2 : SvmState} {n : Nat}
    (hTr : DispatchTrace entrypoint s0 s1 n) (input : Ptr) (hOk : entrypoint input s1 = .ok () s2) : DispatchTrace entrypoint s0 s2 (n + 1) :=
  hTr.trans (.single input hOk)
theorem DispatchTrace.preserves {entrypoint : Ptr → SolanaM Unit} {Inv : SvmState → Prop}
    (hStep : ∀ input s s', Inv s → entrypoint input s = .ok () s' → Inv s')
    (hTick : ∀ s newSlot, Inv s → s.slot.toNat ≤ newSlot.toNat → Inv { s with slot := newSlot })
    {s0 sN : SvmState} {n : Nat} (hTr : DispatchTrace entrypoint s0 sN n) (hInit : Inv s0) : Inv sN := by
  induction hTr with
  | refl => exact hInit
  | tick ns hGe _ ih => exact ih (hTick _ ns hInit hGe)
  | step input hOk _ ih => exact ih (hStep input _ _ hInit hOk)

end LeanSVM.Verify.ChainLiveness

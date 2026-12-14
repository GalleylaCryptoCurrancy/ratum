import LeanSVM.Verify.ForwardRules
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.WireAuto
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.TypedIx
import LeanSVM.Verify.TypedArrayExt

/-!
# Forward symbolic transaction execution

Exact success certificates compose across binds. The transaction compiler uses the existing
Agave target-transaction constructor and the data-only commit frame.
-/

namespace LeanSVM.Verify.TxForward

open LeanSVM ExecAuto FrameAuto MathSpecs TxBuilderAuto TxCommitFrame WireAuto CpiBufAuto
open PeelFrameAuto (pubkeyIsZero pubkeyIsZero_ok_iff)

/-- A successful execution with a memory footprint, monotone stack, and unchanged clock. -/
structure TxExecState {α : Type} (W : Ptr → Prop) (m : SolanaM α) (s : SvmState)
    (r : α) (s' : SvmState) : Prop where
  run : m s = .ok r s'
  mem : MemStackOr s s' W
  spGe : s'.stackSp.toNat ≤ s.stackSp.toNat
  slotEq : s'.slot = s.slot
  clockUnixTs : s'.unixTimestamp = s.unixTimestamp
  clockEpoch : s'.epoch = s.epoch

/-- A successful execution with a rich certificate and a result-dependent postcondition. -/
def TxExecution {α : Type} (W : Ptr → Prop) (m : SolanaM α) (s : SvmState)
    (P : α → SvmState → Prop) : Prop :=
  ∃ r t, TxExecState W m s r t ∧ P r t

section Algebra

variable {α β : Type} {W V : Ptr → Prop} {m n : SolanaM α} {f : α → SolanaM β}
  {s t u : SvmState} {a : α} {b : β} {P : α → SvmState → Prop}

theorem TxExecState.of_meta (run : m s = .ok a t) (mem : MemStackOr s t W)
    (sp : t.stackSp.toNat ≤ s.stackSp.toNat) (hMeta : PreservesMeta m) : TxExecState W m s a t :=
  let h := hMeta s a t run
  ⟨run, mem, sp, h.1, h.2.2.2.2.1, h.2.2.1⟩

theorem TxExecState.weaken (h : TxExecState W m s a t) (sub : ∀ p, W p → V p) :
    TxExecState V m s a t :=
  { h with mem := h.mem.weaken sub }

theorem TxExecState.toExecOk (h : TxExecState W m s a t) (post : P a t) : ExecOk m s P :=
  ExecOk.of_eq h.run post

theorem TxExecState.toExecFramed (h : TxExecState W m s a t) (sp : t.stackSp = s.stackSp)
    (post : P a t) : ExecFramed m s W P :=
  ExecFramed.of_eq h.run h.mem sp post

/-- A fixed-stack execution can be enriched using an independent metadata preservation proof. -/
theorem TxExecution.of_framed (h : ExecFramed m s W P) (hMeta : PreservesMeta m) :
    TxExecution W m s P := by
  obtain ⟨r, t, run, mem, sp, post⟩ := h
  exact ⟨r, t, TxExecState.of_meta run mem (by rw [sp]; exact Nat.le_refl _) hMeta, post⟩

/-- The exact number of bytes consumed is the difference between the concrete stack pointers. -/
theorem TxExecState.stackStep (h : TxExecState W m s a t) :
    StackStep s t (s.stackSp.toNat - t.stackSp.toNat) :=
  ⟨by have := h.spGe; omega, h.spGe⟩

theorem TxExecState.stackRoom (h : TxExecState W m s a t) {need : Nat}
    (room : StackRoom s (need + (s.stackSp.toNat - t.stackSp.toNat))) : StackRoom t need :=
  h.stackStep.room_after room

theorem fwd_bind (h : TxExecState W m s a t) (k : TxExecState V (f a) t b u) :
    TxExecState (fun p => W p ∨ V p) (m >>= f) s b u :=
  ⟨(bind_ok_iff ..).mpr ⟨a, t, h.run, k.run⟩, h.mem.trans_union k.mem,
    Nat.le_trans k.spGe h.spGe, k.slotEq.trans h.slotEq,
    k.clockUnixTs.trans h.clockUnixTs, k.clockEpoch.trans h.clockEpoch⟩

theorem fwd_bind_pure (h : TxExecState W m s a t) (f : α → β) :
    TxExecState W (m >>= fun x => pure (f x)) s (f a) t :=
  ⟨(bind_ok_iff ..).mpr ⟨a, t, h.run, rfl⟩, h.mem, h.spGe, h.slotEq, h.clockUnixTs, h.clockEpoch⟩

theorem fwd_if_true {c : Prop} [Decidable c] (hc : c) (h : TxExecState W m s a t) :
    TxExecState W (if c then m else n) s a t := by
  rwa [ite_eq_left hc]

theorem fwd_if_false {c : Prop} [Decidable c] (hc : ¬ c) (h : TxExecState W n s a t) :
    TxExecState W (if c then m else n) s a t := by
  rwa [ite_eq_right hc]

theorem fwd_dispatch_eq {γ : Type} [BEq γ] [LawfulBEq γ] {op tag : γ}
    (hc : op = tag) (h : TxExecState W m s a t) :
    TxExecState W (if op == tag then m else n) s a t :=
  fwd_if_true (beq_iff_eq.mpr hc) h

/-- An exact successful state-preserving step. Useful for supplying a helper specification. -/
theorem fwd_of_eq (h : m s = .ok a s) : TxExecState (fun _ => False) m s a s :=
  ⟨h, MemStackOr.refl s _, Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_pure (s : SvmState) (a : α) :
    TxExecState (fun _ => False) (pure a) s a s := fwd_of_eq rfl

theorem fwd_require (c : Bool) (err : UInt64) (s : SvmState) (h : c = true) :
    TxExecState (fun _ => False) (SolanaM.require c err) s () s :=
  fwd_of_eq (require_succeeds c err s h)

end Algebra

section Parsers

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {n : Nat}

theorem fwd_parseIxOnly (b : TxSlotBundle c metas signers ix pid n) :
    TxExecState (fun _ => False) (Input.parseIxOnly ACC_MEM_LO) b.sPre
      (UInt64.ofNat metas.length, b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parseIxOnly_ok b)

theorem fwd_nextCursor (b : TxSlotBundle c metas signers ix pid n) {i : Nat} (hi : i < metas.length) :
    TxExecState (fun _ => False) (AccountView.nextCursor (b.slotPtr i)) b.sPre (b.slotPtr (i + 1)) b.sPre :=
  fwd_of_eq (b.nextCursor_at hi)

private theorem marker (b : TxSlotBundle c metas signers ix pid n) {k j : Nat}
    (len : k ≤ n) (nd : ∀ i : Fin n, i.val < k → b.nonDup i = true) (hj : j < k) :
    b.sPre.mem (b.slotPtr j) = ABI.nonDupMarker :=
  (b.slot_info (i := ⟨j, Nat.lt_of_lt_of_le hj len⟩) (nd _ hj)).2.2.1

private theorem nonDup_run {s : SvmState} {p : Ptr} (err : UInt64) (h : s.mem p = ABI.nonDupMarker) :
    AccountView.requireNonDup p err s = .ok () s :=
  (AccountView.requireNonDup_ok_iff ..).mpr ⟨h, rfl⟩

theorem fwd_parse1 (b : TxSlotBundle c metas signers ix pid n) (len : 1 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse1 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse1_ok b len)

theorem fwd_parseStrict1 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 1 ≤ n)
    (nd : ∀ j : Fin n, j.val < 1 → b.nonDup j = true) :
    TxExecState (fun _ => False) (Input.parseStrict1 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre := by
  apply fwd_of_eq
  have hm : ∀ j < 1, AccountView.requireNonDup (b.slotPtr j) err b.sPre = .ok () b.sPre :=
    fun _ hj => nonDup_run err (marker b len nd hj)
  simp only [Input.parseStrict1, Bind.bind, SolanaM.bind, parse1_ok b (Nat.le_trans len b.hLen),
    hm, Nat.reduceLT]
  rfl

theorem fwd_unpack1 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 1 ≤ n)
    (nd : ∀ j : Fin n, j.val < 1 → b.nonDup j = true) :
    TxExecState (fun _ => False) (unpack1 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_parseStrict1 b err len nd

theorem fwd_parse2 (b : TxSlotBundle c metas signers ix pid n) (len : 2 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse2 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, b.slotPtr 1, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse2_ok b len)

theorem fwd_parseStrict2 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 2 ≤ n)
    (nd : ∀ j : Fin n, j.val < 2 → b.nonDup j = true) :
    TxExecState (fun _ => False) (Input.parseStrict2 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, ixSlice b, b.progIdPtr) b.sPre := by
  apply fwd_of_eq
  have hm : ∀ j < 2, AccountView.requireNonDup (b.slotPtr j) err b.sPre = .ok () b.sPre :=
    fun _ hj => nonDup_run err (marker b len nd hj)
  simp only [Input.parseStrict2, Bind.bind, SolanaM.bind, parse2_ok b (Nat.le_trans len b.hLen),
    hm, Nat.reduceLT]
  rfl

theorem fwd_unpack2 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 2 ≤ n)
    (nd : ∀ j : Fin n, j.val < 2 → b.nonDup j = true) :
    TxExecState (fun _ => False) (unpack2 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_parseStrict2 b err len nd

theorem fwd_parse3 (b : TxSlotBundle c metas signers ix pid n) (len : 3 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse3 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse3_ok b len)

theorem fwd_parseStrict3 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 3 ≤ n)
    (nd : ∀ j : Fin n, j.val < 3 → b.nonDup j = true) :
    TxExecState (fun _ => False) (Input.parseStrict3 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, ixSlice b, b.progIdPtr) b.sPre := by
  apply fwd_of_eq
  have hm : ∀ j < 3, AccountView.requireNonDup (b.slotPtr j) err b.sPre = .ok () b.sPre :=
    fun _ hj => nonDup_run err (marker b len nd hj)
  simp only [Input.parseStrict3, Bind.bind, SolanaM.bind, parse3_ok b (Nat.le_trans len b.hLen),
    hm, Nat.reduceLT]
  rfl

theorem fwd_unpack3 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 3 ≤ n)
    (nd : ∀ j : Fin n, j.val < 3 → b.nonDup j = true) :
    TxExecState (fun _ => False) (unpack3 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_parseStrict3 b err len nd

theorem fwd_parse4 (b : TxSlotBundle c metas signers ix pid n) (len : 4 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse4 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse4_ok b len)

theorem fwd_parseStrict4 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 4 ≤ n)
    (nd : ∀ j : Fin n, j.val < 4 → b.nonDup j = true) :
    TxExecState (fun _ => False) (Input.parseStrict4 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, ixSlice b, b.progIdPtr) b.sPre := by
  apply fwd_of_eq
  have hm : ∀ j < 4, AccountView.requireNonDup (b.slotPtr j) err b.sPre = .ok () b.sPre :=
    fun _ hj => nonDup_run err (marker b len nd hj)
  simp only [Input.parseStrict4, Bind.bind, SolanaM.bind, parse4_ok b (Nat.le_trans len b.hLen),
    hm, Nat.reduceLT]
  rfl

theorem fwd_unpack4 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 4 ≤ n)
    (nd : ∀ j : Fin n, j.val < 4 → b.nonDup j = true) :
    TxExecState (fun _ => False) (unpack4 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_parseStrict4 b err len nd

theorem fwd_parse5 (b : TxSlotBundle c metas signers ix pid n) (len : 5 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse5 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse5_ok b len)

theorem fwd_parseStrict5 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 5 ≤ n)
    (nd : ∀ j : Fin n, j.val < 5 → b.nonDup j = true) :
    TxExecState (fun _ => False) (Input.parseStrict5 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, ixSlice b, b.progIdPtr) b.sPre := by
  apply fwd_of_eq
  have hm : ∀ j < 5, AccountView.requireNonDup (b.slotPtr j) err b.sPre = .ok () b.sPre :=
    fun _ hj => nonDup_run err (marker b len nd hj)
  simp only [Input.parseStrict5, Bind.bind, SolanaM.bind, parse5_ok b (Nat.le_trans len b.hLen),
    hm, Nat.reduceLT]
  rfl

theorem fwd_unpack5 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 5 ≤ n)
    (nd : ∀ j : Fin n, j.val < 5 → b.nonDup j = true) :
    TxExecState (fun _ => False) (unpack5 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_parseStrict5 b err len nd

theorem fwd_parse6 (b : TxSlotBundle c metas signers ix pid n) (len : 6 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse6 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse6_ok b len)

theorem fwd_parseStrict6 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 6 ≤ n)
    (nd : ∀ j : Fin n, j.val < 6 → b.nonDup j = true) :
    TxExecState (fun _ => False) (Input.parseStrict6 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, ixSlice b, b.progIdPtr)
      b.sPre := by
  apply fwd_of_eq
  have hm : ∀ j < 6, AccountView.requireNonDup (b.slotPtr j) err b.sPre = .ok () b.sPre :=
    fun _ hj => nonDup_run err (marker b len nd hj)
  simp only [Input.parseStrict6, Bind.bind, SolanaM.bind, parse6_ok b (Nat.le_trans len b.hLen),
    hm, Nat.reduceLT]
  rfl

theorem fwd_unpack6 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 6 ≤ n)
    (nd : ∀ j : Fin n, j.val < 6 → b.nonDup j = true) :
    TxExecState (fun _ => False) (unpack6 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_parseStrict6 b err len nd

theorem fwd_parse7 (b : TxSlotBundle c metas signers ix pid n) (len : 7 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse7 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
        b.slotPtr 5, b.slotPtr 6, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse7_ok b len)

theorem fwd_parseStrict7 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 7 ≤ n)
    (nd : ∀ j : Fin n, j.val < 7 → b.nonDup j = true) :
    TxExecState (fun _ => False) (Input.parseStrict7 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
        b.slotPtr 5, b.slotPtr 6, ixSlice b, b.progIdPtr) b.sPre := by
  apply fwd_of_eq
  have hm : ∀ j < 7, AccountView.requireNonDup (b.slotPtr j) err b.sPre = .ok () b.sPre :=
    fun _ hj => nonDup_run err (marker b len nd hj)
  simp only [Input.parseStrict7, Bind.bind, SolanaM.bind, parse7_ok b (Nat.le_trans len b.hLen),
    hm, Nat.reduceLT]
  rfl

theorem fwd_unpack7 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 7 ≤ n)
    (nd : ∀ j : Fin n, j.val < 7 → b.nonDup j = true) :
    TxExecState (fun _ => False) (unpack7 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
        b.slotPtr 5, b.slotPtr 6, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_parseStrict7 b err len nd

theorem fwd_parse8 (b : TxSlotBundle c metas signers ix pid n) (len : 8 ≤ metas.length) :
    TxExecState (fun _ => False) (Input.parse8 ACC_MEM_LO) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
        b.slotPtr 5, b.slotPtr 6, b.slotPtr 7, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_of_eq (parse8_ok b len)

theorem fwd_parseStrict8 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 8 ≤ n)
    (nd : ∀ j : Fin n, j.val < 8 → b.nonDup j = true) :
    TxExecState (fun _ => False) (Input.parseStrict8 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
        b.slotPtr 5, b.slotPtr 6, b.slotPtr 7, ixSlice b, b.progIdPtr) b.sPre := by
  apply fwd_of_eq
  have hm : ∀ j < 8, AccountView.requireNonDup (b.slotPtr j) err b.sPre = .ok () b.sPre :=
    fun _ hj => nonDup_run err (marker b len nd hj)
  simp only [Input.parseStrict8, Bind.bind, SolanaM.bind, parse8_ok b (Nat.le_trans len b.hLen),
    hm, Nat.reduceLT]
  rfl

theorem fwd_unpack8 (b : TxSlotBundle c metas signers ix pid n) (err : UInt64) (len : 8 ≤ n)
    (nd : ∀ j : Fin n, j.val < 8 → b.nonDup j = true) :
    TxExecState (fun _ => False) (unpack8 ACC_MEM_LO err) b.sPre
      (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4,
        b.slotPtr 5, b.slotPtr 6, b.slotPtr 7, ixSlice b, b.progIdPtr) b.sPre :=
  fwd_parseStrict8 b err len nd

end Parsers

theorem fwd_rawLoadU8 (p : Ptr) (s : SvmState) :
    TxExecState (fun _ => False) (rawLoadU8 p) s (s.readU8 p) s := fwd_of_eq rfl

theorem fwd_loadU8 (p off : UInt64) (s : SvmState) :
    TxExecState (fun _ => False) (loadU8 p off) s (s.readU8 (p + off)) s := fwd_rawLoadU8 _ s

theorem fwd_rawLoadU16 (p : Ptr) (s : SvmState) :
    TxExecState (fun _ => False) (rawLoadU16 p) s (s.readU16 p) s := fwd_of_eq rfl

theorem fwd_loadU16 (p off : UInt64) (s : SvmState) :
    TxExecState (fun _ => False) (loadU16 p off) s (s.readU16 (p + off)) s := fwd_rawLoadU16 _ s

theorem fwd_rawLoadU32 (p : Ptr) (s : SvmState) :
    TxExecState (fun _ => False) (rawLoadU32 p) s (s.readU32 p) s := fwd_of_eq rfl

theorem fwd_loadU32 (p off : UInt64) (s : SvmState) :
    TxExecState (fun _ => False) (loadU32 p off) s (s.readU32 (p + off)) s := fwd_rawLoadU32 _ s

theorem fwd_rawLoadU64 (p : Ptr) (s : SvmState) :
    TxExecState (fun _ => False) (rawLoadU64 p) s (s.readU64 p) s := fwd_of_eq rfl

theorem fwd_loadU64 (p off : UInt64) (s : SvmState) :
    TxExecState (fun _ => False) (loadU64 p off) s (s.readU64 (p + off)) s := fwd_rawLoadU64 _ s

theorem fwd_rawStoreU8 (p : Ptr) (v : UInt8) (s : SvmState) :
    TxExecState (inSpan p 1) (rawStoreU8 p v) s () (s.writeU8 p v) :=
  ⟨rfl, memStackOr_writeU8 s p v, Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_storeU8 (p off : UInt64) (v : UInt8) (s : SvmState) :
    TxExecState (inSpan (p + off) 1) (storeU8 p off v) s () (s.writeU8 (p + off) v) :=
  fwd_rawStoreU8 (p + off) v s

theorem fwd_readIxU8 (ix : ByteSlice) (off err : UInt64) (s : SvmState)
    (h : off.toNat + 1 ≤ ix.len.toNat) :
    TxExecState (fun _ => False) (ixReadU8 ix off err) s (s.readU8 (ix.ptr + off)) s :=
  fwd_of_eq ((ixReadU8_ok_iff ..).mpr ⟨h, rfl, rfl⟩)

theorem fwd_rawStoreU16 (p : Ptr) (v : UInt16) (s : SvmState) (h : p.toNat + 2 ≤ 2 ^ 64) :
    TxExecState (inSpan p 2) (rawStoreU16 p v) s () (s.writeU16 p v) :=
  ⟨rfl, memStackOr_writeU16 v h, Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_storeU16 (p off : UInt64) (v : UInt16) (s : SvmState)
    (h : (p + off).toNat + 2 ≤ 2 ^ 64) :
    TxExecState (inSpan (p + off) 2) (storeU16 p off v) s () (s.writeU16 (p + off) v) :=
  fwd_rawStoreU16 (p + off) v s h

theorem fwd_readIxU16 (ix : ByteSlice) (off err : UInt64) (s : SvmState)
    (h : off.toNat + 2 ≤ ix.len.toNat) :
    TxExecState (fun _ => False) (ixReadU16 ix off err) s (s.readU16 (ix.ptr + off)) s :=
  fwd_of_eq ((ixReadU16_ok_iff ..).mpr ⟨h, rfl, rfl⟩)

theorem fwd_rawStoreU32 (p : Ptr) (v : UInt32) (s : SvmState) (h : p.toNat + 4 ≤ 2 ^ 64) :
    TxExecState (inSpan p 4) (rawStoreU32 p v) s () (s.writeU32 p v) :=
  ⟨rfl, memStackOr_writeU32 v h, Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_storeU32 (p off : UInt64) (v : UInt32) (s : SvmState)
    (h : (p + off).toNat + 4 ≤ 2 ^ 64) :
    TxExecState (inSpan (p + off) 4) (storeU32 p off v) s () (s.writeU32 (p + off) v) :=
  fwd_rawStoreU32 (p + off) v s h

theorem fwd_readIxU32 (ix : ByteSlice) (off err : UInt64) (s : SvmState)
    (h : off.toNat + 4 ≤ ix.len.toNat) :
    TxExecState (fun _ => False) (ixReadU32 ix off err) s (s.readU32 (ix.ptr + off)) s :=
  fwd_of_eq ((ixReadU32_ok_iff ..).mpr ⟨h, rfl, rfl⟩)

theorem fwd_rawStoreU64 (p : Ptr) (v : UInt64) (s : SvmState) (h : p.toNat + 8 ≤ 2 ^ 64) :
    TxExecState (inSpan p 8) (rawStoreU64 p v) s () (s.writeU64 p v) :=
  ⟨rfl, memStackOr_writeU64 v h, Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_storeU64 (p off : UInt64) (v : UInt64) (s : SvmState)
    (h : (p + off).toNat + 8 ≤ 2 ^ 64) :
    TxExecState (inSpan (p + off) 8) (storeU64 p off v) s () (s.writeU64 (p + off) v) :=
  fwd_rawStoreU64 (p + off) v s h

theorem fwd_readIxU64 (ix : ByteSlice) (off err : UInt64) (s : SvmState)
    (h : off.toNat + 8 ≤ ix.len.toNat) :
    TxExecState (fun _ => False) (ixReadU64 ix off err) s (s.readU64 (ix.ptr + off)) s :=
  fwd_of_eq ((ixReadU64_ok_iff ..).mpr ⟨h, rfl, rfl⟩)

private theorem legacyIxU8 (ix : ByteSlice) (off err : UInt64) (s : SvmState) (h : off + 1 ≤ ix.len) :
    TxExecState (fun _ => False) (readIxU8 ix off err) s (s.readU8 (ix.ptr + off)) s :=
  fwd_of_eq ((bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ _ (decide_eq_true h), rfl⟩)

private theorem legacyIxU64 (ix : ByteSlice) (off err : UInt64) (s : SvmState) (h : off + 8 ≤ ix.len) :
    TxExecState (fun _ => False) (readIxU64 ix off err) s (s.readU64 (ix.ptr + off)) s :=
  fwd_of_eq ((bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ _ (decide_eq_true h), rfl⟩)

theorem fwd_loadPubkeyAt (p off : UInt64) (s : SvmState) :
    TxExecState (fun _ => False) (loadPubkeyAt p off) s (readPubkey s (p + off)) s :=
  fwd_of_eq ((loadPubkeyAt_ok_iff ..).mpr ⟨rfl, rfl⟩)

theorem fwd_storePubkeyAt (p off : UInt64) (key : Pubkey) (s : SvmState)
    (span : (p + off).toNat + 32 ≤ 2 ^ 64) :
    TxExecState (inSpan (p + off) 32) (storePubkeyAt p off key) s () (writePubkey s (p + off) key) := by
  obtain ⟨⟨⟩, t, run, _, _, rfl, _⟩ := exec_storePubkey p off key s span
  exact ⟨run, memStackOr_writePubkey key span, Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_dataLen (a : AccountView) (s : SvmState) :
    TxExecState (fun _ => False) (AccountView.dataLen a) s (s.readU64 (a + ABI.accDataLenOffset)) s :=
  fwd_of_eq rfl

theorem fwd_lamports (a : AccountView) (s : SvmState) :
    TxExecState (fun _ => False) (AccountView.lamports a) s (s.readU64 (a + ABI.accLamportsOffset)) s :=
  fwd_of_eq rfl

theorem fwd_isSigner (a : AccountView) (s : SvmState) :
    TxExecState (fun _ => False) (AccountView.isSigner a) s (s.readU8 (a + ABI.accIsSignerOffset) != 0) s :=
  fwd_of_eq rfl

theorem fwd_isWritable (a : AccountView) (s : SvmState) :
    TxExecState (fun _ => False) (AccountView.isWritable a) s (s.readU8 (a + ABI.accIsWritableOffset) != 0) s :=
  fwd_of_eq rfl

theorem fwd_isExecutable (a : AccountView) (s : SvmState) :
    TxExecState (fun _ => False) (AccountView.isExecutable a) s
      (s.readU8 (a + ABI.accIsExecutableOffset) != 0) s :=
  fwd_of_eq rfl

theorem fwd_pubkeyEq (p q : Ptr) (s : SvmState) :
    TxExecState (fun _ => False) (pubkeyEq p q) s (decide (readPubkey s p = readPubkey s q)) s :=
  fwd_of_eq ((pubkeyEq_ok_iff ..).mpr ⟨rfl, rfl⟩)

theorem fwd_pubkeyEq_true (p q : Ptr) (s : SvmState) (h : readPubkey s p = readPubkey s q) :
    TxExecState (fun _ => False) (pubkeyEq p q) s true s := by
  simpa only [decide_eq_true h] using fwd_pubkeyEq p q s

theorem fwd_pubkeyEq_false (p q : Ptr) (s : SvmState) (h : readPubkey s p ≠ readPubkey s q) :
    TxExecState (fun _ => False) (pubkeyEq p q) s false s := by
  simpa only [decide_eq_false h] using fwd_pubkeyEq p q s

theorem fwd_pubkeyIsZero (p : Ptr) (s : SvmState) :
    TxExecState (fun _ => False) (pubkeyIsZero p) s (decide (readPubkey s p = Pubkey.zero)) s :=
  fwd_of_eq ((pubkeyIsZero_ok_iff ..).mpr ⟨rfl, rfl⟩)

theorem fwd_pubkeyIsZero_true (p : Ptr) (s : SvmState) (h : readPubkey s p = Pubkey.zero) :
    TxExecState (fun _ => False) (pubkeyIsZero p) s true s := by
  simpa only [decide_eq_true h] using fwd_pubkeyIsZero p s

theorem fwd_pubkeyIsZero_false (p : Ptr) (s : SvmState) (h : readPubkey s p ≠ Pubkey.zero) :
    TxExecState (fun _ => False) (pubkeyIsZero p) s false s := by
  simpa only [decide_eq_false h] using fwd_pubkeyIsZero p s

theorem fwd_requireKeyEq (p q : Ptr) (err : UInt64) (s : SvmState) (h : readPubkey s p = readPubkey s q) :
    TxExecState (fun _ => False) (requireKeyEq p q err) s () s :=
  fwd_of_eq ((requireKeyEq_ok_iff ..).mpr ⟨h, rfl⟩)

theorem fwd_requireKeyNe (p q : Ptr) (err : UInt64) (s : SvmState) (h : readPubkey s p ≠ readPubkey s q) :
    TxExecState (fun _ => False) (requireKeyNe p q err) s () s :=
  fwd_of_eq ((requireKeyNe_ok_iff ..).mpr ⟨h, rfl⟩)

theorem fwd_checkSigner (a : AccountView) (err : UInt64) (s : SvmState)
    (h : s.readU8 (a + ABI.accIsSignerOffset) ≠ 0) :
    TxExecState (fun _ => False) (checkSigner a err) s () s :=
  fwd_of_eq ((requireSigner_ok_iff ..).mpr ⟨h, rfl⟩)

theorem fwd_checkWritable (a : AccountView) (err : UInt64) (s : SvmState)
    (h : s.readU8 (a + ABI.accIsWritableOffset) ≠ 0) :
    TxExecState (fun _ => False) (checkWritable a err) s () s :=
  fwd_of_eq ((requireWritable_ok_iff ..).mpr ⟨h, rfl⟩)

theorem fwd_checkExecutable (a : AccountView) (err : UInt64) (s : SvmState)
    (h : s.readU8 (a + ABI.accIsExecutableOffset) ≠ 0) :
    TxExecState (fun _ => False) (checkExecutable a err) s () s :=
  fwd_of_eq (require_succeeds _ err s (bne_iff_ne.mpr h))

theorem fwd_checkOwned (a : AccountView) (pid : Ptr) (len : UInt64) (s : SvmState)
    (owner : readPubkey s (AccountView.ownerPtr a) = readPubkey s pid)
    (size : s.readU64 (a + ABI.accDataLenOffset) = len) :
    TxExecState (fun _ => False) (checkOwned a pid len) s () s := by
  apply fwd_of_eq
  unfold checkOwned
  exact (bind_ok_iff ..).mpr ⟨(), s, (fwd_requireKeyEq _ _ _ _ owner).run,
    (bind_ok_iff ..).mpr ⟨_, s, rfl, require_succeeds _ _ _ (beq_iff_eq.mpr size)⟩⟩

theorem fwd_checkMagic (a : AccountView) (magic : UInt32) (err : UInt64) (s : SvmState)
    (h : s.readU32 (AccountView.dataPtr a) = magic) :
    TxExecState (fun _ => False) (checkMagic a magic err) s () s :=
  fwd_of_eq (require_succeeds _ err s (beq_iff_eq.mpr (by
    simpa only [AccountView.dataPtr, u64_add_0] using h)))

theorem fwd_checkSystemProg (a : AccountView) (s : SvmState)
    (h : readPubkey s (AccountView.keyPtr a) = Pubkey.zero) :
    TxExecState (fun _ => False) (CPI.checkSystemProg a) s () s :=
  fwd_of_eq (show (pubkeyIsZero (AccountView.keyPtr a) >>= fun b =>
    SolanaM.require b Err.incorrectProgramId) s = .ok () s from
      (bind_ok_iff ..).mpr ⟨true, s, (fwd_pubkeyIsZero_true _ _ h).run, require_succeeds _ _ _ rfl⟩)

theorem fwd_checkTokenProg (a : AccountView) (s : SvmState)
    (h : readPubkey s (AccountView.keyPtr a) =
      ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩) :
    TxExecState (fun _ => False) (CPI.checkTokenProg a) s () s := by
  apply fwd_of_eq
  unfold CPI.checkTokenProg
  dsimp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, u64_add_0]
  unfold readPubkey at h
  obtain ⟨h0, h1, h2, h3⟩ := Pubkey.mk.inj h
  exact require_succeeds _ _ _ (by simp [h0, h1, h2, h3])

theorem fwd_checkedAdd64 (a b : UInt64) (s : SvmState) (h : a.toNat + b.toNat < 2 ^ 64) :
    TxExecState (fun _ => False) (checkedAdd64 a b) s (a + b) s :=
  fwd_of_eq (checkedAdd64_succeeds a b s h)

theorem fwd_checkedSub64 (a b err : UInt64) (s : SvmState) (h : b.toNat ≤ a.toNat) :
    TxExecState (fun _ => False) (checkedSub64 a b err) s (a - b) s :=
  fwd_of_eq (checkedSub64_succeeds a b err s h)

theorem fwd_checkedMul64 (a b : UInt64) (s : SvmState) (h : a.toNat * b.toNat < 2 ^ 64) :
    TxExecState (fun _ => False) (checkedMul64 a b) s (a * b) s :=
  fwd_of_eq (checkedMul64_succeeds a b s h)

theorem fwd_addU64AtErr (p off delta err : UInt64) (s : SvmState)
    (h : (s.readU64 (p + off)).toNat + delta.toNat < 2 ^ 64) (span : (p + off).toNat + 8 ≤ 2 ^ 64) :
    let value := s.readU64 (p + off) + delta
    TxExecState (inSpan (p + off) 8) (addU64AtErr p off delta err) s value (s.writeU64 (p + off) value) :=
  ⟨(addU64AtErr_ok_iff ..).mpr ⟨h, rfl, u64_add_toNat_noWrap h, rfl⟩,
    memStackOr_writeU64 _ span, Nat.le_refl _, rfl, rfl, rfl⟩

private theorem addU64AtRule (p off delta : UInt64) (s : SvmState)
    (h : (s.readU64 (p + off)).toNat + delta.toNat < 2 ^ 64) (span : (p + off).toNat + 8 ≤ 2 ^ 64) :
    let value := s.readU64 (p + off) + delta
    TxExecState (inSpan (p + off) 8) (addU64At p off delta) s value (s.writeU64 (p + off) value) :=
  fwd_addU64AtErr p off delta Err.arithmeticOverflow s h span

theorem fwd_subU64AtErr (p off delta err : UInt64) (s : SvmState)
    (h : delta.toNat ≤ (s.readU64 (p + off)).toNat) (span : (p + off).toNat + 8 ≤ 2 ^ 64) :
    let value := s.readU64 (p + off) - delta
    TxExecState (inSpan (p + off) 8) (subU64At p off delta err) s value (s.writeU64 (p + off) value) :=
  ⟨(subU64At_ok_iff ..).mpr ⟨h, rfl, u64_sub_toNat_noWrap h, rfl⟩,
    memStackOr_writeU64 _ span, Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_pubkeyCopy (dst src : Ptr) (s : SvmState) (disj : spansDisjoint dst 32 src 32)
    (hd : dst.toNat + 32 ≤ 2 ^ 64) (hs : src.toNat + 32 ≤ 2 ^ 64) :
    TxExecState (inSpan dst 32) (pubkeyCopy dst src) s () (writePubkey s dst (readPubkey s src)) :=
  ⟨(pubkeyCopy_ok_iff dst src s _ disj hd hs).mpr rfl, memStackOr_writePubkey _ hd,
    Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_zeroWords (p off count : UInt64) (s : SvmState)
    (h : p.toNat + off.toNat + count.toNat * 8 < 2 ^ 64) :
    TxExecution (inSpanNat (p + off) (count.toNat * 8)) (CPI.zeroWords p off count) s (fun _ t =>
      t.stackSp = s.stackSp ∧
      (∀ x, inSpanNat (p + off) (count.toNat * 8) x → t.readU8 x = 0) ∧
      (∀ q : Ptr, (p + off).toNat ≤ q.toNat → q.toNat + 8 ≤ (p + off).toNat + count.toNat * 8 →
        t.readU64 q = 0)) := by
  obtain ⟨r, t, run, mem, sp, post⟩ := exec_zeroWords p off count s h
  exact ⟨r, t, TxExecState.of_meta run mem (by rw [sp]; exact Nat.le_refl _) (zeroWords_metaPres p off count), sp, post⟩

theorem fwd_mulDiv64 (a b d : UInt64) (s : SvmState)
    (hd : d ≠ 0) (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (hr : StackRoom s 8) :
    TxExecution (fun _ => False) (Math.mulDiv64 a b d) s (fun q t =>
      q.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧
      (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8)) := by
  obtain ⟨q, t, run, val, sp, _⟩ := Math.mulDiv64_succeeds a b d s hd hq hr.1
  have mem := WritesWithin.mulDiv64_stack_frame a b d q s t hr.1 hr.2 run
  exact ⟨q, t, TxExecState.of_meta run (MemStackOr.of_stack_writes _ mem)
    (StackStep.of_mulDiv hr sp).2 (SvmMetaPres.md a b d), val, sp⟩

theorem fwd_stackAlloc (size : UInt64) (s : SvmState)
    (room : StackRoom s (((size + 7) &&& 0xFFFFFFFFFFFFFFF8 : UInt64).toNat)) :
    let p := s.stackSp - ((size + 7) &&& 0xFFFFFFFFFFFFFFF8)
    TxExecState (fun _ => False) (stackAlloc size) s p { s with stackSp := p } := by
  refine ⟨rfl, MemStackOr.refl s _, ?_, rfl, rfl, rfl⟩
  dsimp only
  rw [u64_sub_toNat_noWrap room.1]
  exact Nat.sub_le _ _

private def logState (s : SvmState) (a b c d e : UInt64) : SvmState :=
  { s with logs := s.logs ++ [s!"{a} {b} {c} {d} {e}"] }

private theorem logState_readU64 (s : SvmState) (a b c d e p : UInt64) :
    (logState s a b c d e).readU64 p = s.readU64 p := rfl

theorem fwd_log64 (a b c d e : UInt64) (s : SvmState) :
    TxExecState (fun _ => False) (log64 a b c d e) s () (logState s a b c d e) :=
  ⟨rfl, MemStackOr.refl s _, Nat.le_refl _, rfl, rfl, rfl⟩

theorem fwd_sysLogComputeUnits (s : SvmState) :
    TxExecState (fun _ => False) sysLogComputeUnits s () s := fwd_of_eq rfl

theorem fwd_getClock (p : Ptr) (s : SvmState)
    (nonzero : p ≠ 0) (align : p.toNat % 8 = 0) (room : p.toNat + 40 ≤ STACK_MEM_HI.toNat) :
    TxExecution (fun _ => False) (getClock p) s (fun rc t =>
      rc = 0 ∧ t.stackSp = s.stackSp ∧
      t.readU64 p = s.slot ∧ t.readU64 (p + 8) = s.epochStartTimestamp ∧
      t.readU64 (p + 16) = s.epoch ∧ t.readU64 (p + 24) = s.leaderScheduleEpoch ∧
      t.readU64 (p + 32) = s.unixTimestamp) := by
  have hLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAcc : p.toNat < ACC_MEM_LO.toNat := by omega
  obtain ⟨t, run, post⟩ := (sysGetClock_spec p s).2 nonzero hAcc align
  let t1 := s.writeU64 p s.slot
  let t2 := t1.writeU64 (p + 8) s.epochStartTimestamp
  let t3 := t2.writeU64 (p + 16) s.epoch
  let t4 := t3.writeU64 (p + 24) s.leaderScheduleEpoch
  have hEq : t = t4.writeU64 (p + 32) s.unixTimestamp := by
    unfold sysGetClock at run
    simp [nonzero, Nat.not_le.mpr hAcc, align] at run
    exact run.symm
  have hAt (off : UInt64) (hOff : off.toNat ≤ 32) : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have hMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have mem : MemStackOr s t (fun _ => False) := by
    rw [hEq]
    exact (stackOnly_writeU64 _ (by omega : p.toNat + 8 ≤ STACK_MEM_HI.toNat)).trans_same
      ((stackOnly_writeU64 _ (hAt 8 (by decide))).trans_same
      ((stackOnly_writeU64 _ (hAt 16 (by decide))).trans_same
      ((stackOnly_writeU64 _ (hAt 24 (by decide))).trans_same (stackOnly_writeU64 _ (hAt 32 (by decide))))))
  have sp : t.stackSp = s.stackSp := by rw [hEq]; rfl
  exact ⟨0, t, TxExecState.of_meta run mem (by rw [sp]; exact Nat.le_refl _) (SvmMetaPres.getClock p), rfl, sp, post⟩

theorem fwd_getClockSlot (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    TxExecution (fun _ => False) getClockSlot s (fun r t => r = s.slot ∧ t.stackSp = s.stackSp - 40) := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have lo := room.1
  have hi := room.2
  have hn : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [u64_sub_toNat_noWrap (by omega), h40]
  have ne : s.stackSp - 40 ≠ 0 := by
    intro h
    rw [h] at hn
    simp at hn
    omega
  have sep : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨t, run, sp, _⟩ := getClockSlot_succeeds s (by omega) ne (by omega) align
  have mem := WritesWithin.getClockSlot_stack_frame s.slot s t (by omega) hi ne run
  exact ⟨s.slot, t, TxExecState.of_meta run (MemStackOr.of_stack_writes _ mem)
    (by rw [sp, hn]; omega) SvmMetaPres.getClockSlot, rfl, sp⟩

section Commit

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {n : Nat} {b : TxSlotBundle c metas signers ix pid n} {t : SvmState} {i : Fin n} {off : UInt64}

private theorem slotBytes (h : SlotReadback b t i) {k : Nat} (hk : k < (b.acct i).data.size) :
    byteArrayRead (postAcct b t i).data k = t.mem (b.dataPtr i.val + UInt64.ofNat k) := by
  rw [h.data_eq, byteArrayRead_readByteArray _ _ _ _ hk]

private theorem slotSpan (h : SlotReadback b t i) :
    SpanValid (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size) := by
  have hb := h.span_valid.2
  have hs : (b.acct i).data.size < 2 ^ 64 := by omega
  exact ⟨h.span_valid.1, by
    change _ + (b.acct i).data.size % 2 ^ 64 < _
    rwa [Nat.mod_eq_of_lt hs]⟩

private theorem slotSizeNat (h : SlotReadback b t i) :
    (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
  have hb := h.span_valid.2
  exact Nat.mod_eq_of_lt (by omega)

theorem commitSlot_readU8 (h : SlotReadback b t i) (fit : off.toNat + 1 ≤ (b.acct i).data.size) :
    byteArrayRead (postAcct b t i).data off.toNat = t.readU8 (b.dataPtr i.val + off) := by
  apply rb_u8_of_mem (sz := UInt64.ofNat (b.acct i).data.size)
  · intro k hk
    exact slotBytes h (by rwa [slotSizeNat h] at hk)
  · rwa [slotSizeNat h]

theorem commitSlot_readU16 (h : SlotReadback b t i) (fit : off.toNat + 2 ≤ (b.acct i).data.size) :
    byteArrayReadU16 (postAcct b t i).data off.toNat = t.readU16 (b.dataPtr i.val + off) :=
  rb_u16_of_mem (fun _ hk => slotBytes h (by rwa [slotSizeNat h] at hk)) (slotSpan h) (by
    rwa [slotSizeNat h])

theorem commitSlot_readU32 (h : SlotReadback b t i) (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 (postAcct b t i).data off.toNat = t.readU32 (b.dataPtr i.val + off) :=
  rb_u32_of_mem (fun _ hk => slotBytes h (by rwa [slotSizeNat h] at hk)) (slotSpan h) (by
    rwa [slotSizeNat h])

theorem commitSlot_readU64 (h : SlotReadback b t i) (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 (postAcct b t i).data off.toNat = t.readU64 (b.dataPtr i.val + off) :=
  rb_u64_of_mem (fun _ hk => slotBytes h (by rwa [slotSizeNat h] at hk)) (slotSpan h) (by
    rwa [slotSizeNat h])

theorem commitSlot_readPubkey (h : SlotReadback b t i) (fit : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey (postAcct b t i).data off.toNat = readPubkey t (b.dataPtr i.val + off) :=
  rb_pubkey_of_mem (fun _ hk => slotBytes h (by rwa [slotSizeNat h] at hk)) (slotSpan h) (by
    rwa [slotSizeNat h])

theorem commitSlot_readStruct (h : SlotReadback b t i) {α : Type} (codec : TypedStructCodec α)
    (fit : codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes (postAcct b t i).data = codec.read t (b.dataPtr i.val) :=
  h.readStruct codec fit

theorem commitSlot_readStructAt (h : SlotReadback b t i) {α : Type} (codec : TypedStructCodec α)
    (off : Nat) (fit : off + codec.size.toNat ≤ (b.acct i).data.size) :
    codec.readBytes (sliceBytes (postAcct b t i).data off codec.size.toNat) =
      codec.read t (b.dataPtr i.val + UInt64.ofNat off) :=
  h.readStructAt codec off fit

theorem commitSlot_dataSize (h : SlotReadback b t i) :
    (postAcct b t i).data.size = (b.acct i).data.size := h.data_size_eq

theorem commitSlot_meta {dirty : List (Fin n)} {specs : List (SlotSpec b t)}
    (h : MultiSlotPost b dirty t specs) (hi : i ∈ dirty) :
    (commitTx c metas signers t).accts (b.key i) = some (postAcct b t i) ∧
      (postAcct b t i).owner = (b.acct i).owner ∧
      (postAcct b t i).lamports = (b.acct i).lamports ∧
      (postAcct b t i).executable = (b.acct i).executable :=
  ⟨h.present i hi, h.owner i hi, h.lamports i hi, h.executable i hi⟩

/-- Transport any observation of a clean account through the commit. -/
theorem commitSlot_preserved {α : Type} {dirty : List (Fin n)} {specs : List (SlotSpec b t)}
    (h : MultiSlotPost b dirty t specs) {key : Pubkey} (clean : key ∉ dirtyKeys b dirty)
    (read : ChainAcct → α) :
    read ((commitTx c metas signers t).acctOrEmpty key) = read (c.acctOrEmpty key) :=
  congrArg read (h.acct_unchanged clean)

end Commit

section Agave

variable {c cStart cEnd : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {n : Nat} {prog : SvmProgram} {isOffCurve : IsOffCurvePda}
  {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop} {matcherIxGuard : ByteArray → Prop}
  {dirty : List (Fin n)} {Post : Unit → SvmState → Prop}

local notation "Step" => ProgramAgaveStep pid prog isOffCurve isProgPda
  allowedSigners allowedInboundPdas matcherIxGuard
local notation "Trace" => ProgramAgaveTrace pid prog isOffCurve isProgPda
  allowedSigners allowedInboundPdas matcherIxGuard

private theorem stepWithPost (b : TxSlotBundle c metas signers ix pid n) {t : SvmState}
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (run : prog ACC_MEM_LO b.sPre = .ok () t)
    (mem : MemStackOr b.sPre t (dirtyData b dirty)) (hw : ∀ i ∈ dirty, WritableSlot b i)
    (cover : CommitCoverage b dirty) (specs : List (SlotSpec b t))
    (hs : ∀ v ∈ specs, v.slot ∈ dirty) :
    Step c (commitTx c metas signers t) signers ∧ MultiSlotPost b dirty t specs :=
  ⟨AgaveConstructiveStep.target_of_ok b hSign run, commit_dirty_and_clean rfl mem hw cover specs hs⟩

private def txSignersAllowed (isOffCurve : IsOffCurvePda) (allowedSigners : Pubkey → Prop)
    (signers : List Pubkey) : Prop :=
  ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k

private def txSlotsWritable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n)
    (dirty : List (Fin n)) : Prop :=
  ∀ i ∈ dirty, WritableSlot b i

private theorem stepWithReadback (b : TxSlotBundle c metas signers ix pid n) {t : SvmState}
    (hSign : txSignersAllowed isOffCurve allowedSigners signers)
    (run : prog ACC_MEM_LO b.sPre = .ok () t)
    (mem : MemStackOr b.sPre t (dirtyData b dirty)) (hw : txSlotsWritable b dirty)
    (cover : CommitCoverage b dirty) :
    Step c (commitTx c metas signers t) signers ∧ MultiSlotPost b dirty t [] :=
  stepWithPost b hSign run mem hw cover [] (fun _ h => absurd h List.not_mem_nil)

theorem fwd_to_agaveStep (b : TxSlotBundle c metas signers ix pid n)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (hExec : ExecFramed (prog ACC_MEM_LO) b.sPre (dirtyData b dirty) Post)
    (hw : ∀ i ∈ dirty, WritableSlot b i) (cover : CommitCoverage b dirty)
    (specs : ∀ t, List (SlotSpec b t)) (hs : ∀ t, Post () t → ∀ v ∈ specs t, v.slot ∈ dirty) :
    ∃ t, Step c (commitTx c metas signers t) signers ∧ Post () t ∧ MultiSlotPost b dirty t (specs t) := by
  obtain ⟨⟨⟩, t, run, mem, _, post⟩ := hExec
  have h := stepWithPost (isProgPda := isProgPda) (allowedInboundPdas := allowedInboundPdas)
    (matcherIxGuard := matcherIxGuard) b hSign run mem hw cover (specs t) (hs t post)
  exact ⟨t, h.1, post, h.2⟩

theorem fwd_to_agaveTrace_snoc (b : TxSlotBundle c metas signers ix pid n)
    (trace : Trace cStart c) (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (hExec : ExecFramed (prog ACC_MEM_LO) b.sPre (dirtyData b dirty) Post)
    (hw : ∀ i ∈ dirty, WritableSlot b i) (cover : CommitCoverage b dirty)
    (specs : ∀ t, List (SlotSpec b t)) (hs : ∀ t, Post () t → ∀ v ∈ specs t, v.slot ∈ dirty) :
    ∃ t, Trace cStart (commitTx c metas signers t) ∧ Post () t ∧ MultiSlotPost b dirty t (specs t) := by
  obtain ⟨t, step, post, slots⟩ := fwd_to_agaveStep b hSign hExec hw cover specs hs
  exact ⟨t, trace.step step, post, slots⟩

theorem fwd_to_agaveTrace_cons (b : TxSlotBundle c metas signers ix pid n)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (hExec : ExecFramed (prog ACC_MEM_LO) b.sPre (dirtyData b dirty) Post)
    (hw : ∀ i ∈ dirty, WritableSlot b i) (cover : CommitCoverage b dirty)
    (specs : ∀ t, List (SlotSpec b t)) (hs : ∀ t, Post () t → ∀ v ∈ specs t, v.slot ∈ dirty)
    (next : ∀ t, Post () t → MultiSlotPost b dirty t (specs t) → Trace (commitTx c metas signers t) cEnd) :
    Trace c cEnd := by
  obtain ⟨t, step, post, slots⟩ := fwd_to_agaveStep b hSign hExec hw cover specs hs
  exact (ProgramAgaveTrace.single step).trans (next t post slots)

/-- A concrete program trace that preserves account lookups at every protected key between its endpoints. -/
structure FramedAgaveTrace (pid : Pubkey) (prog : SvmProgram) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop) (matcherIxGuard : ByteArray → Prop)
    (keep : Pubkey → Prop) (c c' : Chain) : Prop where
  trace : ProgramAgaveTrace pid prog isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c'
  lookup : ∀ key, keep key → c'.accts key = c.accts key

variable {keep : Pubkey → Prop}

local notation "FramedTrace" => FramedAgaveTrace pid prog isOffCurve isProgPda
  allowedSigners allowedInboundPdas matcherIxGuard keep

namespace FramedAgaveTrace

theorem refl (c : Chain) : FramedTrace c c := ⟨.refl c, fun _ _ => rfl⟩

theorem trans (first : FramedTrace cStart c) (second : FramedTrace c cEnd) :
    FramedTrace cStart cEnd :=
  ⟨first.trace.trans second.trace, fun k hk => (second.lookup k hk).trans (first.lookup k hk)⟩

/-- Append a data-only commit, using its clean-account certificate to carry the frame. -/
theorem commit {b : TxSlotBundle c metas signers ix pid n} {t : SvmState} {specs : List (SlotSpec b t)}
    (prev : FramedTrace cStart c) (step : Step c (commitTx c metas signers t) signers)
    (slots : MultiSlotPost b dirty t specs) (clean : ∀ k, keep k → k ∉ dirtyKeys b dirty) :
    FramedTrace cStart (commitTx c metas signers t) :=
  ⟨prev.trace.step step, fun k hk => (slots.clean k (clean k hk)).trans (prev.lookup k hk)⟩

/-- Transport an observation through a sequence of framed commits. -/
theorem read (tr : FramedTrace cStart cEnd) {key : Pubkey} (hk : keep key)
    {α : Type} (observe : ChainAcct → α) : observe (cEnd.acctOrEmpty key) = observe (cStart.acctOrEmpty key) := by
  unfold Chain.acctOrEmpty
  rw [tr.lookup key hk]

end FramedAgaveTrace

/-- Execute and append a transaction using a certified dirty-slot set and a reusable frame on protected keys. -/
theorem fwd_to_framedAgaveTrace {b : TxSlotBundle c metas signers ix pid n}
    (D : DirtySlotSet b) (prev : FramedTrace cStart c)
    (hSign : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k)
    (hExec : ExecFramed (prog ACC_MEM_LO) b.sPre (dirtyData b D.slots) Post)
    (clean : ∀ k, keep k → k ∉ dirtyKeys b D.slots) :
    ∃ t, FramedTrace cStart (commitTx c metas signers t) ∧ Post () t ∧ MultiSlotPost b D.slots t [] := by
  obtain ⟨⟨⟩, t, run, mem, _, post⟩ := hExec
  have step := AgaveConstructiveStep.target_of_ok (isProgPda := isProgPda)
    (allowedInboundPdas := allowedInboundPdas) (matcherIxGuard := matcherIxGuard) b hSign run
  have slots := D.commit rfl mem [] (fun _ h => absurd h List.not_mem_nil)
  exact ⟨t, prev.commit step slots clean, post, slots⟩

end Agave

section Tactics

open Lean Meta Elab Tactic

private theorem bindWith {α β : Type} {W V : Ptr → Prop} {m : SolanaM α} {s t u : SvmState}
    {r : α} {q : β} (f : α → SolanaM β) (h : TxExecState W m s r t) (k : TxExecState V (f r) t q u) :
    TxExecState (fun p => W p ∨ V p) (m >>= f) s q u :=
  fwd_bind h k

private theorem bindEq {α β : Type} {m : SolanaM α} {s t u : SvmState} {r : α} {q : β}
    (f : α → SolanaM β) (h : m s = .ok r t) (k : f r t = .ok q u) :
    (m >>= f) s = .ok q u :=
  (bind_ok_iff ..).mpr ⟨r, t, h, k⟩

private theorem framedPrefix {α β : Type} {m : SolanaM α} {s t : SvmState} {r : α} {W V : Ptr → Prop}
    {Q : β → SvmState → Prop} (f : α → SolanaM β) (h : TxExecState V m s r t)
    (mem : MemStackOr s t W) (sp : t.stackSp = s.stackSp) (k : ExecFramed (f r) t W Q) :
    ExecFramed (m >>= f) s W Q :=
  ExecFramed.bind (ExecFramed.of_eq h.run mem sp (P := fun a u => a = r ∧ u = t) ⟨rfl, rfl⟩)
    (by rintro _ _ ⟨rfl, rfl⟩; exact k)

private theorem iteTrue {α : Type} {W : Ptr → Prop} {s t : SvmState} {r : α} {c : Prop}
    (d : Decidable c) (n : SolanaM α) (hc : c) {m : SolanaM α} (h : TxExecState W m s r t) :
    TxExecState W (@ite _ c d m n) s r t :=
  @fwd_if_true α W m n s t r c d hc h

private theorem iteFalse {α : Type} {W : Ptr → Prop} {s t : SvmState} {r : α} {c : Prop}
    (d : Decidable c) (m : SolanaM α) (hc : ¬ c) {n : SolanaM α} (h : TxExecState W n s r t) :
    TxExecState W (@ite _ c d m n) s r t :=
  @fwd_if_false α W m n s t r c d hc h

private theorem diteTrue {α : Type} {W : Ptr → Prop} {s t : SvmState} {r : α} {c : Prop}
    (d : Decidable c) (m : c → SolanaM α) (n : ¬ c → SolanaM α)
    (hc : c) (h : TxExecState W (m hc) s r t) :
    TxExecState W (@dite _ c d m n) s r t := by
  rwa [dite_eq_left hc]

private theorem diteFalse {α : Type} {W : Ptr → Prop} {s t : SvmState} {r : α} {c : Prop}
    (d : Decidable c) (m : c → SolanaM α) (n : ¬ c → SolanaM α)
    (hc : ¬ c) (h : TxExecState W (n hc) s r t) :
    TxExecState W (@dite _ c d m n) s r t := by
  rwa [dite_eq_right hc]

attribute [svm_fwd_rule] fwd_pure fwd_require fwd_parseIxOnly fwd_nextCursor fwd_parse1 fwd_parseStrict1
   fwd_unpack1 fwd_parse2 fwd_parseStrict2 fwd_unpack2 fwd_parse3 fwd_parseStrict3 fwd_unpack3 fwd_parse4
   fwd_parseStrict4 fwd_unpack4 fwd_parse5 fwd_parseStrict5 fwd_unpack5 fwd_parse6 fwd_parseStrict6
   fwd_unpack6 fwd_parse7 fwd_parseStrict7 fwd_unpack7 fwd_parse8 fwd_parseStrict8 fwd_unpack8 fwd_rawLoadU8
   fwd_loadU8 fwd_rawStoreU8 fwd_storeU8 fwd_readIxU8 legacyIxU8 legacyIxU64 fwd_loadPubkeyAt
   fwd_storePubkeyAt fwd_rawLoadU16 fwd_loadU16 fwd_rawStoreU16 fwd_storeU16 fwd_readIxU16 fwd_rawLoadU32
   fwd_loadU32 fwd_rawStoreU32 fwd_storeU32 fwd_readIxU32 fwd_rawLoadU64 fwd_loadU64 fwd_rawStoreU64
   fwd_storeU64 fwd_readIxU64 fwd_dataLen fwd_isSigner fwd_isWritable fwd_isExecutable fwd_lamports
   fwd_checkSigner fwd_checkWritable fwd_checkExecutable fwd_checkOwned fwd_checkMagic fwd_pubkeyEq
   fwd_pubkeyIsZero fwd_requireKeyEq fwd_requireKeyNe fwd_checkedAdd64 fwd_checkedSub64 fwd_checkedMul64
   fwd_addU64AtErr addU64AtRule fwd_pubkeyCopy fwd_stackAlloc fwd_log64 fwd_sysLogComputeUnits fwd_getClock
   fwd_getClockSlot fwd_subU64AtErr fwd_mulDiv64 fwd_zeroWords fwd_checkSystemProg fwd_checkTokenProg

-- These aliases unfold to the registered primitives. Preserve the alias as an application head
-- when an explicit override is present.
private def forwardAlias : Name → Option Name
  | ``SolanaM.pure => some ``Pure.pure
  | ``requireSigner | ``AccountView.requireSigner => some ``checkSigner
  | ``requireWritable | ``AccountView.requireWritable => some ``checkWritable
  | ``sysGetClock => some ``getClock
  | _ => none

private def registeredRules (action : Expr) : CoreM (List Name) := do
  let direct ← RuleRegistry.rulesFor action
  let some alias := action.getAppFn.constName?.bind forwardAlias | return direct
  return direct ++ (← RuleRegistry.rulesFor (mkConst alias))

private partial def actionHead (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta.consumeMData
  if let .letE _ _ value body _ := e then return ← actionHead (body.instantiate1 value)
  if let .fvar id := e.getAppFn then
    if let some value := (← id.getDecl).value? then
      return ← actionHead (mkAppN value e.getAppArgs)
  if e.isAppOfArity ``letFun 4 then
    return ← actionHead (e.appArg!.beta #[e.getArg! 2])
  if let some reduced ← reduceRecMatcher? e then return ← actionHead reduced
  return e

private def exactLocal (g : MVarId) : MetaM Bool := g.withContext do
  let target := (← instantiateMVars (← g.getType)).headBeta.consumeMData
  for d in ← getLCtx do
    if (← instantiateMVars d.type).headBeta.consumeMData == target then
      g.assign d.toExpr
      return true
  return false

private def trySolve (g : MVarId) (tac : Syntax) : TacticM Bool := do
  if ← g.isAssigned then return true
  if ← exactLocal g then return true
  let saved ← saveState
  let gs ← getGoals
  setGoals [g]
  try
    withoutRecover (evalTactic tac)
    if (← getUnsolvedGoals).isEmpty then
      let proof ← instantiateMVars (.mvar g)
      if !proof.hasSorry && !proof.hasExprMVar then
        setGoals gs
        return true
  catch _ => pure ()
  saved.restore
  return false

/-- Use only equations whose left-hand sides occur in the obligation. In particular, an
earlier execution certificate or state frame is never passed to the simplifier as a rewrite rule. -/
private def relevantSimp (g : MVarId) (readback := false) : TacticM Bool := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let mut rules := #[]
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    -- Pure arithmetic and guard facts can be useful even when nested inside a comparison.
    unless lhs != rhs && (target.find? (· == lhs)).isSome do continue
    let term ← Term.exprToSyntax decl.toExpr
    rules := rules.push (← `(Lean.Parser.Tactic.simpLemma| $term:term))
  if readback then
    trySolve g (← `(tactic| simp only [u64_add_0, logState_readU64, readU8_writeU8_same,
      readU16_writeU16_same, readU32_writeU32_same, SvmState.readU64_writeU64_same, $rules,*] <;>
      first | done | rfl | decide))
  else
    if rules.isEmpty then return false
    trySolve g (← `(tactic| simp only [$rules,*] <;> first | done | rfl | decide | assumption | omega))

private def quickProof (g : MVarId) : TacticM Bool := do
  if ← exactLocal g then return true
  if ← relevantSimp g then return true
  if ← trySolve g (← `(tactic| with_reducible (first | assumption | rfl))) then return true
  let ty ← instantiateMVars (← g.getType)
  if !ty.hasFVar && (← trySolve g (← `(tactic| decide))) then return true
  return false

private def routine (g : MVarId) : TacticM Bool := do
  if ← quickProof g then return true
  trySolve g (← `(tactic| first
    | assumption
    | (apply And.intro <;> first | rfl | assumption)
    | (simp only [*, u64_add_0] <;> first | done | assumption)
    | omega
    | decide
    | (apply StackRoom.mono (by assumption); first | omega | decide)
    | exact TxBuilderAuto.stackRoom (by svm_wire_arith)
    | (intro i hi; first | rfl | assumption)
    | (solve | svm_dirty_sub | svm_wire_arith | svm_acc_read)
    | (simp only [*, u64_add_0, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.and_eq_true,
        UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, readU8_writeU8_same, readU32_writeU32_same,
        readU16_writeU16_same, logState_readU64, SvmState.readU64_writeU64_same] <;>
        first | done | assumption | omega)))

private def readState? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``SvmState.readU8 2 || e.isAppOfArity ``SvmState.readU16 2 ||
      e.isAppOfArity ``SvmState.readU32 2 || e.isAppOfArity ``SvmState.readU64 2 ||
      e.isAppOfArity ``readPubkey 2 then some 0
  else if e.isAppOfArity ``TypedStructCodec.read 4 then some 2
  else none

/-- Try pre-state reads using only read equalities certified by the existing wire prover. -/
private partial def closeReads (g : MVarId) (used : Array FVarId := #[]) : TacticM Bool := g.withContext do
  if ← routine g then return true
  let ty ← instantiateMVars (← g.getType)
  for d in (← getLCtx).decls.toArray.reverse.filterMap id do
    if used.contains d.fvarId then continue
    let mem := d.type
    unless mem.isAppOfArity ``LeanSVM.Verify.MemStackOr 3 do continue
    let old := mem.getArg! 0
    let new := mem.getArg! 1
    let some read := ty.find? (fun e => (readState? e).any (fun i => e.getArg! i == new)) | continue
    let arg := (readState? read).getD 0
    let pre := mkAppN read.getAppFn (read.getAppArgs.set! arg old)
    let saved ← saveState
    let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq read pre)
    try
      if ← trySolve h.mvarId! (← `(tactic| svm_acc_read)) then
        let rewritten ← g.rewrite ty (← instantiateMVars h)
        let g' ← g.replaceTargetEq rewritten.eNew rewritten.eqProof
        if ← closeReads g' (used.push d.fvarId) then return true
    catch _ => pure ()
    saved.restore
  return false

private def solve (g : MVarId) : TacticM Unit := do
  unless ← closeReads g do
    throwError "forward execution needs a proof of{indentExpr (← instantiateMVars (← g.getType))}"

private def tryProof (p : Expr) : TacticM (Option Expr) := do
  let h ← mkFreshExprSyntheticOpaqueMVar p
  if ← closeReads h.mvarId! then return some (← instantiateMVars h)
  return none

private def getBundle (s : Expr) : MetaM (Option Expr) := do
  if s.isAppOf ``TxSlotBundle.sPre then return some s.appArg!
  for decl in ← getLCtx do
    if decl.type.isAppOf ``TxSlotBundle then
      if ← isDefEq s (← mkAppM ``TxSlotBundle.sPre #[decl.toExpr]) then
        return some decl.toExpr
  return none

private def slotDataIndex? (p : Expr) : Option (Expr × Expr) :=
  if p.isAppOfArity ``TxSlotBundle.dataPtr 8 then some (p.getArg! 6, p.getArg! 7)
  else if p.isAppOfArity ``AccountView.dataPtr 1 && p.appArg!.isAppOfArity ``TxSlotBundle.slotPtr 8 then
    some (p.appArg!.getArg! 6, p.appArg!.getArg! 7)
  else none

private def paddedFit (b slot lower : Expr) : TacticM (Option Expr) := do
  let padded := mkApp (mkConst ``UInt64.toNat) (mkConst ``ABI.maxPermittedDataIncrease)
  let acct ← mkAppM ``TxSlotBundle.acct #[b, slot]
  let bytes := mkApp (mkConst ``ChainAcct.data) acct
  let size := mkApp (mkConst ``ByteArray.size) bytes
  let small ← tryProof (← mkAppM ``LE.le #[lower, padded])
  if let some h := small then
    return some (← mkAppM ``Nat.le_trans #[h, mkApp2 (mkConst ``Nat.le_add_left) padded size])
  tryProof (← mkAppM ``LE.le #[lower, mkApp2 (mkConst ``Nat.add) size padded])

private theorem boundedSlotWrite {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n)
    (i : Fin n) (off : UInt64) (w : Nat) (nd : b.nonDup i = true)
    (fit : off.toNat + w ≤ (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    (b.dataPtr i.val + off).toNat + w ≤ 2 ^ 64 := by
  have hEnd := (b.slot_info nd).2.1
  have hPtr : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  rw [u64_add_toNat_noWrap (by rw [hPtr]; omega), hPtr]
  omega

private theorem boundedSlotBaseWrite {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n)
    (i : Fin n) (w : Nat) (nd : b.nonDup i = true)
    (fit : w ≤ (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) :
    (b.dataPtr i.val).toNat + w ≤ 2 ^ 64 := by
  have h := boundedSlotWrite b i 0 w nd
    (by simpa only [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] using fit)
  simpa only [u64_add_0] using h

private def solveSlotBound (g : MVarId) : TacticM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).headBeta.consumeMData
  unless ty.isAppOfArity ``LE.le 4 do return false
  let lhs := ty.getArg! 2
  unless lhs.isAppOfArity ``HAdd.hAdd 6 && (lhs.getArg! 4).isAppOfArity ``UInt64.toNat 1 do return false
  let ptr := (lhs.getArg! 4).appArg!
  let (base, offset) := if ptr.isAppOfArity ``HAdd.hAdd 6 then
    (ptr.getArg! 4, some ptr.appArg!) else (ptr, none)
  let some (b, index) := slotDataIndex? base | return false
  unless ← isDefEq ty.appArg! (mkNatLit (2 ^ 64)) do return false
  let bTy ← inferType b
  unless bTy.isAppOfArity ``TxSlotBundle 6 do return false
  let slot ← if index.isAppOfArity ``Fin.val 2 then pure (some index.appArg!) else do
    let n := bTy.getArg! 5
    let proof ← tryProof (← mkAppM ``LT.lt #[index, n])
    pure (proof.map (mkApp3 (mkConst ``Fin.mk) n index))
  let some slot := slot | return false
  let w := lhs.appArg!
  let lower := match offset with
    | some off => mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``UInt64.toNat) off) w
    | none => w
  let some fit ← paddedFit b slot lower | return false
  let nd ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``TxSlotBundle.nonDup #[b, slot])
    (mkConst ``Bool.true))
  unless ← trySolve nd.mvarId! (← `(tactic| svm_wire_nonDup)) do return false
  let proof ← if let some off := offset then mkAppM ``boundedSlotWrite #[b, slot, off, w, nd, fit]
    else mkAppM ``boundedSlotBaseWrite #[b, slot, w, nd, fit]
  g.assign (← instantiateMVars proof)
  return true

private def ruleProof (thm action s : Expr) : TacticM Expr := do
  let (args, binders, ty) ← forallMetaTelescope (← inferType thm)
  let (op, input) ← RuleRegistry.operation ty
  -- The pre-state determines transaction parameters but does not determine the bundle proof.
  for arg in args do
    if !(← arg.mvarId!.isAssigned) && (← inferType arg).isAppOf ``TxSlotBundle then
      if let some bundle ← getBundle s then
        unless ← isDefEq arg bundle do throwError "transaction bundle does not match"
  unless (← isDefEq action op) && (← isDefEq s input) do
    throwError "forward rule does not match {action}"
  for (arg, bi) in args.zip binders do
    unless ← arg.mvarId!.isAssigned do
      if bi.isInstImplicit then
        let inst ← synthInstance (← instantiateMVars (← inferType arg))
        arg.mvarId!.assign inst
      else
        unless ← solveSlotBound arg.mvarId! do solve arg.mvarId!
  let proof ← instantiateMVars (mkAppN thm args)
  if proof.hasExprMVar then throwError "unresolved forward rule arguments"
  return proof

private def forwardProofType (proof : Expr) : MetaM Expr := do
  let ty := (← instantiateMVars (← inferType proof)).headBeta.consumeMData
  if ty.isLet then whnfCore ty else pure ty

private partial def notePost (proof : Expr) : TacticM Unit := withMainContext do
  if (← forwardProofType proof).isAppOfArity ``And 2 then
    let right ← mkAppM ``And.right #[proof]
    notePost (← mkAppM ``And.left #[proof])
    notePost right
  else
    let (_, g) ← (← getMainGoal).note (← mkFreshUserName `forwardPost) proof
    replaceMainGoal [g]

private partial def unpackProof (proof : Expr) : TacticM Expr := withMainContext do
  let ty ← forwardProofType proof
  if ty.isAppOf ``TxExecution then
    let p ← Term.exprToSyntax proof
    let cert := mkIdent (← mkFreshUserName `forwardCert)
    let post := mkIdent (← mkFreshUserName `forwardPost)
    evalTactic (← `(tactic| obtain ⟨_, _, $cert:ident, $post:ident⟩ := $p))
    withMainContext do notePost (← getLocalDeclFromUserName post.getId).toExpr
    return ← withMainContext do
      return (← getLocalDeclFromUserName cert.getId).toExpr
  if ty.isAppOf ``Exists then
    let p ← Term.exprToSyntax proof
    let rest := mkIdent (← mkFreshUserName `forwardFact)
    evalTactic (← `(tactic| obtain ⟨_, $rest:ident⟩ := $p))
    return ← unpackProof (← withMainContext do return (← getLocalDeclFromUserName rest.getId).toExpr)
  if ty.isAppOf ``And then
    notePost (← mkAppM ``And.right #[proof])
    return ← withMainContext do unpackProof (← mkAppM ``And.left #[proof])
  return proof

private def certificateType (cert : Expr) : MetaM Expr := do
  let ty ← forwardProofType cert
  unless ty.isAppOfArity ``TxExecState 6 do
    throwError "expected an exact forward certificate{indentExpr ty}"
  return ty

private def noteFrame (cert : Expr) : TacticM Unit := withMainContext do
  let ty ← certificateType cert
  let s := ty.getArg! 3
  let t := ty.getArg! 5
  unless s == t do
    let (_, g) ← (← getMainGoal).note (← mkFreshUserName `forwardMem) (← mkAppM ``TxExecState.mem #[cert])
    replaceMainGoal [g]

private def bindArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``SolanaM.bind 4 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

private def runEquation (proof : Expr) : MetaM Expr := do
  let ty ← forwardProofType proof
  if ty.isAppOf ``TxExecState then
    return mkAppN (mkConst ``TxExecState.run) (ty.getAppArgs ++ #[proof])
  return proof

private theorem branchRun {α : Type} {m n : SolanaM α} {s t : SvmState} {r : α}
    (eq : m = n) (run : n s = .ok r t) : m s = .ok r t :=
  eq.symm ▸ run

private partial def evaluate (action s : Expr) (rules : Array Expr) : TacticM Expr :=
  withIncRecDepth <| withMainContext do
    let action ← actionHead action
    for rule in rules do
      let saved ← saveState
      try return ← unpackProof (← ruleProof rule action s)
      catch _ => saved.restore
    if let some (m, f) := bindArgs? action then
      let h ← evaluate m s rules
      let (r, t, ht, hr) ← withMainContext do
        let ht ← forwardProofType h
        let hr ← runEquation h
        let some (_, _, rhs) := (← forwardProofType hr).eq? | throwError "invalid forward step"
        if ht.isAppOf ``TxExecState then noteFrame h
        return (rhs.getArg! 1, rhs.getArg! 2, ht, hr)
      let k ← evaluate (f.beta #[r]) t rules
      return ← withMainContext do
        let kt ← forwardProofType k
        if ht.isAppOf ``TxExecState && kt.isAppOf ``TxExecState then
          return mkAppN (mkConst ``bindWith) #[ht.getArg! 0, kt.getArg! 0, ht.getArg! 1, kt.getArg! 1,
            ht.getArg! 2, ht.getArg! 3, t, kt.getArg! 5, r, kt.getArg! 4, f, h, k]
        mkAppM ``bindEq #[f, hr, ← runEquation k]
    if action.isAppOfArity ``ite 5 || action.isAppOfArity ``dite 5 then
      let c := action.getArg! 1
      let d := action.getArg! 2
      let yes := action.getArg! 3
      let no := action.getArg! 4
      let dep := action.isAppOf ``dite
      let (positive, hc) ← if let some hc ← tryProof c then pure (true, hc)
        else if let some hc ← tryProof (mkApp (mkConst ``Not) c) then pure (false, hc)
        else throwError "forward execution could not select a branch for{indentExpr c}"
      let chosen := if positive then yes else no
      let k ← evaluate (if dep then chosen.beta #[hc] else chosen) s rules
      return ← withMainContext do
        if (← forwardProofType k).isAppOf ``TxExecState then
          if dep then mkAppM (if positive then ``diteTrue else ``diteFalse) #[d, yes, no, hc, k]
          else if positive then mkAppM ``iteTrue #[d, no, hc, k]
          else mkAppM ``iteFalse #[d, yes, hc, k]
        else
          let rule := if dep then (if positive then ``dite_eq_left else ``dite_eq_right)
            else if positive then ``ite_eq_left else ``ite_eq_right
          let eq ← mkAppOptM rule #[some c, some d, some hc, some (action.getArg! 0), some yes, some no]
          mkAppM ``branchRun #[eq, k]
    let mut failure := none
    for name in ← registeredRules action do
      let saved ← saveState
      try return ← unpackProof (← ruleProof (← mkConstWithFreshMVarLevels name) action s)
      catch ex =>
        saved.restore
        if failure.isNone then failure := some ex
    if let some ex := failure then throw ex
    if let some unfolded ← unfoldDefinition? action then
      return ← evaluate unfolded s rules
    throwError "no forward rule for{indentExpr action}; provide a success theorem with 'using'"

private partial def executionInput (ty : Expr) : MetaM (Expr × Expr) := do
  let ty := (← instantiateMVars ty).headBeta.consumeMData
  if ty.isAppOf ``ExecOk || ty.isAppOf ``ExecFramed then
    return (ty.getArg! 1, ty.getArg! 2)
  if ty.isAppOf ``TxExecState || ty.isAppOf ``TxExecution then
    return (ty.getArg! 2, ty.getArg! 3)
  if let some (_, lhs, rhs) := ty.eq? then
    if lhs.isApp && rhs.isAppOf ``SvmStep.ok then return (lhs.appFn!, lhs.appArg!)
  if ty.isAppOf ``Exists then
    return ← lambdaTelescope ty.appArg! fun xs body => do
      let (action, state) ← executionInput body
      for x in xs do
        if action.containsFVar x.fvarId! || state.containsFVar x.fvarId! then
          throwError "the program and input state must be independent of the witnesses"
      return (action, state)
  if ty.isAppOf ``And then return ← executionInput (ty.getArg! 0)
  if let some unfolded ← unfoldDefinition? ty then return ← executionInput unfolded
  throwError "expected an execution judgment or a successful run equation{indentExpr ty}"

private theorem reframe {α : Type} {W V : Ptr → Prop} {m : SolanaM α} {s t : SvmState} {r : α}
    (h : TxExecState W m s r t) (mem : MemStackOr s t V) : TxExecState V m s r t :=
  { h with mem }

private partial def listConses (list : Expr) (out : Array Expr := #[]) : MetaM (Array Expr) := do
  let list ← whnfR list
  if list.isAppOfArity ``List.cons 3 then
    listConses list.appArg! (out.push list)
  else
    return out

/-- Construct membership along a concrete list spine without invoking a decision procedure on indices. -/
private def listMember? (slot : Expr) (conses : Array Expr) : MetaM (Option Expr) := do
  for i in [:conses.size] do
    let cons := conses[i]!
    let head := cons.getArg! 1
    unless ← pure (head == slot) <||> withReducible (isDefEq head slot) <||> isDefEq head slot do continue
    let el := cons.getArg! 0
    let mut proof := mkApp3 (mkConst ``List.mem_cons_self [Level.zero]) el slot cons.appArg!
    for earlier in (conses.extract 0 i).reverse do
      proof := mkAppN (mkConst ``List.mem_cons_of_mem [Level.zero])
        #[el, earlier.getArg! 1, slot, earlier.appArg!, proof]
    return some proof
  return none

private def slotNonDup? (b slots slot member : Expr) : MetaM (Option Expr) := do
  for decl in ← getLCtx do
    let .forallE _ _ (.forallE _ guard body _) _ := decl.type | continue
    unless body.isAppOfArity ``WritableSlot 8 && body.getArg! 6 == b && body.appArg! == .bvar 1 do continue
    let list? := if guard.isAppOfArity ``List.Mem 3 && guard.getArg! 1 == .bvar 0 then some guard.appArg!
      else if guard.isAppOfArity ``Membership.mem 5 && guard.appArg! == .bvar 0 then some (guard.getArg! 3)
      else none
    let some list := list? | continue
    unless list == slots do continue
    return some (← mkAppM ``And.left #[mkApp2 decl.toExpr slot member])
  return none

private theorem inDirtyNat {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n}
    {dirty : List (Fin n)} {i : Fin n} (hi : i ∈ dirty) (nd : b.nonDup i = true)
    {off : UInt64} {w : Nat} {x : Ptr}
    (fit : off.toNat + w ≤ (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat)
    (h : inSpanNat (b.dataPtr i.val + off) w x) : dirtyData b dirty x := by
  have hend := (b.slot_info nd).2.1
  have hw : w < 2 ^ 64 := by omega
  have hn : (UInt64.ofNat w).toNat = w := Nat.mod_eq_of_lt hw
  exact in_dirtyData_padded hi nd (off := off) (w := UInt64.ofNat w) (by rwa [hn])
    (by simpa only [inSpan, inSpanNat, hn] using h)

private def placeInDirty (g : MVarId) (hx : FVarId) (span : Expr) : TacticM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Or 2 do return false
  let dirty := ty.appArg!
  let natSpan := span.isAppOfArity ``inSpanNat 3
  unless dirty.isAppOfArity ``dirtyData 9 && (natSpan || span.isAppOfArity ``inSpan 3) do return false
  let ptr := span.getArg! 0
  let (base, offset) := if ptr.isAppOfArity ``HAdd.hAdd 6 then
    (ptr.getArg! 4, some ptr.appArg!) else (ptr, none)
  let some (b, index) := slotDataIndex? base | return false
  unless ← isDefEq b (dirty.getArg! 6) do return false
  let list := dirty.getArg! 7
  let w := span.getArg! 1
  let addr := span.getArg! 2
  let width := if natSpan then w else mkApp (mkConst ``UInt64.toNat) w
  let lower := match offset with
    | some off => mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``UInt64.toNat) off) width
    | none => width
  let conses ← listConses list
  for cons in conses do
    let slot := cons.getArg! 1
    let val ← mkAppM ``Fin.val #[slot]
    unless ← pure (index == val) <||> withReducible (isDefEq index val) <||> isDefEq index val do continue
    let some fit ← paddedFit b slot lower | continue
    let some member ← listMember? slot conses | continue
    let nd ← match ← slotNonDup? b list slot member with
      | some h => pure h
      | none =>
        let h ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← mkAppM ``TxSlotBundle.nonDup #[b, slot])
          (mkConst ``Bool.true))
        unless ← trySolve h.mvarId! (← `(tactic| svm_wire_nonDup)) do continue
        instantiateMVars h
    let params := (dirty.getAppArgs.extract 0 8).push slot
    let proof ← if let some off := offset then
        let rule := if natSpan then ``inDirtyNat else ``in_dirtyData_padded
        pure <| mkAppN (mkConst rule) (params ++ #[member, nd, off, w, addr, fit, .fvar hx])
      else if natSpan then continue
      else
        pure <| mkAppN (mkConst ``in_dirtyData_base) (params ++ #[member, nd, w, addr, fit, .fvar hx])
    g.assign (← instantiateMVars (mkApp3 (mkConst ``Or.inr) (ty.getArg! 0) dirty proof))
    return true
  return false

private partial def placeSpan (hx : Expr) (span target : Expr) : TacticM Expr := do
  let span := span.headBeta.consumeMData
  if span.isAppOfArity ``Or 2 then
    let l ← withLocalDeclD `write span.appFn!.appArg! fun h => do
      mkLambdaFVars #[h] (← placeSpan h span.appFn!.appArg! target)
    let r ← withLocalDeclD `write span.appArg! fun h => do
      mkLambdaFVars #[h] (← placeSpan h span.appArg! target)
    return mkAppN (mkConst ``Or.elim) (span.getAppArgs ++ #[target, hx, l, r])
  if span.isConstOf ``False then
    return mkApp2 (mkConst ``False.elim [Level.zero]) target hx
  if ← pure (span == target.appArg!) <||> withReducible (isDefEq span target.appArg!) then
    return mkApp3 (mkConst ``Or.inr) (target.getArg! 0) target.appArg! hx
  let proof ← mkFreshExprSyntheticOpaqueMVar target
  let g := proof.mvarId!
  if ← placeInDirty g hx.fvarId! span then return ← instantiateMVars proof
  let h ← Term.exprToSyntax hx
  if ← trySolve g (← `(tactic| first
    | exact Or.inr $h
    | exact Or.inl (by svm_wire_arith)
    | (right; first | svm_dirty_sub | solve_by_elim))) then
    return ← instantiateMVars proof
  if let some reduced ← unfoldDefinition? span then
    if reduced.isAppOf ``Or || reduced.isAppOf ``inSpan || reduced.isAppOf ``inSpanNat then
      return ← placeSpan hx reduced target
  throwError "forward frame cannot place the write footprint{indentExpr span}"

private def fitMemory (cert target : Expr) : TacticM Expr := withMainContext do
  let ty ← certificateType cert
  let mem ← mkAppM ``TxExecState.mem #[cert]
  if ← withReducible (isDefEq (ty.getArg! 1) target) then return mem
  let W := ty.getArg! 1
  let sub ← withLocalDeclD `addr (mkConst ``Ptr) fun x => do
    let span := W.beta #[x]
    let addrNat := mkApp (mkConst ``UInt64.toNat) x
    let stackEnd := mkApp (mkConst ``UInt64.toNat) (mkConst ``STACK_MEM_HI)
    let goal := mkApp2 (mkConst ``Or) (mkApp2 (mkConst ``Nat.lt) addrNat stackEnd) (target.beta #[x])
    withLocalDeclD `write span fun h => do
      mkLambdaFVars #[x, h] (← placeSpan h span goal)
  return mkAppN (mkConst ``WireAuto.MemStackOr.weaken_stack) #[ty.getArg! 3, ty.getArg! 5, W, target, sub, mem]

/-- Match the last write by its address, before a simplifier can descend into the state. -/
private def readAfterWrite? (read : Expr) : MetaM (Option (Expr × Expr)) := do
  unless read.getAppNumArgs == 2 do return none
  let rule ← match read.getAppFn.constName? with
    | some ``SvmState.readU8 => pure (some (``SvmState.writeU8, ``readU8_writeU8_same))
    | some ``SvmState.readU16 => pure (some (``SvmState.writeU16, ``readU16_writeU16_same))
    | some ``SvmState.readU32 => pure (some (``SvmState.writeU32, ``readU32_writeU32_same))
    | some ``SvmState.readU64 => pure (some (``SvmState.writeU64, ``SvmState.readU64_writeU64_same))
    | _ => pure none
  let some (write, rule) := rule | return none
  let state := read.getArg! 0
  unless state.isAppOfArity write 3 do return none
  let addr := read.appArg!
  let written := state.getArg! 1
  if addr == written then
    return some (mkAppN (mkConst rule) state.getAppArgs, state.appArg!)
  let mut base := addr
  let mut addrEq := none
  if addr.isAppOfArity ``HAdd.hAdd 6 then
    if ← withReducible (isDefEq addr.appArg! (mkApp (mkConst ``UInt64.ofNat) (mkNatLit 0))) then
      base := addr.getArg! 4
      addrEq := some (← mkCongrArg read.appFn! (mkApp (mkConst ``u64_add_0) base))
  let sameAddr ← if let (some (b, i), some (b', j)) := (slotDataIndex? base, slotDataIndex? written) then
      pure (b == b') <&&> isDefEq i j
    else withReducible (isDefEq base written)
  unless sameAddr do return none
  let same := mkAppN (mkConst rule) state.getAppArgs
  let proof ← match addrEq with
    | some h => mkEqTrans h same
    | none => pure same
  return some (proof, state.appArg!)

private def tryPost (g : MVarId) : TacticM Unit := g.withContext do
  if ← exactLocal g then return
  if ← trySolve g (← `(tactic| with_reducible assumption)) then return
  let saved ← saveState
  try
    if let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).eq? then
      if let some (eq, value) ← readAfterWrite? lhs then
        let next ← mkFreshExprSyntheticOpaqueMVar (← mkEq value rhs)
        let proof ← mkEqTrans eq next
        g.assign proof
        setGoals ((← getGoals).map fun goal => if goal == g then next.mvarId! else goal)
        let afterRead ← saveState
        try
          discard (quickProof next.mvarId!)
        catch _ => afterRead.restore
        return
  catch _ => pure ()
  saved.restore
  try
    if ← relevantSimp g (readback := true) then return
    if ← trySolve g (← `(tactic| simp only [*, u64_add_0, logState_readU64, readU8_writeU8_same,
        readU16_writeU16_same, readU32_writeU32_same, SvmState.readU64_writeU64_same])) then return
    discard (closeReads g)
  catch _ => saved.restore

private partial def finishPost (cert : Expr) (goal : MVarId) : TacticM Unit := do
  let target := (← goal.getType).headBeta.consumeMData
  if target.isAppOfArity ``And 2 then
    if ← exactLocal goal then return
    let (l, r) ← goal.withContext do
      let l ← mkFreshExprSyntheticOpaqueMVar (target.getArg! 0)
      let r ← mkFreshExprSyntheticOpaqueMVar target.appArg!
      goal.assign (mkAppN (mkConst ``And.intro) (target.getAppArgs ++ #[l, r]))
      return (l.mvarId!, r.mvarId!)
    setGoals ((← getGoals).flatMap fun g => if g == goal then [l, r] else [g])
    finishPost cert l
    finishPost cert r
    return
  if target.isAppOfArity ``MemStackOr 3 && (← forwardProofType cert).isAppOf ``TxExecState then
    let saved ← saveState
    try
      let ct ← certificateType cert
      if ← isDefEq (target.getArg! 0) (ct.getArg! 3) then
        if ← isDefEq (target.getArg! 1) (ct.getArg! 5) then
          goal.assign (← fitMemory cert (target.getArg! 2))
          return
    catch _ => pure ()
    saved.restore
  tryPost goal

private theorem runCongr {α : Type} {m : SolanaM α} {s t u : SvmState} {r q : α}
    (run : m s = .ok r t) (result : r = q) (state : t = u) : m s = .ok q u :=
  result ▸ state ▸ run

private partial def finish (cert : Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).headBeta.consumeMData
  let run ← runEquation cert
  let some (_, lhs, rhs) := (← forwardProofType run).eq? | throwError "invalid forward step"
  let r := rhs.getArg! 1
  let t := rhs.getArg! 2
  if ty.isAppOf ``Eq then
    if ← withReducible (isDefEq ty (← inferType run)) then
      g.assign run
      replaceMainGoal []
    else
      let some (_, _, wanted) := ty.eq? | throwError "expected a successful run equation"
      unless wanted.isAppOfArity ``SvmStep.ok 3 do throwError "expected a successful result"
      let result ← mkFreshExprSyntheticOpaqueMVar (← mkEq r (wanted.getArg! 1))
      let state ← mkFreshExprSyntheticOpaqueMVar (← mkEq t (wanted.getArg! 2))
      let proof := mkAppN (mkConst ``runCongr) #[rhs.getArg! 0, lhs.appFn!, lhs.appArg!, t, wanted.getArg! 2,
        r, wanted.getArg! 1, run, result, state]
      g.assign proof
      replaceMainGoal [result.mvarId!, state.mvarId!]
      if ← withReducible (isDefEq t (wanted.getArg! 2)) then
        state.mvarId!.assign (← mkEqRefl t)
      else tryPost state.mvarId!
      if ← withReducible (isDefEq r (wanted.getArg! 1)) then
        result.mvarId!.assign (← mkEqRefl r)
      else tryPost result.mvarId!
  else if ty.isAppOf ``ExecOk || ty.isAppOf ``ExecFramed then
    let s := lhs.appArg!
    let post ← mkFreshExprSyntheticOpaqueMVar (ty.appArg!.beta #[r, t])
    if ty.isAppOf ``ExecOk then
      g.assign (mkAppN (mkConst ``ExecOk.of_eq) (ty.getAppArgs ++ #[r, t, run, post]))
    else
      let mem ← fitMemory cert (ty.getArg! 3)
      let stackSp := mkConst ``SvmState.stackSp
      let sp ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkApp stackSp t) (mkApp stackSp s))
      unless ← trySolve sp.mvarId! (← `(tactic| rfl)) do solve sp.mvarId!
      g.assign (mkAppN (mkConst ``ExecFramed.of_eq)
        (ty.getAppArgs ++ #[r, t, run, mem, ← instantiateMVars sp, post]))
    replaceMainGoal [post.mvarId!]
    finishPost cert post.mvarId!
  else if ty.isAppOf ``TxExecState then
    let mem ← fitMemory cert (ty.getArg! 1)
    let proof ← Term.exprToSyntax (← mkAppM ``reframe #[cert, mem])
    evalTactic (← `(tactic| exact $proof))
  else if ty.isAppOf ``TxExecution then
    let r ← Term.exprToSyntax r
    let t ← Term.exprToSyntax t
    evalTactic (← `(tactic| refine ⟨$r, $t, ?_, ?_⟩))
    let [left, post] ← getUnsolvedGoals | throwError "unexpected transaction execution goals"
    setGoals [left]
    finish cert
    setGoals [post]
    finishPost cert post
  else if ty.isAppOf ``Exists then
    let witness ← lambdaTelescope ty.appArg! fun xs body => do
      let execution ← RuleRegistry.conclusion body
      let w := xs[0]!
      if let some (_, _, ok) := execution.eq? then
        if ok.isAppOfArity ``SvmStep.ok 3 && ok.getArg! 2 == w then return t
        if ok.isAppOfArity ``SvmStep.ok 3 && ok.getArg! 1 == w then return r
      if ← isDefEq (ty.getArg! 0) (mkConst ``SvmState) then return t
      return r
    let w ← Term.exprToSyntax witness
    evalTactic (← `(tactic| refine ⟨$w, ?_⟩))
    finish cert
  else if ty.isAppOf ``And then
    evalTactic (← `(tactic| constructor))
    let [left, right] ← getUnsolvedGoals | throwError "unexpected conjunction"
    setGoals [left]
    finish cert
    let residual ← getUnsolvedGoals
    setGoals (residual ++ [right])
    finishPost cert right
  else if let some unfolded ← unfoldDefinition? ty then
    replaceMainGoal [← g.replaceTargetDefEq unfolded]
    finish cert
  else
    throwError "unsupported execution postcondition{indentExpr ty}"

private theorem okPrefix {α β : Type} {m : SolanaM α} {s t : SvmState} {r : α}
    {Q : β → SvmState → Prop} (f : α → SolanaM β) (h : m s = .ok r t) (k : ExecOk (f r) t Q) :
    ExecOk (m >>= f) s Q :=
  ExecOk.bind_of_eq h k

private theorem statePrefix {α β : Type} {m : SolanaM α} {s t : SvmState}
    {r : α} {q : β} {P : SvmState → Prop} (f : α → SolanaM β) (h : m s = .ok r t)
    (k : ∃ u, f r t = .ok q u ∧ P u) : ∃ u, (m >>= f) s = .ok q u ∧ P u := by
  obtain ⟨u, hk, hp⟩ := k
  exact ⟨u, bindEq f h hk, hp⟩

private theorem exactPrefix {α β : Type} {m : SolanaM α} {s t u : SvmState} {r : α} {q : β}
    {W : Ptr → Prop} (f : α → SolanaM β) (h : TxExecState W m s r t)
    (k : TxExecState W (f r) t q u) : TxExecState W (m >>= f) s q u :=
  (fwd_bind h k).weaken (fun _ h => h.elim id id)

private theorem richPrefix {α β : Type} {m : SolanaM α} {s t : SvmState} {r : α}
    {W : Ptr → Prop} {Q : β → SvmState → Prop} (f : α → SolanaM β)
    (h : TxExecState W m s r t) (k : TxExecution W (f r) t Q) : TxExecution W (m >>= f) s Q := by
  obtain ⟨q, u, next, post⟩ := k
  exact ⟨q, u, exactPrefix f h next, post⟩

private def executePrefix (action s : Expr) (rules : Array Expr) : TacticM Bool := withMainContext do
  let action ← actionHead action
  let some (first, f) := bindArgs? action | return false
  let h ← evaluate first s rules
  noteFrame h
  withMainContext do
    let t := (← instantiateMVars (← (← getMainGoal).getType)).headBeta
    let fn ← Term.exprToSyntax f
    let run ← Term.exprToSyntax (← runEquation h)
    if t.isAppOf ``ExecFramed then
      let cert ← Term.exprToSyntax h
      let mem ← Term.exprToSyntax (← fitMemory h (t.getArg! 3))
      evalTactic (← `(tactic| refine framedPrefix $fn $cert $mem ?_ ?_))
      let [sp, _] ← getUnsolvedGoals | throwError "unexpected framed bind goals"
      unless ← trySolve sp (← `(tactic| rfl)) do solve sp
    else if t.isAppOf ``TxExecState || t.isAppOf ``TxExecution then
      let mem ← fitMemory h (t.getArg! 1)
      let cert ← Term.exprToSyntax (← mkAppM ``reframe #[h, mem])
      if t.isAppOf ``TxExecState then
        evalTactic (← `(tactic| refine exactPrefix $fn $cert ?_))
      else
        evalTactic (← `(tactic| refine richPrefix $fn $cert ?_))
    else if t.isAppOf ``ExecOk then
      evalTactic (← `(tactic| refine okPrefix $fn $run ?_))
    else if t.isAppOf ``Eq then
      evalTactic (← `(tactic| refine bindEq $fn $run ?_))
    else if t.isAppOf ``Exists then
      evalTactic (← `(tactic| first | refine statePrefix $fn $run ?_ | refine okPrefix $fn $run ?_))
    else
      throwError "svm_fwd_step on a bind expects an execution judgment or a success equation"
  return true

private def closeScope (action : TacticM Unit) : TacticM Unit := do
  let g :: rest ← getGoals | throwNoGoalsToBeSolved
  setGoals [g]
  action
  setGoals ((← getUnsolvedGoals) ++ rest)

private partial def exposeStep (action : Expr) : MetaM Expr := withIncRecDepth do
  let e ← actionHead action
  if (bindArgs? e).isSome || !(← registeredRules e).isEmpty ||
      e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then return e
  if let some unfolded ← unfoldDefinition? e then return ← exposeStep unfolded
  return e

private def branchStep (action head : Expr) : TacticM Bool := withMainContext do
  let dep := head.isAppOfArity ``dite 5
  unless dep || head.isAppOfArity ``ite 5 do return false
  let c := head.getArg! 1
  let neg := mkApp (mkConst ``Not) c
  let (rule, h) ← if let some h ← tryProof c then
    pure (if dep then ``dite_eq_left else ``ite_eq_left, h)
  else if let some h ← tryProof neg then
    pure (if dep then ``dite_eq_right else ``ite_eq_right, h)
  else
    throwError "forward execution could not select a branch for{indentExpr c}"
  let eq ← mkAppOptM rule #[some c, some (head.getArg! 2), some h, some (head.getArg! 0),
    some (head.getArg! 3), some (head.getArg! 4)]
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let target := ty.replace fun e => if e == action then some head else none
  let g ← g.replaceTargetDefEq target
  let changed ← g.rewrite target eq
  replaceMainGoal [← g.replaceTargetEq changed.eNew changed.eqProof]
  return true

private def runForward (one : Bool) (specs : Array (TSyntax `term)) : TacticM Unit :=
  closeScope <| withMainContext do
    let rules ← specs.mapM (fun stx => elabTerm stx none)
    let (action, state) ← executionInput (← (← getMainGoal).getType)
    if one then
      let head ← exposeStep action
      if ← branchStep action head then return
      if ← executePrefix head state rules then return
    finish (← evaluate action state rules)

/-- Execute one leading bind fragment and leave its continuation, or execute an atomic action. -/
elab "svm_fwd_step" : tactic => runForward true #[]

elab "svm_fwd_step" " using " "[" specs:term,* "]" : tactic => runForward true specs.getElems

/-- Symbolically execute a handler and leave any remaining postcondition proof obligations. -/
elab "svm_fwd" : tactic => runForward false #[]

elab "svm_fwd" " using " "[" specs:term,* "]" : tactic => runForward false specs.getElems

private partial def stepType (ty : Expr) : MetaM Expr := do
  let ty := (← instantiateMVars ty).headBeta.consumeMData
  if ty.isAppOfArity ``ProgramAgaveStep 10 then return ty
  if ty.isAppOf ``Exists then
    return ← lambdaTelescope ty.appArg! fun _ body => stepType body
  if ty.isAppOf ``And then return ← stepType (ty.getArg! 0)
  if let some reduced ← unfoldDefinition? ty then return ← stepType reduced
  throwError "svm_tx_step expects a ProgramAgaveStep goal or an existential step with a postcondition"

private def findDirty (bundle : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``CommitCoverage 8 then
      if ← isDefEq (t.getArg! 6) bundle then return some t.appArg!
  return none

private def requireProof (ty : Expr) (tac : Syntax) : TacticM Expr := do
  let h ← mkFreshExprSyntheticOpaqueMVar ty
  unless ← trySolve h.mvarId! tac do
    throwError "transaction compilation needs a proof of{indentExpr ty}"
  instantiateMVars h

private def solveCommitEq (g : MVarId) (lhs rhs proof : Expr) : TacticM Unit := g.withContext do
  let some (_, source, mid) := (← inferType proof).headBeta.consumeMData.eq? |
    throwError "expected a commit readback equation"
  unless ← pure (source == lhs) <||> withReducible (isDefEq source lhs) do
    unless ← isDefEq source lhs do throwError "commit readback addresses do not match"
  if ← pure (mid == rhs) <||> withReducible (isDefEq mid rhs) then
    g.assign proof
    replaceMainGoal []
  else
    let next ← mkFreshExprSyntheticOpaqueMVar (← mkEq mid rhs)
    g.assign (← mkEqTrans proof next)
    replaceMainGoal [next.mvarId!]
    tryPost next.mvarId!

private def committedSlot? (data : Expr) : Option Expr := do
  guard (data.isAppOfArity ``ChainAcct.data 1)
  let account := data.appArg!
  guard (account.isAppOfArity ``Chain.acctOrEmpty 2)
  let key := account.appArg!
  guard (key.isAppOfArity ``TxSlotBundle.key 8)
  return key.appArg!

private def commitMember (slot list : Expr) : TacticM Expr := do
  match ← listMember? slot (← listConses list) with
  | some h => pure h
  | none => requireProof (← mkAppM ``List.Mem #[slot, list]) (← `(tactic| svm_wire_mem))

private def commitRead (slots lhs : Expr) (reader : Name) : TacticM Expr := do
  let isStruct := reader == ``commitSlot_readStruct
  unless lhs.getAppNumArgs == (if isStruct then 3 else 2) do throwError "expected a fully applied reader"
  let data := if isStruct then lhs.appArg! else lhs.appFn!.appArg!
  let some slot := committedSlot? data | throwError "expected committed bundle slot data"
  let params := (← inferType slots).headBeta.consumeMData.getAppArgs
  let member ← commitMember slot params[7]!
  let h := mkAppN (mkConst ``MultiSlotPost.readback) (params ++ #[slots, slot, member])
  let params := (params.extract 0 7).push params[8]! |>.push slot
  let partialProof ← if isStruct then
      pure <| mkAppN (mkConst reader) (params ++ #[h, lhs.getArg! 0, lhs.getArg! 1])
    else
      let index := lhs.appArg!
      let off := if index.isAppOfArity ``UInt64.toNat 1 then index.appArg!
        else mkApp (mkConst ``UInt64.ofNat) index
      pure <| mkAppN (mkConst reader) (params ++ #[off, h])
  let proofType := (← inferType partialProof).headBeta.consumeMData
  if !proofType.isForall then throwError "expected a commit field fit condition"
  let fit ← requireProof proofType.bindingDomain! (← `(tactic| first
    | (simp only [*, UInt64.toNat_ofNat', UInt64.reduceToNat] <;> decide)
    | svm_wire_arith))
  return mkApp partialProof fit

private partial def commitPost (slots : Expr) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).headBeta.consumeMData
  if ty.isAppOfArity ``And 2 then
    let l ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0)
    let r ← mkFreshExprSyntheticOpaqueMVar ty.appArg!
    g.assign (mkAppN (mkConst ``And.intro) (ty.getAppArgs ++ #[l, r]))
    setGoals [l.mvarId!]
    commitPost slots
    let gs ← getUnsolvedGoals
    setGoals [r.mvarId!]
    commitPost slots
    setGoals (gs ++ (← getUnsolvedGoals))
    return
  if ty.isAppOf ``CleanAccounts then
    let proof ← mkAppM ``MultiSlotPost.clean #[slots]
    if ← isDefEq ty (← inferType proof) then
      g.assign proof
      replaceMainGoal []
      return
  if let some (_, lhs, rhs) := ty.eq? then
    let lhs := lhs.headBeta.consumeMData
    let reader := match lhs.getAppFn.constName? with
      | some ``byteArrayRead => some ``commitSlot_readU8
      | some ``byteArrayReadU16 => some ``commitSlot_readU16
      | some ``byteArrayReadU32 => some ``commitSlot_readU32
      | some ``byteArrayReadU64 => some ``commitSlot_readU64
      | some ``byteArrayReadPubkey => some ``commitSlot_readPubkey
      | some ``TypedStructCodec.readBytes => some ``commitSlot_readStruct
      | _ => none
    if let some reader := reader then
      let saved ← saveState
      try
        solveCommitEq g lhs rhs (← commitRead slots lhs reader)
        return
      catch _ => saved.restore
    let params := (← inferType slots).headBeta.consumeMData.getAppArgs
    if lhs.isAppOfArity ``Chain.accts 2 then
      let key := lhs.appArg!
      if key.isAppOfArity ``TxSlotBundle.key 8 && !rhs.isAppOf ``Chain.accts then
        let saved ← saveState
        try
          let i := key.appArg!
          let member ← commitMember i params[7]!
          let proof := mkAppN (mkConst ``MultiSlotPost.present) (params ++ #[slots, i, member])
          solveCommitEq g lhs rhs proof
          return
        catch _ => saved.restore
      let saved ← saveState
      try
        let disjoint ← mkAppM ``dirtyKeys #[params[6]!, params[7]!]
        let notMem := mkApp (mkConst ``Not) (← mkAppM ``List.Mem #[key, disjoint])
        let h ← requireProof notMem (← `(tactic| first | with_reducible assumption | assumption | decide |
          (simp [dirtyKeys, *]; done)))
        let proof := mkAppN (mkConst ``MultiSlotPost.clean) (params ++ #[slots, key, h])
        solveCommitEq g lhs rhs proof
        return
      catch _ => saved.restore
    if lhs.isAppOfArity ``ByteArray.size 1 then
      if let some i := committedSlot? lhs.appArg! then
        let saved ← saveState
        try
          let member ← commitMember i params[7]!
          let proof := mkAppN (mkConst ``MultiSlotPost.dataLen) (params ++ #[slots, i, member])
          solveCommitEq g lhs rhs proof
          return
        catch _ => saved.restore
      -- Permit definitionally equal account expressions without forcing them through the hot path.
      let saved ← saveState
      try
        let post ← Term.exprToSyntax slots
        if ← trySolve g (← `(tactic| exact MultiSlotPost.dataLen $post _ (by svm_wire_mem))) then
          replaceMainGoal []
          return
      catch _ => pure ()
      saved.restore
  tryPost g

private def compileStep (bundleSyntax : Term) (dirtySyntax : Option Term) (rulesSyntax : Array Term) :
    TacticM Unit := closeScope <| withMainContext do
  let bundle ← elabTerm bundleSyntax none
  let bs ← whnfR (← inferType bundle)
  unless bs.isAppOfArity ``TxSlotBundle 6 do throwError "svm_tx_step expects a TxSlotBundle"
  let ty ← stepType (← (← getMainGoal).getType)
  let args := ty.getAppArgs
  unless (← isDefEq (bs.getArg! 4) args[0]!) && (← isDefEq (bs.getArg! 0) args[7]!) &&
      (← isDefEq (bs.getArg! 2) args[9]!) do
    throwError "the bundle's program ID, input chain, and signer list must match the step"
  let len := bs.getArg! 5
  let dirtyType ← mkAppM ``List #[mkApp (mkConst ``Fin) len]
  let dirty ← match dirtySyntax with
    | some stx => elabTerm stx (some dirtyType)
    | none =>
      match ← findDirty bundle with
      | some d => pure d
      | none => elabTerm (← `(term| [])) (some dirtyType)
  let coverageTy ← mkAppM ``CommitCoverage #[bundle, dirty]
  let cover ← requireProof coverageTy (← `(tactic| svm_wire_cover))
  let s ← mkAppM ``TxSlotBundle.sPre #[bundle]
  let action := mkApp args[1]! (mkConst ``ACC_MEM_LO)
  let rules ← rulesSyntax.mapM (fun stx => elabTerm stx none)
  let cert ← evaluate action s rules
  withMainContext do
    let run ← runEquation cert
    let some (_, _, result) := (← forwardProofType run).eq? | throwError "expected a successful transaction execution"
    let t := result.getArg! 2
    let region ← mkAppM ``dirtyData #[bundle, dirty]
    let mem ← if (← forwardProofType cert).isAppOf ``TxExecState then fitMemory cert region
      else requireProof (← mkAppM ``MemStackOr #[s, t, region]) (← `(tactic| assumption))
    let committed := mkAppN (mkConst ``commitTx) #[bs.getArg! 0, bs.getArg! 1, bs.getArg! 2, t]
    let sign := mkAppN (mkConst ``txSignersAllowed) #[args[2]!, args[4]!, args[9]!]
    let hSign ← requireProof (← whnf sign) (← `(tactic| first | assumption | simp [*]))
    let writable := mkAppN (mkConst ``txSlotsWritable) (bs.getAppArgs ++ #[bundle, dirty])
    let hw ← requireProof (← whnfCore writable) (← `(tactic| svm_wire_writable))
    let pair := mkAppN (mkConst ``stepWithReadback)
      (bs.getAppArgs ++ args.extract 1 7 ++ #[dirty, bundle, t, hSign, run, mem, hw, cover])
    let step ← mkAppM ``And.left #[pair]
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    let target ← if target.isAppOf ``Exists || target.isAppOf ``ProgramAgaveStep then pure target else whnf target
    if target.isAppOfArity ``Exists 2 then
      let post := target.appArg!.beta #[committed]
      let post ← if post.isAppOfArity ``And 2 || post.isAppOf ``ProgramAgaveStep then pure post else whnf post
      if post.isAppOfArity ``And 2 then
        unless ← isDefEq (post.getArg! 0) (← inferType step) do
          throwError "compiled transaction does not match the requested step"
        let next ← mkFreshExprSyntheticOpaqueMVar post.appArg!
        let both := mkAppN (mkConst ``And.intro) (post.getAppArgs ++ #[step, next])
        g.assign (mkAppN (mkConst ``Exists.intro [Level.one]) (target.getAppArgs ++ #[committed, both]))
        replaceMainGoal [next.mvarId!]
        commitPost (← mkAppM ``And.right #[pair])
        return
      if ← isDefEq post (← inferType step) then
        g.assign (mkAppN (mkConst ``Exists.intro [Level.one]) (target.getAppArgs ++ #[committed, step]))
        replaceMainGoal []
        return
    unless ← isDefEq target (← inferType step) do
      throwError "compiled transaction does not match the requested step"
    g.assign step
    replaceMainGoal []

/-- Compile a target transaction, inferring the dirty list from a local coverage proof when present. -/
elab "svm_tx_step" b:term : tactic => compileStep b none #[]

elab "svm_tx_step" b:term " using " "[" specs:term,* "]" : tactic => compileStep b none specs.getElems

private def termBeforeDirty := Parser.withForbidden "dirty" Parser.termParser

elab (priority := high) "svm_tx_step" b:termBeforeDirty &" dirty " d:term : tactic =>
  compileStep ⟨b.raw⟩ (some d) #[]

elab (priority := high) "svm_tx_step" b:termBeforeDirty &" dirty " d:term " using " "[" specs:term,* "]" : tactic =>
  compileStep ⟨b.raw⟩ (some d) specs.getElems

end Tactics

namespace SelfTest

private theorem basic {s : SvmState} {p x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64)
    (hSpan : p.toNat + 8 ≤ 2 ^ 64) :
    ∃ t, (do let z ← checkedAdd64 x y; rawStoreU64 p z) s = .ok () t ∧
      t.readU64 p = x + y := by
  svm_fwd

private theorem preface (s : SvmState) :
    (do let x ← (pure 3 : SolanaM UInt64); pure (x + 1)) s = .ok 4 s := by
  svm_fwd_step
  svm_fwd

@[irreducible] private def echo (x : UInt64) : SolanaM UInt64 := pure x

private theorem echoSpec (x : UInt64) (s : SvmState) :
    TxExecState (fun _ => False) (echo x) s x s := by
  rw [echo]
  exact fwd_pure s x

private theorem dispatch (s : SvmState) (op : UInt64) (same : op = 7) :
    (if op == 7 then echo 5 else SolanaM.fail 1) s = .ok 5 s := by
  svm_fwd_step
  svm_fwd using [echoSpec]

private theorem stack (s : SvmState) (room : StackRoom s 16) :
    TxExecution (fun _ => False) (do
      let p ← stackAlloc 16
      log64 p 0 0 0 0
      pure p) s (fun p t => p = s.stackSp - 16 ∧ t.stackSp = p) := by
  svm_fwd_step
  svm_fwd

private theorem clock (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    ExecOk getClockSlot s (fun r t => r = s.slot ∧ t.stackSp = s.stackSp - 40) := by
  svm_fwd

private theorem disjointRead (s : SvmState) (p q : Ptr) (hRead : s.readU8 q = 17)
    (hRegion : inAccMem q 1) (hDisj : spansDisjoint q 1 p 1) :
    ExecOk (do
      rawStoreU8 p 3
      let byte ← rawLoadU8 q
      SolanaM.require (byte == 17) 1) s (fun _ _ => True) := by
  svm_fwd

private def ownerKey : Pubkey := ⟨1, 0, 0, 0⟩
private def vaultKey : Pubkey := ⟨2, 0, 0, 0⟩
private def programId : Pubkey := ⟨3, 0, 0, 0⟩
private def metas := mkMetas [(ownerKey, false), (vaultKey, true)]
private def signers := [ownerKey]
private def opcode := mkIx1 1
private def vault : Fin metas.length := ⟨1, by decide⟩

private def genesis : Chain :=
  putChainAcct (putChainAcct { accts := fun _ => none } (mkChainAcct ownerKey Pubkey.zero 1 ByteArray.empty))
    (mkChainAcct vaultKey programId 1 ⟨#[42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩)

private def counter (input : Ptr) : SolanaM Unit := do
  let (authority, account, _, pid) ← Input.parseStrict2 input
  checkSigner authority
  checkOwned account pid 17
  checkMagic account 42
  let old ← loadU64 (AccountView.dataPtr account) 8
  let new ← checkedAdd64 old 1
  FrameAuto.Examples.VaultHeader.set_version (AccountView.dataPtr account) 1
  storeU16 (AccountView.dataPtr account) 6 2
  storeU64 (AccountView.dataPtr account) 8 new
  log64 new 0 0 0 0

private abbrev CounterStep :=
  ProgramAgaveStep programId counter (fun _ => False) (fun _ => False) (· = ownerKey)
    (fun _ => False) (fun _ => True)

private abbrev CounterTrace :=
  ProgramAgaveTrace programId counter (fun _ => False) (fun _ => False) (· = ownerKey)
    (fun _ => False) (fun _ => True)

private theorem metaKeys : (metas.map TxAccMeta.key).Nodup := by
  apply mkMetas_nodup
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
  decide

private theorem presentGenesis : ∀ m ∈ metas, genesis.accts m.key ≠ none := by
  intro m hm
  change m ∈ [⟨ownerKey, false⟩, ⟨vaultKey, true⟩] at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · decide
  · obtain rfl := List.mem_singleton.mp hm
    decide

private def bundle (c : Chain) (hSize : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) :
    TxSlotBundle c metas signers opcode programId metas.length :=
  mkBundle metaKeys (by decide) (by decide) hSize

private theorem genesisSize (m : TxAccMeta) (hm : m ∈ metas) :
    (genesis.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
  change m ∈ [⟨ownerKey, false⟩, ⟨vaultKey, true⟩] at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · decide
  · obtain rfl := List.mem_singleton.mp hm
    decide

private theorem endToEnd :
    let b := bundle genesis genesisSize
    ∃ c', CounterStep genesis c' signers ∧
      byteArrayReadU64 (c'.acctOrEmpty (b.key vault)).data 8 = 1 ∧
      c'.accts ownerKey = genesis.accts ownerKey := by
  intro b
  have hCover : CommitCoverage b [vault] := commitCoverage_of_present presentGenesis
  have hSize : (b.acct vault).data.size = 17 := rfl
  have hSlot := b.slot_info (i := vault) rfl
  have hOwner : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr 1)) = readPubkey b.sPre b.progIdPtr :=
    hSlot.2.2.2.2.1.trans b.lift_progId.symm
  have hLen : b.sPre.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) = 17 := hSlot.2.2.2.2.2.2.1
  have hMagic : b.sPre.readU32 (b.dataPtr 1) = 42 := by
    simpa only [u64_add_0, vault] using
      (pre_u32_eq b (i := vault) rfl (off := 0) (by rw [hSize]; decide)).symm.trans (by decide)
  have hOld : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + 8) = 0 :=
    (pre_u64_eq b (i := vault) rfl (off := 8) (by rw [hSize]; decide)).symm.trans (by decide)
  have hSign : ∀ k ∈ signers, k = ownerKey ∧ ¬ False := by simp [signers]
  have hClean : ownerKey ∉ dirtyKeys b [vault] := by decide
  svm_tx_step b
  all_goals first
    | exact commitTx_readOnly_eq genesis metas signers _ (k := ownerKey) rfl
    | (simp only [logState_readU64, TxSlotBundle.dataPtr, vault, show UInt64.ofNat 8 = 8 from rfl,
        SvmState.readU64_writeU64_same, hOld] <;> rfl)

private theorem failGuard (s : SvmState) :
    ¬ ExecOk (SolanaM.require false 1) s (fun _ _ => True) := by
  fail_if_success (have : ExecOk (SolanaM.require false 1) s (fun _ _ => True) := by svm_fwd)
  intro impossible
  obtain ⟨⟨⟩, t, run, _⟩ := impossible
  exact Bool.noConfusion ((require_ok_iff ..).mp run).1

private theorem failWithoutCoverage {c : Chain}
    (b : TxSlotBundle c metas signers opcode programId metas.length) :
    ∃ c', CounterStep c c' signers := by
  fail_if_success svm_tx_step b dirty [vault]
  exact ⟨_, .targetTx _ _ _ _ b.hB (by simp [signers])⟩

private def traceMetas := mkMetas [(vaultKey, true)]
private def traceSlot : Fin traceMetas.length := ⟨0, by decide⟩

private def tickCounter (input : Ptr) : SolanaM Unit := do
  let (account, _, _) ← Input.parseStrict1 input
  let p := AccountView.dataPtr account
  let old ← rawLoadU8 p
  rawStoreU8 p (old + 1)

private abbrev Reachable :=
  ProgramAgaveTrace programId tickCounter (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => True)

private theorem tickCounterExec {c : Chain} (b : TxSlotBundle c traceMetas [] opcode programId traceMetas.length)
    (nd : b.nonDup traceSlot = true) (old : UInt8) (size : (b.acct traceSlot).data.size = 17)
    (pre : byteArrayRead (b.acct traceSlot).data 0 = old) :
    ExecFramed (tickCounter ACC_MEM_LO) b.sPre (dirtyData b [traceSlot])
      (fun _ t => t.readU8 (AccountView.dataPtr (b.slotPtr 0)) = old + 1) := by
  have hNd : ∀ j : Fin traceMetas.length, j.val < 1 → b.nonDup j = true := by
    intro j hj
    have hk : j = traceSlot := Fin.ext (by change j.val = 0; omega)
    exact hk ▸ nd
  have hRead : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 0)) = old := by
    simpa only [u64_add_0, traceSlot, TxSlotBundle.dataPtr] using
      (pre_u8_eq b nd (off := 0) (by rw [size]; decide)).symm.trans pre
  svm_fwd
  all_goals simp only [hRead]

private abbrev CounterFrame :=
  FramedAgaveTrace programId tickCounter (fun _ => False) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ => True) (· = ownerKey)

private theorem advanceCounter {c : Chain} (trace : CounterFrame genesis c)
    (size : (c.acctOrEmpty vaultKey).data.size = 17) (old : UInt8)
    (pre : byteArrayRead (c.acctOrEmpty vaultKey).data 0 = old) :
    ∃ c', CounterFrame genesis c' ∧ (c'.acctOrEmpty vaultKey).data.size = 17 ∧
      byteArrayRead (c'.acctOrEmpty vaultKey).data 0 = old + 1 := by
  let b : TxSlotBundle c traceMetas [] opcode programId traceMetas.length :=
    mkBundle (by decide) (by decide) (by decide) (by
      intro m hm
      obtain rfl := List.mem_singleton.mp hm
      change (c.acctOrEmpty vaultKey).data.size ≤ MAX_PERMITTED_DATA_LENGTH
      rw [size]
      decide)
  have hw : ∀ i ∈ [traceSlot], WritableSlot b i := by
    exact writable_cons ⟨rfl, rfl⟩ writable_nil
  have cover : CommitCoverage b [traceSlot] := commitCoverage_of_slots (Nat.le_refl _) (by
    intro i
    right; right
    exact List.mem_singleton.mpr (Fin.ext (by have hi := i.isLt; change i.val < 1 at hi; change i.val = 0; omega)))
  have clean : ∀ k, k = ownerKey → k ∉ dirtyKeys b [traceSlot] := by
    rintro _ rfl
    change ownerKey ∉ [vaultKey]
    decide
  obtain ⟨t, hTrace, hWord, hSlots⟩ := fwd_to_framedAgaveTrace ⟨[traceSlot], hw, cover⟩ trace
    (by simp) (tickCounterExec b rfl old size pre) clean
  have slot := hSlots.readback traceSlot (by simp)
  refine ⟨commitTx c traceMetas [] t, hTrace, (commitSlot_dataSize slot).trans size, ?_⟩
  have fit : (0 : UInt64).toNat + 1 ≤ (b.acct traceSlot).data.size := by
    change 1 ≤ (c.acctOrEmpty vaultKey).data.size
    rw [size]
    decide
  exact (commitSlot_readU8 slot (off := 0) fit).trans (by
    simpa only [u64_add_0, traceSlot, TxSlotBundle.dataPtr] using hWord)

private theorem fiveTransactions :
    ∃ c', Reachable genesis c' ∧ byteArrayRead (c'.acctOrEmpty vaultKey).data 0 = 47 ∧
      (c'.acctOrEmpty ownerKey).lamports = (genesis.acctOrEmpty ownerKey).lamports := by
  obtain ⟨_, tr₁, sz₁, v₁⟩ := advanceCounter (.refl genesis) rfl 42 rfl
  obtain ⟨_, tr₂, sz₂, v₂⟩ := advanceCounter tr₁ sz₁ 43 v₁
  obtain ⟨_, tr₃, sz₃, v₃⟩ := advanceCounter tr₂ sz₂ 44 v₂
  obtain ⟨_, tr₄, sz₄, v₄⟩ := advanceCounter tr₃ sz₃ 45 v₃
  obtain ⟨c', tr₅, _, v₅⟩ := advanceCounter tr₄ sz₄ 46 v₄
  exact ⟨c', tr₅.trace, v₅, tr₅.read rfl ChainAcct.lamports⟩

end SelfTest

namespace HeartbeatTest

open Lean Elab Tactic in
local elab "check_tx_heartbeat_budget" t:tactic : tactic => do
  let start ← IO.getNumHeartbeats
  evalTactic t
  let used := ((← IO.getNumHeartbeats) - start) / 1000
  if used ≥ 50000 then
    throwError "transaction tactic used {used} heartbeats (limit: 50000)"

private def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
private def payer := key 1
private def pid := key 7
private abbrev metas := mkMetas [(payer, false), (key 2, true), (key 3, true), (key 4, true),
  (key 5, true), (key 6, false)]
private def ix := mkIx1 1
private def sigs := [payer]
private abbrev Slot := Fin metas.length

private abbrev writes : List Slot := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]
private def handler (input : Ptr) : SolanaM Unit := do
  let (auth, src, dst, stats, fees, cfg, _, _) ← Input.parseStrict6 input
  checkSigner auth
  checkWritable src
  checkWritable dst
  checkWritable stats
  checkWritable fees
  let rate ← rawLoadU8 (AccountView.dataPtr cfg)
  SolanaM.require (rate == 3) 1
  let a ← rawLoadU8 (AccountView.dataPtr src)
  let b ← rawLoadU8 (AccountView.dataPtr dst)
  let f ← rawLoadU8 (AccountView.dataPtr fees)
  let n ← rawLoadU8 (AccountView.dataPtr stats)
  let a' ← checkedSub64 a.toUInt64 rate.toUInt64
  let b' ← checkedAdd64 b.toUInt64 2
  let f' ← checkedAdd64 f.toUInt64 1
  let n' ← checkedAdd64 n.toUInt64 1
  rawStoreU8 (AccountView.dataPtr src) a'.toUInt8
  rawStoreU8 (AccountView.dataPtr dst) b'.toUInt8
  rawStoreU8 (AccountView.dataPtr fees) f'.toUInt8
  rawStoreU8 (AccountView.dataPtr stats) n'.toUInt8

private abbrev Step :=
  ProgramAgaveStep pid handler (fun _ => False) (fun _ => False) (· = payer)
    (fun _ => False) (fun _ => True)

/-- Twenty handler actions, four dirty slots, and byte, length, and clean-account readbacks. -/
private theorem sixAccountTransaction {c : Chain} (b : TxSlotBundle c metas sigs ix pid metas.length)
    (dirty : CommitCoverage b writes)
    (writable : ∀ i ∈ writes, WritableSlot b i)
    (nd : ∀ j : Slot, j.val < 6 → b.nonDup j = true)
    (signer : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsSignerOffset) ≠ 0)
    (w1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (w2 : b.sPre.readU8 (b.slotPtr 2 + ABI.accIsWritableOffset) ≠ 0)
    (w3 : b.sPre.readU8 (b.slotPtr 3 + ABI.accIsWritableOffset) ≠ 0)
    (w4 : b.sPre.readU8 (b.slotPtr 4 + ABI.accIsWritableOffset) ≠ 0)
    (rate : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 5)) = 3)
    (src : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 1)) = 10)
    (dst : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 2)) = 20)
    (stats : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 3)) = 30)
    (fees : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 4)) = 40)
    (size : ∀ i : Slot, 1 ≤ (b.acct i).data.size) :
    ∃ c', Step c c' sigs ∧
      byteArrayRead (c'.acctOrEmpty (b.key (⟨3, by decide⟩ : Slot))).data 0 = 31 ∧
      (c'.acctOrEmpty (b.key (⟨1, by decide⟩ : Slot))).data.size = (b.acct ⟨1, by decide⟩).data.size ∧
      c'.accts payer = c.accts payer := by
  have fit : 1 ≤ (b.acct (⟨3, by decide⟩ : Slot)).data.size := size ⟨3, by decide⟩
  have hSign : ∀ k ∈ sigs, k = payer ∧ ¬ False := by simp [sigs]
  have hClean : payer ∉ dirtyKeys b writes := by
    change payer ∉ [key 2, key 3, key 4, key 5]
    decide
  check_tx_heartbeat_budget svm_tx_step b dirty writes using []

end HeartbeatTest

#eval Hygiene.auditNamespace "LeanSVM.Verify.TxForward."

end LeanSVM.Verify.TxForward

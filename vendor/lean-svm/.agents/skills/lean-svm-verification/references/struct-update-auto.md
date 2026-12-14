## §27. StructUpdateAuto

Import `LeanSVM.Verify` or `LeanSVM.Verify.StructUpdateAuto`.

- `svm_struct_update` proves record updates and field readback from successful stores, exact state equations,
  and memory frames. It builds constructor congruence from individual field proofs. A hypothesis
  `codec.read s₀ p = pre` lets the goal use Lean record-update syntax with `pre`.
- `svm_pres_close` splits conjunctions and closes their readbacks, `AccMemUnchanged`, `MemStackOr`,
  and `WritesWithin` goals. It reuses the symbolic memory graph across the conjuncts.
- Run `svm_symexec h` first when the context has a successful handler run. The imported step rules cover
  `storeI64`, `memcpy`, `sysMemcpy`, `memset`, `sysMemset`, and `zeroBytes`. Scalar and public-key
  stores use the existing rules for `storeU8/16/32/64` and `storePubkeyAt`.
- Supply `SpanValid` for the relevant account spans and `spansDisjoint` between symbolic accounts.
  The tactics compute disjoint field spans at constant offsets. For an opaque write region, provide
  an `Avoids` hypothesis. For an opaque codec, supply its projection equations with
  `svm_struct_update using [read_field, …]` or `svm_pres_close using [read_field, …]`.
- A copy reads back bytes from its immediate pre-state. Copy readback requires non-wrapping source and
  destination spans. A field must fit inside the copied or cleared bytes to use a bulk readback rule.

```lean
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.StructUpdateAuto

#check @StructLens
#check @StructLens.after_store
#check @StructLens.preserved
#check @FieldUpdate.u8
#check @FieldUpdate.u16
#check @FieldUpdate.u32
#check @FieldUpdate.u64
#check @FieldUpdate.i64
#check @FieldUpdate.pubkey
#check @codec_preserved
#check @ByteEffect.byte
#check @ByteEffect.frame
#check @memcpy_step
#check @zeroBytes_step
#check @memcpy_writesWithin
#check @zeroBytes_writesWithin

svm_struct CounterRecord where
  | mode : u8 @ 0
  | count : u64 @ 8
  | limit : u64 @ 16

def counterCodec : TypedStructCodec CounterRecord := svm_codec CounterRecord

#check counterCodec

example (p : Ptr) (s₀ s₁ s₂ : SvmState) (pre : CounterRecord) (mode : UInt8) (count : UInt64)
    (hp : SpanValid p 24) (hpre : counterCodec.read s₀ p = pre)
    (h₁ : storeU8 p 0 mode s₀ = .ok () s₁) (h₂ : storeU64 p 8 count s₁ = .ok () s₂) :
    counterCodec.read s₂ p = { pre with mode := mode, count := count } ∧
    (counterCodec.read s₂ p).limit = pre.limit ∧
    MemStackOr s₀ s₂ (inSpan p 24) := by
  svm_pres_close
```

### Generated `svm_struct` lemmas

Every `svm_struct S` also generates whole-struct lemmas. Use sites never unfold the fields of `S.read`,
so a 35-field record costs about as much as a 3-field one. Every lemma takes `hv : SpanValid p S.size`.
Without it, `p + off` can wrap out of `[p, p + S.size)`.

- `S.read_congr`: equal bytes on `[p, p + S.size)` give `S.read s' p = S.read s p`.
- `S.read_of_memEqOutside`, `S.read_of_writesWithin`: a frame, or a `WritesWithin R op` run, whose region
  `R` avoids the span preserves `S.read`.
- `S.read_of_disjoint_write`: `WritesWithin (inSpan q w) op`, `spansDisjoint q w p S.size` and
  `op s = .ok r s'` give `S.read s' p = S.read s p`.
- `S.set_f_read`: `S.set_f p v s = .ok () s'` gives `S.read s' p = { S.read s p with f := v }`.
- `S.set_f_writesWithin_field`: `S.set_f p v` writes only `[p + S.fOff, p + S.fOff + width)`.
  `S.set_f_writesWithin` keeps the whole-struct footprint.
- `S.zero`: the record with every scalar `0` and every key `Pubkey.zero`.
- `S.zeroWords_read`, `S.zeroInit`: generated only when `S.size % 8 = 0`. After
  `CPI.zeroWords p 0 (S.size >>> 3) s = .ok () s'`, `S.read s' p = S.zero`. `zeroInit` adds the frame
  `memEqOutside s'.mem s.mem (inSpan p S.size)` and `s'.stackSp = s.stackSp`.

Each per-field theorem has a proof term linear in the number of fields. The generator assembles
constructor congruence with `svm_struct_congr`, so it never rewrites inside the unfolded record.
`svm_struct_congr` is also available directly. It proves `A = B` when both sides are, or unfold once to,
the same structure constructor.

- `svm_struct_congr [h₀, h₁, …]` takes one proof per field.
- `svm_struct_congr using [h, …]` proves each field from the listed hypotheses. It can also use a store
  elsewhere in the struct (`StructMemWrites`), an unchanged span (`AccMemUnchanged`), or a zeroed span.
  Closed layout facts are proved by `decide`.

`svm_struct_update` and `svm_pres_close` use the generated lemmas for any goal about `S.read t p`,
`codec.read t p` (for `codec := svm_codec S`) or one of their fields. They walk back from `t` one step at a
time:

- a store on a field of the struct uses `S.read_after_set_f`;
- a frame that avoids the span uses `S.read_eq_of_mem_agree`;
- a whole-span `CPI.zeroWords p 0 n` with `8 * n = S.size` uses `S.zeroWords_read`.

A goal `S.read t q = S.read s q` needs one `AccMemUnchanged` chain. A `CPI.zeroWords` run over a
`SpanValid` span is also a frame on that span, so other accounts survive it. `svm_field_eq`
(`StructFrameAuto`) tries the same whole-struct chain before it unfolds a record.

`svm_frame_close` proves `S.read t q = S.read s q` with `S.read_eq_of_mem_agree` and one `AccMemUnchanged`
chain. A write inside a `SpanValid` account is ruled out by a local `spansDisjoint` with the read span,
without arithmetic search. A `CPI.zeroWords` run is a frame on its exact footprint, with no stack part.

Benchmarks on the 35-field `Bench.Market` (heartbeats):

- `market_init`: zero-init, fifteen stores, record readback, and a disjoint account, with `svm_pres_close`.
  About 1,400.
- `market_update`: the record readback alone, with `svm_struct_update`. About 470.
- `market_codec`: a codec readback. About 220.
- `market_handler`: `svm_symexec`, then `svm_pres_close`. About 600.
- `market_frame_close`: `svm_symexec`, then `svm_frame_close`. About 570.

No per-struct `@[svm_symexec_rule]` is generated. `svm_symexec` already unfolds each setter to the builtin
store rule, which gives the exact write and a frame on the field's bytes. A setter rule would only
duplicate that. It would also reset the `hstack` ledger, because `StackStep` is defined downstream of
`svm_struct`. The whole-struct lemmas cannot be registered at all: their run premise `op s = .ok r s'` has
a variable head.

```lean
import LeanSVM.Verify
import LeanSVM.Verify.StructFrameAuto

open LeanSVM LeanSVM.Verify LeanSVM.Verify.StructUpdateAuto

svm_struct Pool where
  total : u64
  admin : pubkey
  fee : u32
  flags : u16
  bump : u8
  tag : u8

#check @Pool.read_congr
#check @Pool.read_of_memEqOutside
#check @Pool.read_of_writesWithin
#check @Pool.read_of_disjoint_write
#check @Pool.set_total_read
#check @Pool.set_admin_writesWithin_field
#check @Pool.zero
#check @Pool.zeroWords_read
#check @Pool.zeroInit

example (p q : Ptr) (s₀ s₁ s₂ s₃ : SvmState) (total : UInt64) (admin : Pubkey)
    (hp : SpanValid p Pool.size) (hq : SpanValid q Pool.size)
    (hd : spansDisjoint p Pool.size q Pool.size)
    (h₀ : CPI.zeroWords p 0 (Pool.size >>> 3) s₀ = .ok () s₁)
    (h₁ : Pool.set_total p total s₁ = .ok () s₂) (h₂ : Pool.set_admin p admin s₂ = .ok () s₃) :
    Pool.read s₃ p = { Pool.zero with total, admin } ∧ Pool.read s₃ q = Pool.read s₀ q ∧
    (Pool.read s₃ p).fee = 0 := by
  svm_pres_close

example (p : Ptr) (s₀ s₁ s₂ : SvmState) (total : UInt64) (hp : SpanValid p Pool.size)
    (h₀ : CPI.zeroWords p 0 (Pool.size >>> 3) s₀ = .ok () s₁)
    (h₁ : Pool.set_total p total s₁ = .ok () s₂) :
    Pool.read s₂ p = { Pool.zero with total } := by
  rw [Pool.set_total_read p total hp h₁, Pool.zeroWords_read p hp h₀]

example (p q : Ptr) (s t : SvmState) (v : UInt8) (hp : SpanValid p Pool.size)
    (hq : SpanValid q Pool.size) (hd : spansDisjoint q Pool.size p Pool.size)
    (h : Pool.set_tag q v s = .ok () t) : Pool.read t p = Pool.read s p :=
  Pool.read_of_disjoint_write hp (Pool.set_tag_writesWithin q v hq) hd h

example (p : Ptr) (s t : SvmState) (hp : SpanValid p Pool.size)
    (h : AccMemUnchanged s t p Pool.size) : Pool.read t p = Pool.read s p := by
  svm_struct_congr using [h, hp]

example (p : Ptr) (s t : SvmState) (hp : SpanValid p Pool.size)
    (h : AccMemUnchanged s t p Pool.size) : Pool.read t p = Pool.read s p := by
  svm_struct_congr [readU64_eq_of_accUnch h hp (by decide), readPubkey_eq_of_accUnch h hp (by decide),
    readU32_eq_of_accUnch h hp (by decide), readU16_eq_of_accUnch h hp (by decide),
    readU8_eq_of_accUnch h hp (by decide), readU8_eq_of_accUnch h hp (by decide)]

example (p q : Ptr) (s₀ s₁ s₂ : SvmState) (total : UInt64)
    (hp : SpanValid p Pool.size) (hq : SpanValid q Pool.size)
    (hd : spansDisjoint p Pool.size q Pool.size)
    (h₀ : CPI.zeroWords p 0 (Pool.size >>> 3) s₀ = .ok () s₁)
    (h₁ : Pool.set_total p total s₁ = .ok () s₂) : Pool.read s₂ q = Pool.read s₀ q := by
  svm_frame_close

example (p : Ptr) (s₀ s₁ s₂ : SvmState) (total : UInt64) (admin : Pubkey)
    (hp : SpanValid p Pool.size) (h₁ : Pool.set_total p total s₀ = .ok () s₁)
    (h₂ : Pool.set_admin p admin s₁ = .ok () s₂) :
    Pool.read s₂ p = { Pool.read s₀ p with total, admin } := by
  svm_field_eq
```

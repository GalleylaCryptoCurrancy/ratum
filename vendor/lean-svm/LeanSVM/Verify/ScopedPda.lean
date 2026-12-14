import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.Hygiene

/-!
# Domain-scoped, satisfiable PDA seed uniqueness (percolator-lean issue #54 #2)

`PdaTargetSeedUnique` quantifies over ALL seed lists of length `≤ 512` and is therefore refutable
by pigeonhole for SHA-256. This file scopes uniqueness to a *domain* `D` of seed byte-strings
(e.g. the seeds actually passed to signed CPIs along a finite trace), which is satisfiable, and
proves that the scoped hypothesis discharges the same PDA-authorization conclusion
(`seeds = targetSeeds`) for every call inside the domain. A concrete off-curve PDA
(`ConcreteIsOffCurvePda`, not an abstract predicate) inhabits the hypotheses.

Note: a domain such as "all seeds of length `≤ 31`" is *not* provably unique without assuming
SHA-256 behaviour (counting alone gives no injectivity); it is a satisfiable assumption only.
Finite domains (traces) are the unconditionally dischargeable case.
-/

namespace LeanSVM.Verify.ScopedPda

open LeanSVM.Verify

/-- Uniqueness of the seed bytes deriving `targetKey` under `progId`, scoped to domain `D`. -/
def DomainScopedPdaUnique (D : List UInt8 → Prop) (progId : Pubkey)
    (targetSeeds : List UInt8) (targetKey : Pubkey) : Prop :=
  ∀ seeds : List UInt8, D seeds →
    pdaDerive seeds (pubkeyToBytes progId) = pubkeyToBytes targetKey → seeds = targetSeeds

/-- The domain of seed byte-strings appearing in a finite trace of signed CPI invocations. -/
def traceDomain (trace : List (List UInt8)) : List UInt8 → Prop := fun ss => ss ∈ trace

/-- No call in the trace derives `targetKey` from seeds other than `targetSeeds`. -/
def TraceNoForeignPdaCollision (trace : List (List UInt8)) (progId : Pubkey)
    (targetSeeds : List UInt8) (targetKey : Pubkey) : Prop :=
  DomainScopedPdaUnique (traceDomain trace) progId targetSeeds targetKey

/-- Alias: collision-freedom of a trace is domain-scoped uniqueness over its seeds. -/
abbrev TracePdaCollisionFree := TraceNoForeignPdaCollision

/-- A signed CPI call: concatenated signer seeds (as hashed by Solana), the caller program id,
    and the PDA key the call claims to sign for. -/
structure SignedCall where
  seeds : List UInt8
  progId : Pubkey
  signer : Pubkey

/-- The call's seeds derive its signer key under its program id. -/
def SignedCall.Derives (c : SignedCall) : Prop :=
  pdaDerive c.seeds (pubkeyToBytes c.progId) = pubkeyToBytes c.signer

/-! ### Relation to the global (pigeonhole-refutable) assumption -/

theorem domainScoped_of_targetSeedUnique {D : List UInt8 → Prop}
    (hD : ∀ s, D s → s.length ≤ 512) {progId : Pubkey} {targetSeeds : List UInt8}
    {targetKey : Pubkey}
    (h : PdaTargetSeedUnique targetKey targetSeeds (pubkeyToBytes progId)) :
    DomainScopedPdaUnique D progId targetSeeds targetKey :=
  fun s hs hd => h s (hD s hs) hd

theorem domainScoped_mono {D E : List UInt8 → Prop} (hDE : ∀ s, D s → E s)
    {progId : Pubkey} {targetSeeds : List UInt8} {targetKey : Pubkey}
    (h : DomainScopedPdaUnique E progId targetSeeds targetKey) :
    DomainScopedPdaUnique D progId targetSeeds targetKey :=
  fun s hs hd => h s (hDE s hs) hd

/-! ### Bridge: the same PDA-authorization conclusion -/

/-- Any in-domain call deriving the target key uses exactly `targetSeeds`. -/
theorem signedCall_seeds_eq {D : List UInt8 → Prop} {targetSeeds : List UInt8}
    {targetKey : Pubkey} (c : SignedCall)
    (hU : DomainScopedPdaUnique D c.progId targetSeeds targetKey)
    (hD : D c.seeds) (hDer : c.Derives) (hKey : c.signer = targetKey) :
    c.seeds = targetSeeds :=
  hU c.seeds hD (by
    have h : pdaDerive c.seeds (pubkeyToBytes c.progId) = pubkeyToBytes c.signer := hDer
    rw [hKey] at h; exact h)

/-- Trace form: every call in a collision-free trace deriving `targetKey` uses `targetSeeds`. -/
theorem trace_call_seeds_eq {trace : List (List UInt8)} {targetSeeds : List UInt8}
    {targetKey : Pubkey} (c : SignedCall)
    (hU : TraceNoForeignPdaCollision trace c.progId targetSeeds targetKey)
    (hMem : c.seeds ∈ trace) (hDer : c.Derives) (hKey : c.signer = targetKey) :
    c.seeds = targetSeeds :=
  signedCall_seeds_eq c hU hMem hDer hKey

/-- Scoped analogue of `pda3_target_seed_unique`: tag, key seed and bump are determined. -/
theorem pda3_domain_scoped_unique {D : List UInt8 → Prop} {progId : Pubkey}
    {targetKey : Pubkey} {tagExp : UInt32} {keyExp : Pubkey} {bumpExp : UInt8}
    (hU : DomainScopedPdaUnique D progId (pda3SeedsBytes tagExp keyExp bumpExp) targetKey)
    {tag : UInt32} {key : Pubkey} {bump : UInt8}
    (hD : D (pda3SeedsBytes tag key bump))
    (hDer : pdaDerive (pda3SeedsBytes tag key bump) (pubkeyToBytes progId) =
      pubkeyToBytes targetKey) :
    tag = tagExp ∧ key = keyExp ∧ bump = bumpExp :=
  pda3SeedsBytes_injective (hU _ hD hDer)

/-! ### Finite domains are always satisfiable -/

/-- A two-element domain is unique as soon as the target seeds derive the key and the other
    seeds either coincide or derive a different key. -/
theorem domainScoped_pair {progId : Pubkey} {t o : List UInt8} {targetKey : Pubkey}
    (hOther : o = t ∨ pdaDerive o (pubkeyToBytes progId) ≠ pubkeyToBytes targetKey) :
    DomainScopedPdaUnique (fun ss => ss = t ∨ ss = o) progId t targetKey := by
  intro s hs hd
  rcases hs with rfl | rfl
  · rfl
  · rcases hOther with h | h
    · exact h
    · exact absurd hd h

/-! ### Concrete off-curve inhabitant -/

/-- A concrete world: program id, canonical `[tag, dexKey, bump]` seeds, the PDA they derive,
    a scoped domain, and an off-curve certificate for the PDA. -/
structure ScopedPdaWorld where
  progId : Pubkey
  targetSeeds : List UInt8
  targetKey : Pubkey
  D : List UInt8 → Prop
  derives : pdaDerive targetSeeds (pubkeyToBytes progId) = pubkeyToBytes targetKey
  inDomain : D targetSeeds
  unique : DomainScopedPdaUnique D progId targetSeeds targetKey
  offCurve : ConcreteIsOffCurvePda targetKey
  /-- The domain has a second, distinct invocation (so uniqueness is not trivial). -/
  other : List UInt8
  otherIn : D other
  otherNe : other ≠ targetSeeds

private def spProg : Pubkey :=
  ⟨0xb55f5e3b772a42c8, 0x5d82d5f182e146ac, 0x25340da87efba508, 0x8841710d49c28c81⟩
private def spDex : Pubkey :=
  ⟨0x0823a4f28e304056, 0x1bf61654845aaecf, 0x429f5d344de7e108, 0xc1cccc89e4875975⟩
private def spVault : Pubkey :=
  ⟨0x183fed3ae2bf6450, 0x641fb5f7dbfe1023, 0x09593df0d4f04807, 0x5b4ab1d17608477e⟩

private theorem spVault_valid :
    pdaDerive (pda3SeedsBytes 0x746C7664 spDex 255) (pubkeyToBytes spProg) =
      pubkeyToBytes spVault ∧ ConcreteIsOffCurvePda spVault :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

/-- A second, distinct invocation (bump 254) that derives a different key. -/
private theorem spOther_ne :
    pdaDerive (pda3SeedsBytes 0x746C7664 spDex 254) (pubkeyToBytes spProg) ≠
      pubkeyToBytes spVault := by decide +kernel

/-- **Non-vacuity**: a genuine inhabitant satisfying `DomainScopedPdaUnique` (over the
    two-invocation domain `{["vault",dex,255], ["vault",dex,254]}`) AND `ConcreteIsOffCurvePda`
    exists, with standard axioms only. -/
theorem exists_concrete_pda_world_inhabitant : Nonempty ScopedPdaWorld := by
  have hne : pda3SeedsBytes 0x746C7664 spDex 254 ≠ pda3SeedsBytes 0x746C7664 spDex 255 := by
    intro h
    have := (pda3SeedsBytes_injective h).2.2
    exact absurd this (by decide)
  exact ⟨{
    progId := spProg
    targetSeeds := pda3SeedsBytes 0x746C7664 spDex 255
    targetKey := spVault
    D := fun ss => ss = pda3SeedsBytes 0x746C7664 spDex 255 ∨
                   ss = pda3SeedsBytes 0x746C7664 spDex 254
    derives := spVault_valid.1
    inDomain := Or.inl rfl
    unique := domainScoped_pair (Or.inr spOther_ne)
    offCurve := spVault_valid.2
    other := pda3SeedsBytes 0x746C7664 spDex 254
    otherIn := Or.inr rfl
    otherNe := hne }⟩

end LeanSVM.Verify.ScopedPda

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.ScopedPda."

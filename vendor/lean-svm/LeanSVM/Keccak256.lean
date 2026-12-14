/-
  LeanSVM.Keccak256
  Pure, zero-dependency, byte-exact Original Keccak-256 implementation in Lean 4
  for faithful `sol_keccak256` syscall verification in `LeanSVM.Runtime`.

  Cryptographic specification (matching Agave `solana_keccak_hasher` / `sha3::Keccak256`):
  - Sponge over `Keccak-f[1600]` (25 little-endian 64-bit lanes, 24 rounds)
  - Rate `r = 1088` bits (`136` bytes = `17` lanes), capacity `c = 512` bits (`64` bytes = `8` lanes)
  - **Original Keccak `pad10*1` padding** (domain byte `0x01`, final byte `|= 0x80`,
    collapsing to `0x81` when `msg.length % 136 = 135`), NOT NIST SHA3-256 (`0x06`)!
  - 32-byte (`256`-bit) little-endian digest squeezed from lanes `A[0,0]..A[3,0]`.

  Strict GMP-native `Nat` core with streaming lane absorption and explicit continuation
  forcing reduces all test vectors (including multi-block and exact rate-boundary
  135/136/137/272-byte inputs) directly in the Lean 4 kernel with ZERO `maxRecDepth` /
  `maxHeartbeats` bumps, ZERO `sorry`, ZERO `native_decide`, ZERO `bv_decide`,
  strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace LeanSVM.Keccak256

/-- Keccak-256 sponge rate in bytes (`1088` bits = `136` bytes = `17` 64-bit lanes). -/
def rate : Nat := 136

/-- 64-bit all-ones mask `2^64 - 1`. -/
def mask64 : Nat := 18446744073709551615

/-- Final padding bit `0x80` at byte 135 (MSB of lane 16 = `0x80 <<< 56`). -/
def finalPadBit : Nat := 9223372036854775808

/-- 24 `Keccak-f[1600]` round constants `RC[0..23]`. -/
def RC : List Nat :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- 64-bit left rotation `ROTL^r(x)` using GMP-native `%`, `*`, `/`, `+`
    where `d = 2^(64 - r)` and `m = 2^r` for `1 ≤ r < 64` and `x < 2^64`. -/
@[inline] def rotl64 (x d m : Nat) : Nat :=
  (x % d) * m + (x / d)

/-- Little-endian 64-bit lane from 8 bytes. -/
@[inline] def leU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Nat :=
  b0.toNat +
  b1.toNat * 256 +
  b2.toNat * 65536 +
  b3.toNat * 16777216 +
  b4.toNat * 4294967296 +
  b5.toNat * 1099511627776 +
  b6.toNat * 281474976710656 +
  b7.toNat * 72057594037927936

/-- Serialize a 64-bit lane as 8 little-endian bytes. -/
@[inline] def u64ToLeBytes (w : Nat) : List UInt8 :=
  [UInt8.ofNat (w % 256),
   UInt8.ofNat ((w / 256) % 256),
   UInt8.ofNat ((w / 65536) % 256),
   UInt8.ofNat ((w / 16777216) % 256),
   UInt8.ofNat ((w / 4294967296) % 256),
   UInt8.ofNat ((w / 1099511627776) % 256),
   UInt8.ofNat ((w / 281474976710656) % 256),
   UInt8.ofNat ((w / 72057594037927936) % 256)]

/-- 25-lane `Keccak-f[1600]` state `A[x, y]` (`aXY` denotes lane `(x, y)`, linear index `x + 5*y`). -/
structure State where
  a00 : Nat
  a10 : Nat
  a20 : Nat
  a30 : Nat
  a40 : Nat
  a01 : Nat
  a11 : Nat
  a21 : Nat
  a31 : Nat
  a41 : Nat
  a02 : Nat
  a12 : Nat
  a22 : Nat
  a32 : Nat
  a42 : Nat
  a03 : Nat
  a13 : Nat
  a23 : Nat
  a33 : Nat
  a43 : Nat
  a04 : Nat
  a14 : Nat
  a24 : Nat
  a34 : Nat
  a44 : Nat
  deriving Repr, BEq, DecidableEq

/-- All-zero initial `Keccak-f[1600]` state. -/
def initState : State :=
  { a00 := 0, a10 := 0, a20 := 0, a30 := 0, a40 := 0,
    a01 := 0, a11 := 0, a21 := 0, a31 := 0, a41 := 0,
    a02 := 0, a12 := 0, a22 := 0, a32 := 0, a42 := 0,
    a03 := 0, a13 := 0, a23 := 0, a33 := 0, a43 := 0,
    a04 := 0, a14 := 0, a24 := 0, a34 := 0, a44 := 0 }

def forceNat {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

private def forceNat5 {α : Type} (x0 x1 x2 x3 x4 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → α) : α :=
  forceNat x0 fun v0 =>
  forceNat x1 fun v1 =>
  forceNat x2 fun v2 =>
  forceNat x3 fun v3 =>
  forceNat x4 fun v4 =>
    k v0 v1 v2 v3 v4

def forceState {α : Type} (st : State) (k : State → α) : α :=
  match st with
  | ⟨a00, a10, a20, a30, a40,
     a01, a11, a21, a31, a41,
     a02, a12, a22, a32, a42,
     a03, a13, a23, a33, a43,
     a04, a14, a24, a34, a44⟩ =>
    k ⟨a00, a10, a20, a30, a40,
       a01, a11, a21, a31, a41,
       a02, a12, a22, a32, a42,
       a03, a13, a23, a33, a43,
       a04, a14, a24, a34, a44⟩

/-- Strict `χ` (Chi) step on one 5-lane row, forcing inputs and outputs to flat GMP `Nat` literals. -/
private def chiRow {α : Type} (b0 b1 b2 b3 b4 : Nat)
    (k : Nat → Nat → Nat → Nat → Nat → α) : α :=
  forceNat5 b0 b1 b2 b3 b4 fun v0 v1 v2 v3 v4 =>
    forceNat5
      (v0 ^^^ ((mask64 - v1) &&& v2))
      (v1 ^^^ ((mask64 - v2) &&& v3))
      (v2 ^^^ ((mask64 - v3) &&& v4))
      (v3 ^^^ ((mask64 - v4) &&& v0))
      (v4 ^^^ ((mask64 - v0) &&& v1))
      k

/-- One round of `Keccak-f[1600]` (`ι ∘ χ ∘ π ∘ ρ ∘ θ`) with round constant `rc`. -/
def keccakRound (st : State) (rc : Nat) : State :=
  let ⟨a00, a10, a20, a30, a40,
       a01, a11, a21, a31, a41,
       a02, a12, a22, a32, a42,
       a03, a13, a23, a33, a43,
       a04, a14, a24, a34, a44⟩ := st
  -- θ (Theta): column parities C[0..4] and D[0..4]
  forceNat5
    (a00 ^^^ a01 ^^^ a02 ^^^ a03 ^^^ a04)
    (a10 ^^^ a11 ^^^ a12 ^^^ a13 ^^^ a14)
    (a20 ^^^ a21 ^^^ a22 ^^^ a23 ^^^ a24)
    (a30 ^^^ a31 ^^^ a32 ^^^ a33 ^^^ a34)
    (a40 ^^^ a41 ^^^ a42 ^^^ a43 ^^^ a44)
    fun c0 c1 c2 c3 c4 =>
  forceNat5
    (c4 ^^^ rotl64 c1 9223372036854775808 2)
    (c0 ^^^ rotl64 c2 9223372036854775808 2)
    (c1 ^^^ rotl64 c3 9223372036854775808 2)
    (c2 ^^^ rotl64 c4 9223372036854775808 2)
    (c3 ^^^ rotl64 c0 9223372036854775808 2)
    fun d0 d1 d2 d3 d4 =>
  -- ρ & π (Rho + Pi) followed row-by-row by χ (Chi) and ι (Iota)
  chiRow
    (a00 ^^^ d0)
    (rotl64 (a11 ^^^ d1) 1048576 17592186044416)
    (rotl64 (a22 ^^^ d2) 2097152 8796093022208)
    (rotl64 (a33 ^^^ d3) 8796093022208 2097152)
    (rotl64 (a44 ^^^ d4) 1125899906842624 16384)
    fun r00 r10 r20 r30 r40 =>
  forceNat (r00 ^^^ rc) fun r00' =>
  chiRow
    (rotl64 (a30 ^^^ d3) 68719476736 268435456)
    (rotl64 (a41 ^^^ d4) 17592186044416 1048576)
    (rotl64 (a02 ^^^ d0) 2305843009213693952 8)
    (rotl64 (a13 ^^^ d1) 524288 35184372088832)
    (rotl64 (a24 ^^^ d2) 8 2305843009213693952)
    fun r01 r11 r21 r31 r41 =>
  chiRow
    (rotl64 (a10 ^^^ d1) 9223372036854775808 2)
    (rotl64 (a21 ^^^ d2) 288230376151711744 64)
    (rotl64 (a32 ^^^ d3) 549755813888 33554432)
    (rotl64 (a43 ^^^ d4) 72057594037927936 256)
    (rotl64 (a04 ^^^ d0) 70368744177664 262144)
    fun r02 r12 r22 r32 r42 =>
  chiRow
    (rotl64 (a40 ^^^ d4) 137438953472 134217728)
    (rotl64 (a01 ^^^ d0) 268435456 68719476736)
    (rotl64 (a12 ^^^ d1) 18014398509481984 1024)
    (rotl64 (a23 ^^^ d2) 562949953421312 32768)
    (rotl64 (a34 ^^^ d3) 256 72057594037927936)
    fun r03 r13 r23 r33 r43 =>
  chiRow
    (rotl64 (a20 ^^^ d2) 4 4611686018427387904)
    (rotl64 (a31 ^^^ d3) 512 36028797018963968)
    (rotl64 (a42 ^^^ d4) 33554432 549755813888)
    (rotl64 (a03 ^^^ d0) 8388608 2199023255552)
    (rotl64 (a14 ^^^ d1) 4611686018427387904 4)
    fun r04 r14 r24 r34 r44 =>
  { a00 := r00', a10 := r10, a20 := r20, a30 := r30, a40 := r40,
    a01 := r01,  a11 := r11, a21 := r21, a31 := r31, a41 := r41,
    a02 := r02,  a12 := r12, a22 := r22, a32 := r32, a42 := r42,
    a03 := r03,  a13 := r13, a23 := r23, a33 := r33, a43 := r43,
    a04 := r04,  a14 := r14, a24 := r24, a34 := r34, a44 := r44 }

/-- Run all 24 rounds of `Keccak-f[1600]` strictly (forcing the state between every round). -/
def runRounds : List Nat → State → State
  | [], st => st
  | rc :: rcs, st => forceState (keccakRound st rc) (runRounds rcs)

/-- Full 24-round `Keccak-f[1600]` permutation. -/
def permute (st : State) : State :=
  runRounds RC st

/-- Strictly XOR a 64-bit word `w` into rate lane `idx ∈ 0..16` of `st`. -/
def xorRateLane (st : State) (idx : Nat) (w : Nat) : State :=
  match idx with
  | 0  => forceNat (st.a00 ^^^ w) fun v => { st with a00 := v }
  | 1  => forceNat (st.a10 ^^^ w) fun v => { st with a10 := v }
  | 2  => forceNat (st.a20 ^^^ w) fun v => { st with a20 := v }
  | 3  => forceNat (st.a30 ^^^ w) fun v => { st with a30 := v }
  | 4  => forceNat (st.a40 ^^^ w) fun v => { st with a40 := v }
  | 5  => forceNat (st.a01 ^^^ w) fun v => { st with a01 := v }
  | 6  => forceNat (st.a11 ^^^ w) fun v => { st with a11 := v }
  | 7  => forceNat (st.a21 ^^^ w) fun v => { st with a21 := v }
  | 8  => forceNat (st.a31 ^^^ w) fun v => { st with a31 := v }
  | 9  => forceNat (st.a41 ^^^ w) fun v => { st with a41 := v }
  | 10 => forceNat (st.a02 ^^^ w) fun v => { st with a02 := v }
  | 11 => forceNat (st.a12 ^^^ w) fun v => { st with a12 := v }
  | 12 => forceNat (st.a22 ^^^ w) fun v => { st with a22 := v }
  | 13 => forceNat (st.a32 ^^^ w) fun v => { st with a32 := v }
  | 14 => forceNat (st.a42 ^^^ w) fun v => { st with a42 := v }
  | 15 => forceNat (st.a03 ^^^ w) fun v => { st with a03 := v }
  | _  => forceNat (st.a13 ^^^ w) fun v => { st with a13 := v }

/-- Pack `0..7` trailing message bytes followed by Original Keccak domain byte `0x01`
    into a little-endian 64-bit lane. -/
private def padPartialLane : List UInt8 → Nat
  | [] => 0x01
  | [b0] => b0.toNat + 256
  | [b0, b1] => b0.toNat + b1.toNat * 256 + 65536
  | [b0, b1, b2] => b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + 16777216
  | [b0, b1, b2, b3] =>
    b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 + 4294967296
  | [b0, b1, b2, b3, b4] =>
    b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
    b4.toNat * 4294967296 + 1099511627776
  | [b0, b1, b2, b3, b4, b5] =>
    b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
    b4.toNat * 4294967296 + b5.toNat * 1099511627776 + 281474976710656
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: _ =>
    b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 +
    b4.toNat * 4294967296 + b5.toNat * 1099511627776 + b6.toNat * 281474976710656 +
    72057594037927936

/-- Streaming Keccak-256 sponge absorption with Original Keccak `pad10*1` padding:
    - Consumes 8 bytes per full lane (`0..16`), applying `Keccak-f[1600]` after lane 16.
    - On `< 8` remaining bytes, absorbs the trailing bytes + domain byte `0x01`, XORs the
      closing `0x80` bit into byte 135 (lane 16 MSB — automatically collapsing to `0x81`
      when `msg.length % 136 = 135`), and applies the final `Keccak-f[1600]` permutation. -/
def absorbStream : List UInt8 → Nat → State → State
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, laneIdx, st =>
    let w := leU64 b0 b1 b2 b3 b4 b5 b6 b7
    let st1 := xorRateLane st laneIdx w
    if laneIdx == 16 then
      forceState (permute st1) (absorbStream rest 0)
    else
      forceState st1 (absorbStream rest (laneIdx + 1))
  | remBytes, laneIdx, st =>
    let w := padPartialLane remBytes
    let st1 := xorRateLane st laneIdx w
    let st2 := forceNat (st1.a13 ^^^ finalPadBit) fun v => { st1 with a13 := v }
    permute st2

/-- Squeeze the exact 32-byte (`256`-bit) little-endian digest from lanes `A[0,0]..A[3,0]`. -/
def stateToBytes (st : State) : List UInt8 :=
  u64ToLeBytes st.a00 ++ u64ToLeBytes st.a10 ++ u64ToLeBytes st.a20 ++ u64ToLeBytes st.a30

/-- Pure Original Keccak-256 over a byte list, returning an exact 32-byte digest. -/
def hash (msg : List UInt8) : List UInt8 :=
  stateToBytes (absorbStream msg 0 initState)

/-- **THEOREM (`Keccak256.hash_length`)**: Every Keccak-256 digest has exact length 32 bytes. -/
theorem hash_length (msg : List UInt8) : (hash msg).length = 32 := by
  unfold hash stateToBytes u64ToLeBytes
  rfl

/-- Tail-recursive helper to construct `List.replicate n b` in minimal kernel recursion depth. -/
def repeatByte (n : Nat) (b : UInt8) : List UInt8 :=
  go n []
where
  go : Nat → List UInt8 → List UInt8
    | 0, acc => acc
    | k + 1, acc => go k (b :: acc)

private theorem repeatByte_go_eq (b : UInt8) :
    ∀ (n : Nat) (acc : List UInt8), repeatByte.go b n acc = List.replicate n b ++ acc
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [repeatByte.go, repeatByte_go_eq b k (b :: acc), List.replicate_succ']
    simp [List.append_assoc]

theorem repeatByte_eq_replicate (n : Nat) (b : UInt8) :
    repeatByte n b = List.replicate n b := by
  unfold repeatByte
  rw [repeatByte_go_eq, List.append_nil]

/-- Tail-recursive helper to construct `(List.range n).map UInt8.ofNat` in minimal kernel depth. -/
def seqBytes (n : Nat) : List UInt8 :=
  go n []
where
  go : Nat → List UInt8 → List UInt8
    | 0, acc => acc
    | k + 1, acc => go k (UInt8.ofNat k :: acc)

private theorem seqBytes_go_eq :
    ∀ (n : Nat) (acc : List UInt8), seqBytes.go n acc = (List.range n).map UInt8.ofNat ++ acc
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [seqBytes.go, seqBytes_go_eq k (UInt8.ofNat k :: acc), List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]

theorem seqBytes_eq_range (n : Nat) :
    seqBytes n = (List.range n).map UInt8.ofNat := by
  unfold seqBytes
  rw [seqBytes_go_eq, List.append_nil]

/-- **THEOREM (`Keccak256.keccak_empty`)**: Kernel-checked Original Keccak-256 vector `Keccak256("")`. -/
theorem keccak_empty :
    hash [] =
      [0xc5, 0xd2, 0x46, 0x01, 0x86, 0xf7, 0x23, 0x3c,
       0x92, 0x7e, 0x7d, 0xb2, 0xdc, 0xc7, 0x03, 0xc0,
       0xe5, 0x00, 0xb6, 0x53, 0xca, 0x82, 0x27, 0x3b,
       0x7b, 0xfa, 0xd8, 0x04, 0x5d, 0x85, 0xa4, 0x70] := by
  rfl

/-- **THEOREM (`Keccak256.keccak_abc`)**: Kernel-checked Original Keccak-256 vector `Keccak256("abc")`. -/
theorem keccak_abc :
    hash [0x61, 0x62, 0x63] =
      [0x4e, 0x03, 0x65, 0x7a, 0xea, 0x45, 0xa9, 0x4f,
       0xc7, 0xd4, 0x7b, 0xa8, 0x26, 0xc8, 0xd6, 0x67,
       0xc0, 0xd1, 0xe6, 0xe3, 0x3a, 0x64, 0xa0, 0x36,
       0xec, 0x44, 0xf5, 0x8f, 0xa1, 0x2d, 0x6c, 0x45] := by
  rfl

/-- **THEOREM (`Keccak256.keccak_fox`)**: Kernel-checked Original Keccak-256 vector
    `Keccak256("The quick brown fox jumps over the lazy dog")`. -/
theorem keccak_fox :
    hash [0x54, 0x68, 0x65, 0x20, 0x71, 0x75, 0x69, 0x63,
          0x6b, 0x20, 0x62, 0x72, 0x6f, 0x77, 0x6e, 0x20,
          0x66, 0x6f, 0x78, 0x20, 0x6a, 0x75, 0x6d, 0x70,
          0x73, 0x20, 0x6f, 0x76, 0x65, 0x72, 0x20, 0x74,
          0x68, 0x65, 0x20, 0x6c, 0x61, 0x7a, 0x79, 0x20,
          0x64, 0x6f, 0x67] =
      [0x4d, 0x74, 0x1b, 0x6f, 0x1e, 0xb2, 0x9c, 0xb2,
       0xa9, 0xb9, 0x91, 0x1c, 0x82, 0xf5, 0x6f, 0xa8,
       0xd7, 0x3b, 0x04, 0x95, 0x9d, 0x3d, 0x9d, 0x22,
       0x28, 0x95, 0xdf, 0x6c, 0x0b, 0x28, 0xaa, 0x15] := by
  rfl

/-- **THEOREM (`Keccak256.keccak_rate_135`)**: Kernel-checked rate-boundary vector
    `Keccak256("a" * 135)` exercising the single-byte `0x01 ||| 0x80 = 0x81` padding edge case. -/
theorem keccak_rate_135 :
    hash (List.replicate 135 0x61) =
      [0x34, 0x36, 0x7d, 0xc2, 0x48, 0xbb, 0xd8, 0x32,
       0xf4, 0xe3, 0xe6, 0x9d, 0xfa, 0xac, 0x2f, 0x92,
       0x63, 0x8b, 0xd0, 0xbb, 0xd1, 0x8f, 0x29, 0x12,
       0xba, 0x4e, 0xf4, 0x54, 0x91, 0x9c, 0xf4, 0x46] := by
  rw [← repeatByte_eq_replicate]; rfl

/-- **THEOREM (`Keccak256.keccak_rate_135_seq`)**: Kernel-checked non-constant rate-boundary vector
    `Keccak256([0x00, 0x01, ..., 0x86])` verifying little-endian lane assembly and `0x81` padding. -/
theorem keccak_rate_135_seq :
    hash ((List.range 135).map UInt8.ofNat) =
      [0xcb, 0xdf, 0xd9, 0xde, 0xe5, 0xfa, 0xad, 0x38,
       0x18, 0xd6, 0xb0, 0x6f, 0x95, 0xa2, 0x19, 0xfd,
       0x29, 0x0b, 0x0e, 0x17, 0x06, 0xf6, 0xa8, 0x2e,
       0x5a, 0x59, 0x5b, 0x9c, 0xe9, 0xfa, 0xca, 0x62] := by
  rw [← seqBytes_eq_range]; rfl

/-- **THEOREM (`Keccak256.keccak_rate_136`)**: Kernel-checked exact 1-rate-block vector
    `Keccak256("a" * 136)` requiring a full second padding block `[0x01, 0x00*134, 0x80]`. -/
theorem keccak_rate_136 :
    hash (List.replicate 136 0x61) =
      [0xa6, 0xc4, 0xd4, 0x03, 0x27, 0x9f, 0xe3, 0xe0,
       0xaf, 0x03, 0x72, 0x9c, 0xaa, 0xda, 0x83, 0x74,
       0xb5, 0xca, 0x54, 0xd8, 0x06, 0x53, 0x29, 0xa3,
       0xeb, 0xca, 0xeb, 0x4b, 0x60, 0xaa, 0x38, 0x6e] := by
  rw [← repeatByte_eq_replicate]; rfl

/-- **THEOREM (`Keccak256.keccak_rate_137`)**: Kernel-checked 2-block crossing vector
    `Keccak256("a" * 137)`. -/
theorem keccak_rate_137 :
    hash (List.replicate 137 0x61) =
      [0xd8, 0x69, 0xf6, 0x39, 0xc7, 0x04, 0x6b, 0x49,
       0x29, 0xfc, 0x92, 0xa4, 0xd9, 0x88, 0xa8, 0xb2,
       0x2c, 0x55, 0xfb, 0xad, 0xb8, 0x02, 0xc0, 0xc6,
       0x6e, 0xbc, 0xd4, 0x84, 0xf1, 0x91, 0x5f, 0x39] := by
  rw [← repeatByte_eq_replicate]; rfl

/-- **THEOREM (`Keccak256.keccak_rate_272`)**: Kernel-checked 3-block vector
    `Keccak256("a" * 272)` (2 full data blocks + 1 full padding block). -/
theorem keccak_rate_272 :
    hash (List.replicate 272 0x61) =
      [0xcf, 0x7f, 0xcd, 0x4f, 0x70, 0x5e, 0xe7, 0x49,
       0x93, 0x0d, 0x19, 0xca, 0x84, 0x56, 0x1a, 0x9b,
       0xf6, 0x25, 0x16, 0xbd, 0x90, 0xa4, 0x71, 0x54,
       0x5f, 0xa2, 0xf4, 0x9f, 0xdc, 0x7e, 0x63, 0xc8] := by
  rw [← repeatByte_eq_replicate]; rfl

/-- **THEOREM (`Keccak256.keccak_len2_ab`)**: Kernel-checked Original Keccak-256 vector
    `Keccak256("ab")` covering `len % 8 = 2` in `padPartialLane`. -/
theorem keccak_len2_ab :
    hash [0x61, 0x62] =
      [0x67, 0xfa, 0xd3, 0xbf, 0xa1, 0xe0, 0x32, 0x1b,
       0xd0, 0x21, 0xca, 0x80, 0x5c, 0xe1, 0x48, 0x76,
       0xe5, 0x0a, 0xca, 0xc8, 0xca, 0x85, 0x32, 0xed,
       0xa8, 0xcb, 0xf9, 0x24, 0xda, 0x56, 0x51, 0x60] := by
  rfl

/-- **THEOREM (`Keccak256.keccak_len4_abcd`)**: Kernel-checked Original Keccak-256 vector
    `Keccak256("abcd")` covering `len % 8 = 4` in `padPartialLane`. -/
theorem keccak_len4_abcd :
    hash [0x61, 0x62, 0x63, 0x64] =
      [0x48, 0xbe, 0xd4, 0x4d, 0x1b, 0xcd, 0x12, 0x4a,
       0x28, 0xc2, 0x7f, 0x34, 0x3a, 0x81, 0x7e, 0x5f,
       0x52, 0x43, 0x19, 0x0d, 0x3c, 0x52, 0xbf, 0x34,
       0x7d, 0xaf, 0x87, 0x6d, 0xe1, 0xdb, 0xbf, 0x77] := by
  rfl

/-- **THEOREM (`Keccak256.keccak_len5_abcde`)**: Kernel-checked Original Keccak-256 vector
    `Keccak256("abcde")` covering `len % 8 = 5` in `padPartialLane`. -/
theorem keccak_len5_abcde :
    hash [0x61, 0x62, 0x63, 0x64, 0x65] =
      [0x63, 0x77, 0xc7, 0xe6, 0x60, 0x81, 0xcb, 0x65,
       0xe4, 0x73, 0xc1, 0xb9, 0x5d, 0xb5, 0x19, 0x5a,
       0x27, 0xd0, 0x4a, 0x71, 0x08, 0xb4, 0x68, 0x89,
       0x02, 0x24, 0xbe, 0xdb, 0xe1, 0xa8, 0xa6, 0xeb] := by
  rfl

/-- **THEOREM (`Keccak256.keccak_len6_abcdef`)**: Kernel-checked Original Keccak-256 vector
    `Keccak256("abcdef")` covering `len % 8 = 6` in `padPartialLane`. -/
theorem keccak_len6_abcdef :
    hash [0x61, 0x62, 0x63, 0x64, 0x65, 0x66] =
      [0xac, 0xd0, 0xc3, 0x77, 0xfe, 0x36, 0xd5, 0xb2,
       0x09, 0x12, 0x51, 0x85, 0xbc, 0x3a, 0xc4, 0x11,
       0x55, 0xed, 0x1b, 0xf7, 0x10, 0x3e, 0xf9, 0xf0,
       0xc2, 0xaf, 0xf4, 0x32, 0x04, 0x60, 0xb6, 0xdf] := by
  rfl

end LeanSVM.Keccak256

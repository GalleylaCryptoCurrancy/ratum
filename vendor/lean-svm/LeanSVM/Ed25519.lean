/-
  LeanSVM.Ed25519
  Pure, zero-dependency, kernel-evaluable Ed25519 point decompression matching
  Agave / `curve25519-dalek`'s `solana_pubkey::Pubkey::is_on_curve`
  (`CompressedEdwardsY::decompress().is_some()`).

  Shared by BOTH `LeanSVM.Runtime` (for Agave-exact off-curve rejection in
  `cpiSignedBySeedsLoop` / `sol_invoke_signed_c`) and `LeanSVM.Verify.CryptoPda`
  (for `ConcreteIsOffCurvePda`), guaranteeing zero circularity and 100% definitional
  agreement between runtime CPI enforcement and formal verification.

  Zero `sorry`, zero custom axioms, zero external dependencies, zero heartbeat bumps.
-/

namespace LeanSVM.Ed25519

/-- Curve25519 / Ed25519 field prime `p = 2^255 - 19`. -/
def p : Nat :=
  57896044618658097711785492504343953926634992332820282019728792003956564819949

/-- Twisted Edwards constant `d = -121665 * 121666^(-1) mod p` for `-x^2 + y^2 = 1 + d*x^2*y^2`. -/
def d : Nat :=
  37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- Square-root exponent `(p - 5) / 8 = 2^252 - 3`. -/
def exp : Nat :=
  7237005577332262213973186563042994240829374041602535252466099000494570602493

/-- Constant `2^255` used to clear the top sign bit of a 32-byte compressed Edwards point. -/
def mask255 : Nat :=
  57896044618658097711785492504343953926634992332820282019728792003956564819968

theorem p_eq : p = 2 ^ 255 - 19 := by decide
theorem d_spec : (d * 121666 + 121665) % p = 0 := by decide
theorem exp_eq : exp = (p - 5) / 8 := by decide
theorem mask255_eq : mask255 = 2 ^ 255 := by decide

/-- Strict binary square-and-multiply `base^exp mod m` with structural fuel
    (256 steps suffices for every 255-bit exponent; forces intermediates at every bit
    so Lean's kernel evaluates modular exponentiation in GMP with zero heartbeat bumps). -/
def modPowGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, base, e, acc =>
    match e with
    | 0 => acc
    | _ =>
      let acc' := if e % 2 == 1 then (acc * base) % m else acc
      let base' := (base * base) % m
      let e' := e / 2
      match acc', base' with
      | 0, 0 => modPowGo m fuel 0 e' 0
      | 0, b + 1 => modPowGo m fuel (b + 1) e' 0
      | a + 1, 0 => modPowGo m fuel 0 e' (a + 1)
      | a + 1, b + 1 => modPowGo m fuel (b + 1) e' (a + 1)

/-- Modular exponentiation `base^e mod m` for exponents `e < 2^256`. -/
def modPow (base e m : Nat) : Nat :=
  modPowGo m 256 (base % m) e 1

/-- Interpret any little-endian byte list as a natural number. -/
def leBytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * leBytesToNat rest

/-- **Exact Agave / `curve25519-dalek` Ed25519 Point Decompression on a 256-bit LE natural**:
    Matches `solana_pubkey::Pubkey::is_on_curve` (`CompressedEdwardsY::decompress().is_some()`):
    1. Mask off the top sign bit (bit 255) and reduce `y = (n % 2^255) % p`
       (matching `curve25519_dalek::field::FieldElement::from_bytes`, which reduces mod `p`).
    2. Compute `u = (y^2 - 1) mod p` and `v = (d * y^2 + 1) mod p` (always nonzero since `-1/d`
       is a non-square in `GF(p)`).
    3. Compute candidate root `x = u * v^3 * (u * v^7)^((p - 5) / 8) mod p` via `modPow`.
    4. Return `true` iff `v * x^2 ≡ u (mod p)` OR `v * x^2 ≡ -u (mod p)` (since `p ≡ 5 (mod 8)`,
       `u / v` is a square in `GF(p)` iff `v * x^2 ≡ ±u (mod p)`). -/
def isOnCurveNat (n : Nat) : Bool :=
  let yRaw := n % mask255
  let y := yRaw % p
  let y2 := (y * y) % p
  let u := (y2 + p - 1) % p
  let v := (d * y2 + 1) % p
  let v2 := (v * v) % p
  let v3 := (v2 * v) % p
  let v4 := (v2 * v2) % p
  let uv3 := (u * v3) % p
  let uv7 := (uv3 * v4) % p
  let pow := modPow uv7 exp p
  let x := (uv3 * pow) % p
  let vx2 := (v * ((x * x) % p)) % p
  (vx2 == u) || (vx2 == (p - u) % p)

/-- Exact Agave `Pubkey::is_on_curve` on a 32-byte little-endian byte list. -/
def isOnCurveBytes (bs : List UInt8) : Bool :=
  isOnCurveNat (leBytesToNat bs)

/-- Boolean off-curve PDA predicate on a 32-byte little-endian byte list (`!isOnCurveBytes bs`). -/
def isOffCurveBytes (bs : List UInt8) : Bool :=
  !isOnCurveBytes bs

theorem isOffCurveBytes_eq_true_iff (bs : List UInt8) :
    isOffCurveBytes bs = true ↔ isOnCurveBytes bs = false := by
  unfold isOffCurveBytes
  cases isOnCurveBytes bs <;> simp

end LeanSVM.Ed25519

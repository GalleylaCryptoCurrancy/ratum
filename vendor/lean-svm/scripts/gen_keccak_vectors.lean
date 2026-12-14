/-
  Deterministic LeanSVM.Keccak256 test vector generator for LiteSVM parity sweep (lengths 0..=1029).
  Outputs one line per length: `<len> <64-hex-chars>`.
-/
import LeanSVM.Keccak256

private def mkMsg (len : Nat) : List UInt8 :=
  (List.range len).map fun i => UInt8.ofNat ((i * 37 + 13) % 256)

private def hexByte (b : UInt8) : String :=
  let digits := #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']
  String.ofList [digits[b.toNat / 16]!, digits[b.toNat % 16]!]

def main : IO Unit := do
  for len in List.range 1030 do
    let digest := LeanSVM.Keccak256.hash (mkMsg len)
    let hex := String.join (digest.map hexByte)
    IO.println s!"{len} {hex}"

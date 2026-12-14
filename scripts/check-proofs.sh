#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "==> [1/4] Running lake build..."
lake build

echo "==> [2/4] Hygiene check on Ratum/ (0 sorry, admit, partial, unsafe, implemented_by, extern, axiom)..."
if grep -rnE '\b(sorry|admit|partial|unsafe|implemented_by|extern|axiom)\b' Ratum/; then
  echo "FAIL: Found forbidden keyword in Ratum/" >&2
  exit 1
fi
echo "OK: 0 forbidden keywords in Ratum/"

echo "==> [3/4] Running LeanSVM.Verify.Hygiene audit & public-surface check on Ratum.Proofs..."
AXIOM_CHECK_FILE="$(mktemp "${TMPDIR:-/tmp}/ratum_axiom_audit_XXXXXX.lean")"
trap 'rm -f "$AXIOM_CHECK_FILE"' EXIT

cat > "$AXIOM_CHECK_FILE" <<'EOF'
import LeanSVM.Verify.Hygiene
import Ratum.Proofs

open Lean Meta in
#eval show MetaM Unit from do
  LeanSVM.Verify.Hygiene.auditNamespace "Ratum.Proofs."
  let env ← getEnv
  let mut pubThms : Array Name := #[]
  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    if !Lean.isPrivateName n && !n.isInternal && n.toString.startsWith "Ratum.Proofs." then
      if let .thmInfo _ := info then
        pubThms := pubThms.push n
  let expected : List Name := [
    `Ratum.Proofs.entrypoint_only_init_or_withdraw,
    `Ratum.Proofs.withdraw_end_to_end,
    `Ratum.Proofs.honeypot_unwithdrawable,
    `Ratum.Proofs.init_end_to_end,
    `Ratum.Proofs.vault_write_exact_readback,
    `Ratum.Proofs.token_transfer_wire_exact,
    `Ratum.Proofs.pda_seeds_injective
  ]
  let sortedActual := pubThms.toList.mergeSort (fun a b => a.toString < b.toString)
  let sortedExpected := expected.mergeSort (fun a b => a.toString < b.toString)
  if sortedActual != sortedExpected then
    throwError s!"Public theorem surface mismatch!\nExpected: {sortedExpected}\nActual:   {sortedActual}"
  IO.println s!"[Public Surface Audit PASSED] Exactly {sortedActual.length} public theorems in Ratum.Proofs."

#print axioms Ratum.Proofs.entrypoint_only_init_or_withdraw
#print axioms Ratum.Proofs.withdraw_end_to_end
#print axioms Ratum.Proofs.honeypot_unwithdrawable
#print axioms Ratum.Proofs.init_end_to_end
#print axioms Ratum.Proofs.vault_write_exact_readback
#print axioms Ratum.Proofs.token_transfer_wire_exact
#print axioms Ratum.Proofs.pda_seeds_injective
EOF

echo "==> [4/4] Auditing axioms of all 7 irreducible public theorems in Ratum/Proofs.lean..."
AXIOM_OUT="$(lake env lean "$AXIOM_CHECK_FILE" 2>&1)"
echo "$AXIOM_OUT"

python3 - "$AXIOM_OUT" <<'PYEOF'
import re, sys

text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}

if "[Hygiene & Axiom Audit PASSED]" not in text:
    print("FAIL: LeanSVM.Verify.Hygiene.auditNamespace did not report PASSED", file=sys.stderr)
    sys.exit(1)

if "[Public Surface Audit PASSED] Exactly 7 public theorems in Ratum.Proofs." not in text:
    print("FAIL: Public surface audit did not confirm exactly 7 public theorems", file=sys.stderr)
    sys.exit(1)

collapsed = re.sub(r"\n\s+", " ", text)

checked = 0
bad = []
for line in collapsed.splitlines():
    line = line.strip()
    if not line:
        continue
    if "does not depend on any axioms" in line:
        checked += 1
        continue
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
    if m:
        checked += 1
        axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
        for ax in axioms:
            if ax not in allowed:
                bad.append((line, ax))

if checked != 7:
    print(f"FAIL: Expected 7 audited theorems, found {checked}", file=sys.stderr)
    sys.exit(1)

if bad:
    for line, ax in bad:
        print(f"FAIL: Non-standard axiom '{ax}' in: {line}", file=sys.stderr)
    sys.exit(1)

print(f"PASS: Audited all {checked}/7 irreducible public theorems — 0 sorry/admit/unsafe/partial/axiom, 0 unconstrained existentials, strictly standard Lean axioms only.")
PYEOF

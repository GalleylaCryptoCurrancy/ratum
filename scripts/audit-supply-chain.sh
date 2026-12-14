#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "==> [1/4] Checking build/ratum.so SHA-256 & ELF/syscall audit..."
python3 scripts/audit-binary.py

echo "==> [2/4] Auditing @ratum/sdk runtime dependencies (strictly @solana/web3.js only)..."
python3 - <<'PY'
import json, sys
pkg = json.load(open("packages/sdk/package.json"))
deps = sorted(pkg.get("dependencies", {}).keys())
if deps != ["@solana/web3.js"]:
    print(f"FAIL: Unexpected SDK runtime deps: {deps}", file=sys.stderr)
    sys.exit(1)
print(f"OK: @ratum/sdk runtime dependencies = {deps}")
PY

echo "==> [3/4] Auditing @ratum/web runtime dependencies (if apps/web present)..."
if [[ -f apps/web/package.json ]]; then
python3 - <<'PY'
import json, sys
pkg = json.load(open("apps/web/package.json"))
allowed = {"@solana/web3.js", "buffer", "react", "react-dom"}
deps = set(pkg.get("dependencies", {}).keys())
extra = deps - allowed
if extra:
    print(f"FAIL: Unexpected web runtime deps: {sorted(extra)}", file=sys.stderr)
    sys.exit(1)
print(f"OK: @ratum/web runtime dependencies = {sorted(deps)}")
PY
else
  echo "OK: apps/web not present (public core repo); skipping web dependency audit."
fi

echo "==> [4/4] Checking keypair gitignore safety & CSP header (if apps/web present)..."
git check-ignore -q deploy/mainnet-program-keypair.json
git check-ignore -q deploy/devnet-program-keypair.json
if [[ -f apps/web/index.html ]]; then
  grep -q "Content-Security-Policy" apps/web/index.html
  echo "OK: Program keypairs gitignored and CSP meta policy present in apps/web/index.html."
else
  echo "OK: Program keypairs gitignored."
fi

echo "PASS: All supply-chain & operational security checks succeeded."

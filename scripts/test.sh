#!/usr/bin/env bash
# Run the Ratum LiteSVM functional + adversarial security test suite
# against the certified sBPF v3 binary at build/ratum.so.
#
# Extra arguments are forwarded to `cargo test -p ratum-svm-tests`, e.g.:
#   bash scripts/test.sh test_attack_
#   bash scripts/test.sh --test ratum -- --nocapture
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

SO_PATH="${RATUM_SO:-$ROOT/build/ratum.so}"
if [[ ! -f "$SO_PATH" ]]; then
  echo "Error: Ratum program binary not found at $SO_PATH" >&2
  echo "Run \`bash scripts/build.sh\` first to compile build/ratum.so." >&2
  exit 1
fi

export RATUM_SO="$SO_PATH"
exec cargo test -p ratum-svm-tests "$@"

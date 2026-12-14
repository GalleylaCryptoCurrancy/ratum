#!/usr/bin/env bash
# Boot the local Ratum Attack Sandbox against the certified build/ratum.so:
# a pre-funded permanent BountyHoneypot vault (1,000,000 tokens locked until u64::MAX).
#
# Edit tests/svm/tests/attack_sandbox.rs to drop in exploit transactions and re-run.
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
exec cargo test -p ratum-svm-tests --test attack_sandbox -- --nocapture "$@"

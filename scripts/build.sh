#!/usr/bin/env bash
# Build the Ratum Lean library and compile Ratum.entrypoint to certified sBPF v3.
#   build/ratum.so
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
mkdir -p build
lake exe lean-svm build Ratum.Entry Ratum.entrypoint -o build/ratum.so --certify "$@" | tee build/ratum.build.log
[[ $(grep -c "CERTIFIED" build/ratum.build.log) == 3 ]] || {
  echo "build/ratum.build.log: not a certified build (expected 3 CERTIFIED markers)" >&2
  exit 1
}
echo "Certified build succeeded: build/ratum.so"

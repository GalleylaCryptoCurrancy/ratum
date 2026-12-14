#!/usr/bin/env bash
set -euo pipefail

# Verify one or all Ratum bounty directories:
#   1. Validate bounty.json against required fields and schema constraints
#   2. Check all .lean files for 0 sorry, 0 admit, 0 custom axioms, 0 unsafe/extern cheats
#   3. Run `lake build` / `lake env lean` when Lean project files and `lake` are ready
#
# Usage:
#   bash scripts/verify-bounty.sh bounties/001-withdraw-auth-soundness
#   bash scripts/verify-bounty.sh --all [--require-lean]

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REQUIRE_LEAN=0
TARGETS=()

for arg in "$@"; do
  case "$arg" in
    --all)
      for dir in "$REPO_ROOT"/bounties/[0-9][0-9][0-9]-*; do
        [ -d "$dir" ] && TARGETS+=("$dir")
      done
      ;;
    --require-lean)
      REQUIRE_LEAN=1
      ;;
    -h|--help)
      echo "Usage: $0 [--all] [--require-lean] [bounty-dir ...]"
      exit 0
      ;;
    *)
      if [[ "$arg" = /* ]]; then
        TARGETS+=("$arg")
      else
        TARGETS+=("$REPO_ROOT/$arg")
      fi
      ;;
  esac
done

if [ "${#TARGETS[@]}" -eq 0 ]; then
  echo "Error: specify a bounty directory or --all" >&2
  exit 1
fi

if ! command -v node >/dev/null 2>&1; then
  echo "Error: node is required to validate bounty.json and scan Lean files" >&2
  exit 1
fi

FAILED=0

verify_dir() {
  local dir="$1"
  local rel_dir="${dir#"$REPO_ROOT"/}"
  echo "==> Verifying $rel_dir"

  if [ ! -d "$dir" ]; then
    echo "  [FAIL] Directory does not exist: $dir" >&2
    FAILED=1
    return
  fi

  local manifest="$dir/bounty.json"
  if [ ! -f "$manifest" ]; then
    echo "  [FAIL] Missing bounty.json" >&2
    FAILED=1
    return
  fi

  # 1. Validate bounty.json structure and values
  if ! node -e '
    const fs = require("fs");
    const path = require("path");
    const dir = process.argv[1];
    const manifestPath = path.join(dir, "bounty.json");
    const b = JSON.parse(fs.readFileSync(manifestPath, "utf8"));

    const required = [
      "id", "slug", "title", "kind", "status",
      "reward", "summary", "challengeFile", "targetTheorem", "specRef"
    ];
    for (const k of required) {
      if (b[k] === undefined || b[k] === null || b[k] === "") {
        throw new Error(`Missing required field: ${k}`);
      }
    }
    if (!/^[0-9]{3}$/.test(b.id)) throw new Error(`Invalid id: ${b.id}`);
    if (!/^[a-z0-9-]+$/.test(b.slug)) throw new Error(`Invalid slug: ${b.slug}`);

    const expectedDir = `${b.id}-${b.slug}`;
    const actualDir = path.basename(dir);
    if (actualDir !== expectedDir) {
      throw new Error(`Directory name "${actualDir}" does not match "${expectedDir}"`);
    }

    const validKinds = ["proof", "refutation", "proof-or-refutation", "honeypot"];
    if (!validKinds.includes(b.kind)) throw new Error(`Invalid kind: ${b.kind}`);

    const validStatuses = ["open", "claimed", "expired", "cancelled"];
    if (!validStatuses.includes(b.status)) throw new Error(`Invalid status: ${b.status}`);

    if (!b.reward || typeof b.reward !== "object") throw new Error("reward must be an object");
    if (!/^[0-9]+(\.[0-9]+)?$/.test(String(b.reward.amount))) {
      throw new Error(`Invalid reward.amount: ${b.reward.amount}`);
    }
    if (!["USDC", "SOL", "USDT"].includes(b.reward.currency)) {
      throw new Error(`Invalid reward.currency: ${b.reward.currency}`);
    }
    if (!Number.isInteger(b.reward.decimals) || b.reward.decimals < 0 || b.reward.decimals > 9) {
      throw new Error(`Invalid reward.decimals: ${b.reward.decimals}`);
    }

    const challengePath = path.join(dir, b.challengeFile);
    if (!fs.existsSync(challengePath)) {
      throw new Error(`challengeFile not found: ${b.challengeFile}`);
    }
  ' "$dir"; then
    echo "  [FAIL] bounty.json validation failed" >&2
    FAILED=1
    return
  fi
  echo "  [OK] bounty.json valid"

  # 2. Scan all .lean files for sorry, admit, custom axioms, unsafe, extern/implemented_by
  local lean_files=()
  while IFS= read -r -d '' f; do
    lean_files+=("$f")
  done < <(find "$dir" -maxdepth 2 -name '*.lean' -print0 | sort -z)

  if [ "${#lean_files[@]}" -eq 0 ]; then
    echo "  [FAIL] No .lean files found in $rel_dir" >&2
    FAILED=1
    return
  fi

  for lf in "${lean_files[@]}"; do
    local base
    base="$(basename "$lf")"
    if ! node -e '
      const fs = require("fs");
      const src = fs.readFileSync(process.argv[1], "utf8");

      // Strip Lean nested block comments /- ... -/ and line comments -- ...
      let out = "";
      let i = 0;
      let depth = 0;
      let inStr = false;
      while (i < src.length) {
        if (depth === 0 && src[i] === "\"" && (i === 0 || src[i - 1] !== "\\")) {
          inStr = !inStr;
          out += src[i++];
          continue;
        }
        if (!inStr) {
          if (src[i] === "/" && src[i + 1] === "-") {
            depth++;
            i += 2;
            continue;
          }
          if (depth > 0 && src[i] === "-" && src[i + 1] === "/") {
            depth--;
            i += 2;
            continue;
          }
          if (depth === 0 && src[i] === "-" && src[i + 1] === "-") {
            while (i < src.length && src[i] !== "\n") i++;
            continue;
          }
        }
        if (depth === 0) {
          out += src[i];
        } else if (src[i] === "\n") {
          out += "\n";
        }
        i++;
      }

      const checks = [
        { name: "sorry", re: /\bsorry\b/ },
        { name: "admit", re: /\badmit\b/ },
        { name: "custom axiom", re: /(^|\n)\s*(?:private\s+|protected\s+)?axiom\b/ },
        { name: "unsafe", re: /\bunsafe\b/ },
        { name: "implemented_by/extern attribute", re: /@\[[^\]]*\b(?:implemented_by|extern)\b[^\]]*\]/ },
      ];

      const violations = [];
      for (const c of checks) {
        if (c.re.test(out)) violations.push(c.name);
      }
      if (violations.length > 0) {
        console.error(`Forbidden construct(s) found in ${process.argv[1]}: ${violations.join(", ")}`);
        process.exit(1);
      }
    ' "$lf"; then
      echo "  [FAIL] Static Lean check failed on $base" >&2
      FAILED=1
      return
    fi
    echo "  [OK] $base: 0 sorry, 0 admit, 0 custom axioms"
  done

  # 3. Verify Lean compilation when lake and Lean sources are ready
  if command -v lake >/dev/null 2>&1; then
    local lean_ok=1
    for lf in "${lean_files[@]}"; do
      if ! (cd "$REPO_ROOT" && lake env lean "$lf" >/dev/null 2>&1); then
        lean_ok=0
        echo "  [FAIL] lake env lean failed on $(basename "$lf")" >&2
      fi
    done
    if [ "$lean_ok" -eq 1 ]; then
      echo "  [OK] lake env lean typechecked all .lean files"
    else
      FAILED=1
      return
    fi
  else
    if [ "$REQUIRE_LEAN" -eq 1 ]; then
      echo "  [FAIL] lake not found in PATH (--require-lean set)" >&2
      FAILED=1
      return
    fi
    echo "  [SKIP] lake not in PATH; skipped Lean typecheck"
  fi
}

for t in "${TARGETS[@]}"; do
  verify_dir "$t"
done

# Run `lake build` once at repo root if Ratum/ exists and lake is available
if [ -d "$REPO_ROOT/Ratum" ] && command -v lake >/dev/null 2>&1; then
  echo "==> Running lake build"
  if ! (cd "$REPO_ROOT" && lake build); then
    echo "  [FAIL] lake build failed" >&2
    FAILED=1
  else
    echo "  [OK] lake build succeeded"
  fi
else
  if [ "$REQUIRE_LEAN" -eq 1 ]; then
    echo "  [FAIL] Ratum/ or lake not available for lake build (--require-lean set)" >&2
    FAILED=1
  else
    echo "==> [SKIP] lake build (Ratum/ library not yet present or lake unavailable)"
  fi
fi

if [ "$FAILED" -ne 0 ]; then
  echo "Bounty verification FAILED." >&2
  exit 1
fi

echo "All bounty checks PASSED."

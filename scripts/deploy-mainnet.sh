#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SO_PATH="${ROOT_DIR}/build/ratum.so"
LOG_PATH="${ROOT_DIR}/build/ratum.build.log"
DEPLOY_DIR="${ROOT_DIR}/deploy"
KEYPAIR_PATH="${DEPLOY_DIR}/mainnet-program-keypair.json"
RELEASE_JSON="${DEPLOY_DIR}/mainnet-release.json"
RPC_URL="${SOLANA_MAINNET_RPC:-https://api.mainnet-beta.solana.com}"

MODE="dry-run"
CONFIRM_MAINNET="false"
CONFIRM_FREEZE="false"
FREEZE_PROGRAM_ID=""
SIZING_MODE="upgradeable" # upgradeable (2x buffer) | exact-len (--max-len SO_BYTES)
SKIP_CHECKS="false"
PRIORITY_FEE_MICROLAMPORTS=""

usage() {
  cat <<EOF
Usage: $(basename "$0") [OPTIONS]

Production Mainnet deployment, cost calculator, bytecode verifier, and immutability
freezer for Ratum (formally verified Lean 4 -> certified sBPF v3).

Modes (default: --dry-run):
  --dry-run                         Run pre-flight gates and print exact SOL cost table.
                                    NEVER touches mainnet or writes deploy/mainnet-release.json.
  --live --confirm-mainnet          Deploy build/ratum.so to mainnet-beta, verify on-chain
                                    bytecode SHA-256, and write deploy/mainnet-release.json.
  --freeze-immutable <PROGRAM_ID> --confirm-freeze
                                    Verify on-chain mainnet-beta bytecode matches build/ratum.so
                                    byte-for-byte, then permanently revoke upgrade authority
                                    (--final, IRREVERSIBLE).

Options:
  --upgradeable                     Allocate 2x ProgramData buffer (--max-len 2*SO_BYTES) [default]
  --exact-len                       Allocate minimal ProgramData (--max-len SO_BYTES)
  --skip-checks                     Skip check-proofs.sh and test.sh (ONLY allowed with --dry-run)
  --rpc <URL>                       Override mainnet RPC URL (default: \$SOLANA_MAINNET_RPC or
                                    https://api.mainnet-beta.solana.com)
  --priority-fee <MICROLAMPORTS>    Optional --with-compute-unit-price for --live deploy
  -h, --help                        Show this help message

Examples:
  $(basename "$0") --dry-run
  $(basename "$0") --live --confirm-mainnet --exact-len
  $(basename "$0") --live --confirm-mainnet --upgradeable
  $(basename "$0") --freeze-immutable <PROGRAM_ID> --confirm-freeze
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run)
      MODE="dry-run"
      shift
      ;;
    --live)
      MODE="live"
      shift
      ;;
    --confirm-mainnet)
      CONFIRM_MAINNET="true"
      shift
      ;;
    --freeze-immutable)
      if [[ $# -lt 2 || "$2" == --* ]]; then
        echo "ERROR: --freeze-immutable requires <PROGRAM_ID>." >&2
        exit 1
      fi
      MODE="freeze"
      FREEZE_PROGRAM_ID="$2"
      shift 2
      ;;
    --confirm-freeze)
      CONFIRM_FREEZE="true"
      shift
      ;;
    --upgradeable)
      SIZING_MODE="upgradeable"
      shift
      ;;
    --exact-len)
      SIZING_MODE="exact-len"
      shift
      ;;
    --skip-checks)
      SKIP_CHECKS="true"
      shift
      ;;
    --rpc)
      if [[ $# -lt 2 ]]; then
        echo "ERROR: --rpc requires a URL." >&2
        exit 1
      fi
      RPC_URL="$2"
      shift 2
      ;;
    --priority-fee)
      if [[ $# -lt 2 ]]; then
        echo "ERROR: --priority-fee requires a numeric microlamports value." >&2
        exit 1
      fi
      PRIORITY_FEE_MICROLAMPORTS="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument: $1" >&2
      echo "Run '$(basename "$0") --help' for usage." >&2
      exit 1
      ;;
  esac
done

# ------------------------------------------------------------------------------
# Safety Rails: Enforce explicit confirmation flags
# ------------------------------------------------------------------------------
if [[ "${MODE}" == "live" ]]; then
  if [[ "${CONFIRM_MAINNET}" != "true" ]]; then
    echo "ERROR: Refusing to deploy to mainnet-beta without explicit '--confirm-mainnet'." >&2
    echo "  Run: $0 --live --confirm-mainnet [--upgradeable | --exact-len]" >&2
    exit 1
  fi
  if [[ "${SKIP_CHECKS}" == "true" ]]; then
    echo "ERROR: --skip-checks is forbidden in --live mode. All pre-flight gates must pass." >&2
    exit 1
  fi
fi

if [[ "${MODE}" == "freeze" ]]; then
  if [[ "${CONFIRM_FREEZE}" != "true" ]]; then
    echo "ERROR: Refusing to permanently freeze ${FREEZE_PROGRAM_ID} without explicit '--confirm-freeze'." >&2
    echo "  WARNING: Setting upgrade authority to --final is IRREVERSIBLE." >&2
    echo "  Run: $0 --freeze-immutable ${FREEZE_PROGRAM_ID} --confirm-freeze" >&2
    exit 1
  fi
  if [[ "${SKIP_CHECKS}" == "true" ]]; then
    echo "ERROR: --skip-checks is forbidden in --freeze-immutable mode." >&2
    exit 1
  fi
fi

# ------------------------------------------------------------------------------
# Tooling Checks
# ------------------------------------------------------------------------------
for cmd in solana solana-keygen python3; do
  if ! command -v "${cmd}" >/dev/null 2>&1; then
    echo "ERROR: Required command '${cmd}' not found in PATH." >&2
    exit 1
  fi
done

sha256_file() {
  local target="$1"
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "${target}" | awk '{print $1}'
  else
    sha256sum "${target}" | awk '{print $1}'
  fi
}

rent_lamports() {
  local bytes="$1"
  local out
  out="$(solana rent --lamports "${bytes}" 2>&1)"
  python3 -c '
import re, sys
m = re.search(r"(\d+)\s+lamports", sys.argv[1])
if not m:
    print(f"ERROR: Could not parse solana rent output: {sys.argv[1]!r}", file=sys.stderr)
    sys.exit(1)
print(m.group(1))
' "${out}"
}

verify_onchain_bytecode() {
  local program_id="$1"
  local expected_bytes="$2"
  local expected_sha="$3"
  local tmp_dump
  tmp_dump="$(mktemp "${TMPDIR:-/tmp}/ratum_mainnet_dump_XXXXXX.so")"
  trap 'rm -f "${tmp_dump}"' RETURN

  echo "==> Verifying on-chain mainnet-beta bytecode for ${program_id}..."
  solana program dump --url "${RPC_URL}" "${program_id}" "${tmp_dump}"

  python3 - "${tmp_dump}" "${expected_bytes}" "${expected_sha}" <<'PYEOF'
import hashlib, os, sys

dump_path = sys.argv[1]
so_bytes = int(sys.argv[2])
expected_sha = sys.argv[3].lower()

with open(dump_path, "rb") as f:
    raw = f.read()

if len(raw) < so_bytes:
    print(f"ERROR: Dumped program is smaller than build/ratum.so ({len(raw)} < {so_bytes} bytes).", file=sys.stderr)
    sys.exit(1)

prefix = raw[:so_bytes]
trailing = raw[so_bytes:]
actual_sha = hashlib.sha256(prefix).hexdigest().lower()

if actual_sha != expected_sha:
    print("ERROR: On-chain bytecode SHA-256 MISMATCH!", file=sys.stderr)
    print(f"  Expected ({so_bytes} B): {expected_sha}", file=sys.stderr)
    print(f"  On-chain ({so_bytes} B): {actual_sha}", file=sys.stderr)
    sys.exit(1)

if any(b != 0 for b in trailing):
    print(f"ERROR: Non-zero trailing bytes found after offset {so_bytes} in on-chain ProgramData ({len(trailing)} trailing bytes).", file=sys.stderr)
    sys.exit(1)

print(f"  PASS: First {so_bytes} bytes of on-chain bytecode match build/ratum.so SHA-256 ({actual_sha}).")
if trailing:
    print(f"  PASS: {len(trailing)} trailing buffer bytes are all 0x00.")
PYEOF
}

# ------------------------------------------------------------------------------
# Banner
# ------------------------------------------------------------------------------
echo "================================================================================"
echo "  Ratum Mainnet Deployment & Cost Engineer"
echo "  Mode         : ${MODE}"
if [[ "${MODE}" != "freeze" ]]; then
  echo "  Sizing       : ${SIZING_MODE}"
fi
echo "  Network      : mainnet-beta (${RPC_URL})"
echo "  Solana CLI   : $(solana --version)"
echo "================================================================================"

# ------------------------------------------------------------------------------
# Pre-flight Gate 1: Artifact & 3/3 CERTIFIED build log
# ------------------------------------------------------------------------------
echo ""
echo "==> [Gate 1/3] Checking build/ratum.so and 3/3 CERTIFIED markers..."
if [[ ! -f "${SO_PATH}" ]]; then
  echo "ERROR: ${SO_PATH} not found. Run ./scripts/build.sh first." >&2
  exit 1
fi
if [[ ! -f "${LOG_PATH}" ]]; then
  echo "ERROR: ${LOG_PATH} not found. Run ./scripts/build.sh first." >&2
  exit 1
fi

CERT_COUNT="$(grep -c "CERTIFIED" "${LOG_PATH}" || true)"
if [[ "${CERT_COUNT}" -lt 3 ]]; then
  echo "ERROR: Expected 3/3 CERTIFIED markers in ${LOG_PATH}, found ${CERT_COUNT}." >&2
  exit 1
fi

SO_BYTES="$(wc -c < "${SO_PATH}" | tr -d ' ')"
SO_SHA256="$(sha256_file "${SO_PATH}")"

echo "  Artifact     : ${SO_PATH} (${SO_BYTES} bytes)"
echo "  SHA-256      : ${SO_SHA256}"
echo "  Certified    : PASS (${CERT_COUNT}/3 CERTIFIED markers in build/ratum.build.log)"

# ------------------------------------------------------------------------------
# Pre-flight Gates 2 & 3: Formal Proofs & LiteSVM Test Suite
# ------------------------------------------------------------------------------
if [[ "${SKIP_CHECKS}" == "true" ]]; then
  echo ""
  echo "==> [Gate 2/3] SKIPPED (--skip-checks in --dry-run mode): ./scripts/check-proofs.sh"
  echo "==> [Gate 3/3] SKIPPED (--skip-checks in --dry-run mode): ./scripts/test.sh"
else
  echo ""
  echo "==> [Gate 2/3] Running formal proof & axiom audit (./scripts/check-proofs.sh)..."
  "${ROOT_DIR}/scripts/check-proofs.sh"

  echo ""
  echo "==> [Gate 3/3] Running LiteSVM test suite (./scripts/test.sh)..."
  "${ROOT_DIR}/scripts/test.sh"
fi

# ------------------------------------------------------------------------------
# Freeze-Immutable Mode
# ------------------------------------------------------------------------------
if [[ "${MODE}" == "freeze" ]]; then
  echo ""
  verify_onchain_bytecode "${FREEZE_PROGRAM_ID}" "${SO_BYTES}" "${SO_SHA256}"

  echo ""
  echo "==> Freezing program ${FREEZE_PROGRAM_ID} on mainnet-beta (--final, IRREVERSIBLE)..."
  solana program set-upgrade-authority "${FREEZE_PROGRAM_ID}" \
    --url "${RPC_URL}" \
    --final

  FROZEN_AT="$(date -u +"%Y-%m-%dT%H:%M:%SZ")"
  EXPLORER_URL="https://explorer.solana.com/address/${FREEZE_PROGRAM_ID}"

  mkdir -p "${DEPLOY_DIR}"
  python3 - "${RELEASE_JSON}" "${FREEZE_PROGRAM_ID}" "${SO_BYTES}" "${SO_SHA256}" "${FROZEN_AT}" "${EXPLORER_URL}" <<'PYEOF'
import json, os, sys

path, program_id, so_bytes, so_sha256, frozen_at, explorer_url = sys.argv[1:7]

if os.path.exists(path):
    with open(path, "r", encoding="utf-8") as f:
        release = json.load(f)
else:
    release = {}

release.update({
    "programId": program_id,
    "network": "mainnet-beta",
    "soBytes": int(so_bytes),
    "soSha256": so_sha256,
    "certified": True,
    "theoremsAudited": 10,
    "immutable": True,
    "deployedAt": release.get("deployedAt", frozen_at),
    "frozenAt": frozen_at,
    "explorerUrl": explorer_url,
})

with open(path, "w", encoding="utf-8") as f:
    json.dump(release, f, indent=2)
    f.write("\n")
PYEOF

  echo ""
  echo "==> Program ${FREEZE_PROGRAM_ID} is now PERMANENTLY IMMUTABLE on mainnet-beta."
  echo "  Updated      : ${RELEASE_JSON}"
  echo "  Explorer URL : ${EXPLORER_URL}"
  exit 0
fi

# ------------------------------------------------------------------------------
# Exact Dynamic Cost Calculator (via `solana rent --lamports`)
# ------------------------------------------------------------------------------
PROGRAM_ACCOUNT_BYTES=36
PROGRAM_DATA_EXACT_BYTES=$((45 + SO_BYTES))
PROGRAM_DATA_UPGRADEABLE_BYTES=$((45 + 2 * SO_BYTES))
VAULT_PDA_BYTES=81
SPL_TOKEN_ACCOUNT_BYTES=165

RENT_PROGRAM_LAMPORTS="$(rent_lamports "${PROGRAM_ACCOUNT_BYTES}")"
RENT_PD_EXACT_LAMPORTS="$(rent_lamports "${PROGRAM_DATA_EXACT_BYTES}")"
RENT_PD_UPGRADEABLE_LAMPORTS="$(rent_lamports "${PROGRAM_DATA_UPGRADEABLE_BYTES}")"
RENT_VAULT_PDA_LAMPORTS="$(rent_lamports "${VAULT_PDA_BYTES}")"
RENT_SPL_TOKEN_LAMPORTS="$(rent_lamports "${SPL_TOKEN_ACCOUNT_BYTES}")"

echo ""
COST_SUMMARY="$(python3 - \
  "${SO_BYTES}" \
  "${RENT_PROGRAM_LAMPORTS}" \
  "${RENT_PD_EXACT_LAMPORTS}" \
  "${RENT_PD_UPGRADEABLE_LAMPORTS}" \
  "${RENT_VAULT_PDA_LAMPORTS}" \
  "${RENT_SPL_TOKEN_LAMPORTS}" \
  "${SIZING_MODE}" <<'PYEOF'
import math, sys

so_bytes = int(sys.argv[1])
rent_prog = int(sys.argv[2])
rent_pd_exact = int(sys.argv[3])
rent_pd_upgr = int(sys.argv[4])
rent_vault_pda = int(sys.argv[5])
rent_spl_token = int(sys.argv[6])
sizing_mode = sys.argv[7]

LAMPORTS_PER_SOL = 1_000_000_000
BASE_FEE_LAMPORTS = 5_000                  # 0.000005 SOL per signature
PRIORITY_BUFFER_LAMPORTS = 1_000_000       # 0.001 SOL priority fee buffer

write_chunks = math.ceil(so_bytes / 900)
base_fees = write_chunks * BASE_FEE_LAMPORTS
tx_fees_total = base_fees + PRIORITY_BUFFER_LAMPORTS

total_exact = rent_prog + rent_pd_exact + tx_fees_total
total_upgr = rent_prog + rent_pd_upgr + tx_fees_total
per_user_total = rent_vault_pda + rent_spl_token

# During deploy, a temporary buffer account (~37 + SO_BYTES) holds the upload
# until finalized, then its rent is refunded to the payer.
selected_total = total_exact if sizing_mode == "exact-len" else total_upgr
peak_balance_recommended = selected_total + rent_pd_exact

def sol(lamports: int) -> str:
    return f"{lamports / LAMPORTS_PER_SOL:.9f} SOL"

line = "+" + "-" * 52 + "+" + "-" * 11 + "+" + "-" * 19 + "+"
print("==> Exact Mainnet Cost Breakdown (dynamic via `solana rent`)")
print(line)
print(f"| {'Cost Component':<50} | {'Size':>9} | {'Cost (SOL)':>17} |")
print(line)
print(f"| {'Program account (Upgradeable Loader)':<50} | {'36 B':>9} | {sol(rent_prog):>17} |")
print(f"| {'ProgramData — exact-len (45 + SO_BYTES)':<50} | {f'{45 + so_bytes:,} B':>9} | {sol(rent_pd_exact):>17} |")
print(f"| {'ProgramData — upgradeable 2x (45 + 2*SO_BYTES)':<50} | {f'{45 + 2 * so_bytes:,} B':>9} | {sol(rent_pd_upgr):>17} |")
print(f"| {f'Write tx base fees ({write_chunks} chunks x 0.000005 SOL)':<50} | {'-':>9} | {sol(base_fees):>17} |")
print(f"| {'Priority fee buffer':<50} | {'-':>9} | {sol(PRIORITY_BUFFER_LAMPORTS):>17} |")
print(line)
print(f"| {'TOTAL Deploy (exact-len, --max-len ' + str(so_bytes) + ')':<50} | {'-':>9} | {sol(total_exact):>17} |")
print(f"| {'TOTAL Deploy (upgradeable 2x buffer)':<50} | {'-':>9} | {sol(total_upgr):>17} |")
print(line)
print(f"| {'Per-user Vault PDA account':<50} | {'81 B':>9} | {sol(rent_vault_pda):>17} |")
print(f"| {'Per-user SPL Token account':<50} | {'165 B':>9} | {sol(rent_spl_token):>17} |")
print(f"| {'TOTAL Per-user Vault Creation':<50} | {'246 B':>9} | {sol(per_user_total):>17} |")
print(line)
print(f"  Note: Peak wallet balance during upload (incl. refundable temp buffer) for")
print(f"        --{sizing_mode}: ~{peak_balance_recommended / LAMPORTS_PER_SOL:.6f} SOL")
print(f"REQUIRED_LAMPORTS={peak_balance_recommended}")
PYEOF
)"

echo "${COST_SUMMARY}" | grep -v '^REQUIRED_LAMPORTS='
REQUIRED_LAMPORTS="$(echo "${COST_SUMMARY}" | awk -F= '/^REQUIRED_LAMPORTS=/{print $2}')"

# ------------------------------------------------------------------------------
# Dry-Run Exit (NEVER touches mainnet)
# ------------------------------------------------------------------------------
if [[ "${MODE}" == "dry-run" ]]; then
  echo ""
  echo "==> Dry-run summary (NO mainnet RPC calls or transactions were made)"
  if [[ -f "${KEYPAIR_PATH}" ]]; then
    echo "  Program Keypair : ${KEYPAIR_PATH} ($(solana-keygen pubkey "${KEYPAIR_PATH}"))"
  else
    echo "  Program Keypair : ${KEYPAIR_PATH} (not yet generated; created on --live)"
  fi
  echo "  Release File    : ${RELEASE_JSON} (untouched in --dry-run)"
  echo "  Next Step       : To deploy live, run:"
  echo "                    $0 --live --confirm-mainnet --exact-len"
  echo "                    (or --upgradeable for 2x ProgramData buffer)"
  exit 0
fi

# ------------------------------------------------------------------------------
# Live Mainnet Deployment
# ------------------------------------------------------------------------------
echo ""
echo "==> Checking mainnet-beta wallet & RPC connectivity..."
WALLET_ADDR="$(solana address)"
WALLET_BAL_OUT="$(solana balance --lamports --url "${RPC_URL}")"
WALLET_LAMPORTS="$(python3 -c '
import re, sys
m = re.search(r"(\d+)\s+lamports", sys.argv[1])
print(m.group(1) if m else "0")
' "${WALLET_BAL_OUT}")"

echo "  Payer Wallet : ${WALLET_ADDR}"
echo "  Mainnet Bal  : ${WALLET_BAL_OUT}"

if [[ "${WALLET_LAMPORTS}" -lt "${REQUIRED_LAMPORTS}" ]]; then
  echo "ERROR: Insufficient mainnet SOL balance (${WALLET_LAMPORTS} lamports < ${REQUIRED_LAMPORTS} lamports required incl. refundable buffer)." >&2
  exit 1
fi

mkdir -p "${DEPLOY_DIR}"
if [[ ! -f "${KEYPAIR_PATH}" ]]; then
  echo "  Generating persistent mainnet program keypair at ${KEYPAIR_PATH}..."
  solana-keygen new --no-bip39-passphrase --silent --outfile "${KEYPAIR_PATH}"
fi

PROGRAM_ID="$(solana-keygen pubkey "${KEYPAIR_PATH}")"
if [[ "${SIZING_MODE}" == "exact-len" ]]; then
  MAX_LEN="${SO_BYTES}"
else
  MAX_LEN=$((2 * SO_BYTES))
fi

DEPLOY_ARGS=(
  --url "${RPC_URL}"
  --program-id "${KEYPAIR_PATH}"
  --max-len "${MAX_LEN}"
  --output json
)
if [[ -n "${PRIORITY_FEE_MICROLAMPORTS}" ]]; then
  DEPLOY_ARGS+=(--with-compute-unit-price "${PRIORITY_FEE_MICROLAMPORTS}")
fi

echo ""
echo "==> Deploying build/ratum.so to Solana mainnet-beta..."
echo "  Program ID   : ${PROGRAM_ID}"
echo "  Sizing Mode  : ${SIZING_MODE} (--max-len ${MAX_LEN})"

DEPLOY_OUT="$(solana program deploy "${DEPLOY_ARGS[@]}" "${SO_PATH}")"
echo "${DEPLOY_OUT}"

DEPLOYED_PROGRAM_ID="$(python3 -c '
import json, sys
raw = sys.stdin.read()
start = raw.find("{")
if start == -1:
    sys.exit(0)
data = json.loads(raw[start:])
print(data.get("programId", ""))
' <<< "${DEPLOY_OUT}" 2>/dev/null || true)"

if [[ -n "${DEPLOYED_PROGRAM_ID}" ]]; then
  PROGRAM_ID="${DEPLOYED_PROGRAM_ID}"
fi

# ------------------------------------------------------------------------------
# Post-Deploy On-Chain Bytecode Verification
# ------------------------------------------------------------------------------
echo ""
verify_onchain_bytecode "${PROGRAM_ID}" "${SO_BYTES}" "${SO_SHA256}"

# ------------------------------------------------------------------------------
# Write Release Record
# ------------------------------------------------------------------------------
DEPLOYED_AT="$(date -u +"%Y-%m-%dT%H:%M:%SZ")"
EXPLORER_URL="https://explorer.solana.com/address/${PROGRAM_ID}"

python3 - "${RELEASE_JSON}" "${PROGRAM_ID}" "${SO_BYTES}" "${SO_SHA256}" "${DEPLOYED_AT}" "${EXPLORER_URL}" <<'PYEOF'
import json, sys

path, program_id, so_bytes, so_sha256, deployed_at, explorer_url = sys.argv[1:7]

release = {
    "programId": program_id,
    "network": "mainnet-beta",
    "soBytes": int(so_bytes),
    "soSha256": so_sha256,
    "certified": True,
    "theoremsAudited": 10,
    "immutable": False,
    "deployedAt": deployed_at,
    "explorerUrl": explorer_url,
}

with open(path, "w", encoding="utf-8") as f:
    json.dump(release, f, indent=2)
    f.write("\n")
PYEOF

echo ""
echo "==> Mainnet deployment complete and bytecode verified!"
echo "  Release File : ${RELEASE_JSON}"
echo "  Program ID   : ${PROGRAM_ID}"
echo "  Explorer URL : ${EXPLORER_URL}"
echo "  Immutable    : false (to freeze permanently, run:"
echo "                 $0 --freeze-immutable ${PROGRAM_ID} --confirm-freeze)"

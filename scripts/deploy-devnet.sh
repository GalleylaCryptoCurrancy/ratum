#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SO_PATH="${ROOT_DIR}/build/ratum.so"
LOG_PATH="${ROOT_DIR}/build/ratum.build.log"
DEPLOY_DIR="${ROOT_DIR}/deploy"
KEYPAIR_PATH="${DEPLOY_DIR}/devnet-program-keypair.json"
RELEASE_JSON="${DEPLOY_DIR}/devnet-release.json"
RPC_URL="${SOLANA_DEVNET_RPC:-https://api.devnet.solana.com}"

MODE="dry-run"
for arg in "$@"; do
  case "$arg" in
    --dry-run)
      MODE="dry-run"
      ;;
    --live)
      MODE="live"
      ;;
    -h|--help)
      echo "Usage: $0 [--dry-run | --live]"
      echo "  --dry-run  (default) Verify artifact, certification, and RPC/wallet without deploying"
      echo "  --live     Deploy build/ratum.so to Solana Devnet using deploy/devnet-program-keypair.json"
      exit 0
      ;;
    *)
      echo "Unknown argument: $arg" >&2
      echo "Usage: $0 [--dry-run | --live]" >&2
      exit 1
      ;;
  esac
done

echo "==> Ratum Devnet Deployment (${MODE})"

# 1. Verify build/ratum.so exists
if [[ ! -f "${SO_PATH}" ]]; then
  echo "ERROR: ${SO_PATH} not found. Run scripts/build.sh first." >&2
  exit 1
fi

# 2. Verify build/ratum.build.log has 3 CERTIFIED markers
if [[ ! -f "${LOG_PATH}" ]]; then
  echo "ERROR: ${LOG_PATH} not found. Run scripts/build.sh first." >&2
  exit 1
fi

CERT_COUNT="$(grep -c "CERTIFIED" "${LOG_PATH}" || true)"
if [[ "${CERT_COUNT}" -lt 3 ]]; then
  echo "ERROR: Expected at least 3 CERTIFIED markers in ${LOG_PATH}, found ${CERT_COUNT}." >&2
  exit 1
fi

SO_BYTES="$(wc -c < "${SO_PATH}" | tr -d ' ')"
if command -v shasum >/dev/null 2>&1; then
  SO_SHA256="$(shasum -a 256 "${SO_PATH}" | awk '{print $1}')"
else
  SO_SHA256="$(sha256sum "${SO_PATH}" | awk '{print $1}')"
fi

echo "  Artifact     : ${SO_PATH} (${SO_BYTES} bytes)"
echo "  SHA-256      : ${SO_SHA256}"
echo "  Certified    : true (${CERT_COUNT} CERTIFIED markers in build/ratum.build.log)"

# 3. Check solana CLI, Devnet RPC, and wallet balance
if ! command -v solana >/dev/null 2>&1; then
  echo "ERROR: solana CLI not found in PATH." >&2
  exit 1
fi

SOLANA_VER="$(solana --version)"
echo "  Solana CLI   : ${SOLANA_VER}"
echo "  Devnet RPC   : ${RPC_URL}"

WALLET_ADDR="$(solana address 2>/dev/null || echo 'unknown')"
WALLET_BAL="$(solana balance --url "${RPC_URL}" 2>&1 || true)"
echo "  Payer Wallet : ${WALLET_ADDR}"
echo "  Devnet Bal   : ${WALLET_BAL}"

# Check RPC reachability
SOLANA_SLOT="$(solana slot --url "${RPC_URL}" 2>&1 || true)"
echo "  Devnet Slot  : ${SOLANA_SLOT}"

mkdir -p "${DEPLOY_DIR}"

# Ensure persistent program keypair exists (gitignored via deploy/*-keypair.json)
if [[ ! -f "${KEYPAIR_PATH}" ]]; then
  echo "  Generating persistent devnet program keypair at ${KEYPAIR_PATH}..."
  solana-keygen new --no-bip39-passphrase --silent --outfile "${KEYPAIR_PATH}"
fi

PROGRAM_ID="$(solana-keygen pubkey "${KEYPAIR_PATH}")"
EXPLORER_URL="https://explorer.solana.com/address/${PROGRAM_ID}?cluster=devnet"
DEPLOYED_AT="$(date -u +"%Y-%m-%dT%H:%M:%SZ")"

if [[ "${MODE}" == "live" ]]; then
  echo "==> Deploying build/ratum.so to Solana Devnet..."
  echo "  Program ID   : ${PROGRAM_ID}"

  DEPLOY_OUT=""
  if DEPLOY_OUT="$(solana program deploy --url "${RPC_URL}" --program-id "${KEYPAIR_PATH}" "${SO_PATH}" --output json 2>&1)"; then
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
      EXPLORER_URL="https://explorer.solana.com/address/${PROGRAM_ID}?cluster=devnet"
    fi
    STATUS="deployed"
  else
    echo "ERROR: Live Devnet deployment failed:" >&2
    echo "${DEPLOY_OUT}" >&2
    exit 1
  fi
else
  STATUS="dry-run"
  echo "==> Dry-run complete (no transaction broadcast)."
fi

python3 - <<EOF
import json

release = {
    "status": "${STATUS}",
    "programId": "${PROGRAM_ID}",
    "network": "devnet",
    "rpcUrl": "${RPC_URL}",
    "soBytes": int("${SO_BYTES}"),
    "soSha256": "${SO_SHA256}",
    "certified": True,
    "deployedAt": "${DEPLOYED_AT}",
    "explorerUrl": "${EXPLORER_URL}",
}

with open("${RELEASE_JSON}", "w", encoding="utf-8") as f:
    json.dump(release, f, indent=2)
    f.write("\n")
EOF

echo "==> Wrote ${RELEASE_JSON}"
echo "  Program ID   : ${PROGRAM_ID}"
echo "  Status       : ${STATUS}"
echo "  Explorer URL : ${EXPLORER_URL}"

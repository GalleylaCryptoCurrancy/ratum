#!/usr/bin/env sh
# Ratum CLI Installer — formally verified SPL Token vaults on Solana
# Usage:
#   curl -fsSL https://ratum.xyz/install.sh | sh
#   curl -fsSL https://raw.githubusercontent.com/JoeStrangeQ/ratum/main/scripts/install.sh | sh
set -eu

REPO_RAW="${RATUM_RAW_BASE:-https://raw.githubusercontent.com/JoeStrangeQ/ratum/main}"
INSTALL_DIR="${RATUM_HOME:-$HOME/.ratum}"
BIN_DIR="${RATUM_BIN_DIR:-$HOME/.local/bin}"

say() {
  printf '%s\n' "$*"
}

fail() {
  printf 'error: %s\n' "$*" >&2
  exit 1
}

command -v curl >/dev/null 2>&1 || fail "curl is required"
command -v node >/dev/null 2>&1 || fail "Node.js (>= 18) is required — https://nodejs.org"
command -v npm  >/dev/null 2>&1 || fail "npm is required"

NODE_MAJOR="$(node -p 'process.versions.node.split(".")[0]')"
if [ "$NODE_MAJOR" -lt 18 ]; then
  fail "Node.js >= 18 is required (found v$(node -v))"
fi

say "==> Installing Ratum CLI into ${INSTALL_DIR}..."
mkdir -p "${INSTALL_DIR}/bin" "${BIN_DIR}"

curl -fsSL "${REPO_RAW}/packages/cli/package.json" -o "${INSTALL_DIR}/package.json"
curl -fsSL "${REPO_RAW}/packages/cli/bin/ratum.mjs" -o "${INSTALL_DIR}/bin/ratum.mjs"
chmod +x "${INSTALL_DIR}/bin/ratum.mjs"

say "==> Installing runtime dependency (@solana/web3.js)..."
(cd "${INSTALL_DIR}" && npm install --omit=dev --no-audit --no-fund --silent)

cat > "${BIN_DIR}/ratum" <<EOF
#!/usr/bin/env sh
exec node "${INSTALL_DIR}/bin/ratum.mjs" "\$@"
EOF
chmod +x "${BIN_DIR}/ratum"

say ""
say "Ratum CLI installed: ${BIN_DIR}/ratum"
case ":${PATH}:" in
  *":${BIN_DIR}:"*) ;;
  *)
    say ""
    say "Add ${BIN_DIR} to your PATH:"
    say "  export PATH=\"${BIN_DIR}:\$PATH\""
    ;;
esac

say ""
say "Quickstart (Mainnet immutable program: raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe):"
say "  ratum verify --json                  # verify live on-chain SHA-256 & immutability"
say "  ratum digest --json                  # full protocol spec, proofs & error codes"
say "  ratum init --mint <MINT> --json      # create a vault in 1 atomic tx"
say "  ratum list --authority <PUBKEY>      # list vaults & live SPL balances"

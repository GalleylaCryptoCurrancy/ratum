#!/usr/bin/env node
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import {
  Connection,
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  TransactionInstruction,
  sendAndConfirmTransaction,
} from "@solana/web3.js";

// ---------------------------------------------------------------------------
// Constants & Protocol Spec (v0.2)
// ---------------------------------------------------------------------------

const CLI_VERSION = "0.2.0";
const DEFAULT_RPC_URL =
  process.env.RATUM_RPC_URL ??
  process.env.SOLANA_RPC_URL ??
  "https://api.mainnet-beta.solana.com";
const DEFAULT_PROGRAM_ID =
  process.env.RATUM_PROGRAM_ID ??
  "raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe";

const SPL_TOKEN_PROGRAM_ID = new PublicKey(
  "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
);
const ASSOCIATED_TOKEN_PROGRAM_ID = new PublicKey(
  "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"
);
const BPF_LOADER_UPGRADEABLE_ID = new PublicKey(
  "BPFLoaderUpgradeab1e11111111111111111111111"
);
const SYSTEM_PROGRAM_ID = SystemProgram.programId;

const EXPECTED_ELF_SIZE = 9880;
const EXPECTED_ELF_SHA256 =
  "52063ab9e9f1ffcdba172453d20193ca8aa9329f1ac941c3a1529a2f75f08b81";
const PROGRAMDATA_HEADER_SIZE = 45;

const VAULT_SEED = Buffer.from("vault", "utf8");
const VAULT_SIZE = 81;
const SPL_TOKEN_ACCOUNT_SIZE = 165;
const U64_MAX = 0xffff_ffff_ffff_ffffn;

const VAULT_DISC_BYTES = Buffer.from("RATUM002", "utf8");
const VAULT_DISC_BASE58 = "EkykNW7GXsF";
const INIT_DISC_BYTES = Buffer.from("VLTINIT2", "utf8");
const WITHDRAW_DISC_BYTES = Buffer.from("WITHDRW2", "utf8");

const SPL_TOKEN_TRANSFER_TAG = 3;
const SPL_TOKEN_INITIALIZE_ACCOUNT3_TAG = 18;
const ATA_CREATE_IDEMPOTENT_TAG = 1;

const MAX_MULTIPLE_ACCOUNTS = 100;

const PROTOCOL_DIGEST = {
  name: "Ratum",
  version: "0.2.0",
  tagline: "Audits are opinions. Proofs are physics.",
  summary:
    "Minimal, formally verified SPL Token vault written in Lean 4 and compiled directly to certified Solana sBPF v3 (9,880 B) via lean-svm.",
  repository: "https://github.com/JoeStrangeQ/ratum",
  mainnetProgramId: "raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe",
  devnetProgramId: "A4Upp78sJ5fncc2iAst677aw1Ct7dvMxHq3hNTHczbGA",
  defaultRpc: "https://api.mainnet-beta.solana.com",
  binary: {
    sizeBytes: EXPECTED_ELF_SIZE,
    instructionCount: 1143,
    target: "Solana sBPF v3",
    sha256: EXPECTED_ELF_SHA256,
    certification: "3/3 CERTIFIED",
    heapAllocations: 0,
    writableGlobals: 0,
    unverifiedPeepholeRewrites: 0,
    syscalls: [
      { name: "sol_create_program_address", callSites: 1 },
      { name: "sol_try_find_program_address", callSites: 1 },
      { name: "sol_get_clock_sysvar", callSites: 1 },
      { name: "sol_get_rent_sysvar", callSites: 1 },
      { name: "sol_invoke_signed_c", callSites: 1 },
      { name: "sol_log_", callSites: 10 },
    ],
  },
  verification: {
    leanTheorems: 7,
    sorryCount: 0,
    admitCount: 0,
    hygieneAudit: "PASSED",
    axioms: ["propext", "Classical.choice", "Quot.sound"],
    fuzzCases: 10000,
    fuzzAttacksBlocked: 1826,
    fuzzStolen: 0,
    redTeamVectors: 7,
    redTeamPassed: 7,
    redTeamStolen: 0,
    liteSvmTests: 26,
    devnetE2eChecks: 12,
  },
  theorems: [
    {
      name: "entrypoint_only_init_or_withdraw",
      statement:
        "Entrypoint only reaches handleInit or handleWithdraw; all other discriminators fail.",
    },
    {
      name: "withdraw_end_to_end",
      statement:
        "Authority signer & pubkey match, timelock satisfied, 0 < amount <= bal with exact conservation, dest != src, SPL Token pinned, canonical PDA, and Token.transfer CPI.",
    },
    {
      name: "honeypot_unwithdrawable",
      statement:
        "unlock_slot = u64::MAX rejects for every currentSlot < u64::MAX.",
    },
    {
      name: "init_end_to_end",
      statement:
        "Authority signed, SPL Token & System program IDs pinned, vaultPda strictly uninitialized, zero delegate & zero close-authority backdoors, canonical PDA, 81 B CreateAccount, and Vault.write.",
    },
    {
      name: "vault_write_exact_readback",
      statement:
        "Byte-exact readback of all 5 fields at offsets 0, 8, 40, 72, 80 with exact memory frame isolation outside [d, d + 81).",
    },
    {
      name: "token_transfer_wire_exact",
      statement:
        "Exact 9-byte SPL Token Transfer CPI wire payload (tag = 3 at +0, LE amount at +1).",
    },
    {
      name: "pda_seeds_injective",
      statement:
        'PDA seeds ["vault", authority (32B), token_account (32B)] cannot collide across distinct vaults.',
    },
  ],
  account: {
    name: "Vault",
    sizeBytes: VAULT_SIZE,
    pdaSeeds: ["vault", "authority (32B)", "token_account (32B)"],
    discriminator: {
      ascii: "RATUM002",
      u64LeHex: "0x3230304d55544152",
      base58: VAULT_DISC_BASE58,
    },
    layout: [
      { offset: 0, size: 8, field: "disc", type: "u64 LE" },
      { offset: 8, size: 32, field: "authority", type: "Pubkey" },
      { offset: 40, size: 32, field: "token_account", type: "Pubkey" },
      {
        offset: 72,
        size: 8,
        field: "unlock_slot",
        type: "u64 LE",
        modes: {
          "0": "Standard Vault (withdraw anytime)",
          "> 0": "Timed Vault / Honeypot (unlocks when clock.slot >= unlock_slot)",
          "18446744073709551615": "Permanent Honeypot (unwithdrawable)",
        },
      },
      { offset: 80, size: 1, field: "bump", type: "u8" },
    ],
  },
  instructions: [
    {
      name: "Init",
      discriminatorAscii: "VLTINIT2",
      discriminatorU64LeHex: "0x3254494e49544c56",
      dataSizeBytes: 16,
      dataLayout: ["disc (8B)", "unlock_slot (u64 LE, 8B)"],
      accounts: [
        "0: authority (signer, writable, payer)",
        "1: vault_pda (writable, uninitialized)",
        "2: token_account (readonly, SPL Token 165B owned by vault_pda, no delegate/close_authority)",
        "3: token_program (readonly, TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA)",
        "4: system_program (readonly, 11111111111111111111111111111111)",
      ],
    },
    {
      name: "Withdraw",
      discriminatorAscii: "WITHDRW2",
      discriminatorU64LeHex: "0x3257524448544957",
      dataSizeBytes: 16,
      dataLayout: ["disc (8B)", "amount (u64 LE, 8B)"],
      accounts: [
        "0: authority (signer)",
        "1: vault_pda (readonly, 81B Vault)",
        "2: token_account (writable, vault.token_account)",
        "3: dest_token_account (writable, != token_account)",
        "4: token_program (readonly, TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA)",
      ],
    },
  ],
  depositNote:
    "Deposits use native SPL Token Transfer directly to vault.token_account (zero redundant program surface).",
  errors: [
    {
      code: 6000,
      hex: "0x1770",
      name: "BadData",
      meaning: "Wrong instruction data length, unknown discriminator, or amount == 0",
    },
    {
      code: 6001,
      hex: "0x1771",
      name: "BadPda",
      meaning: "PDA does not match canonical derivation",
    },
    {
      code: 6002,
      hex: "0x1772",
      name: "AlreadyInit",
      meaning: "vault_pda is already initialized",
    },
    {
      code: 6003,
      hex: "0x1773",
      name: "BadVault",
      meaning: "Wrong vault owner, length != 81, or bad discriminator",
    },
    {
      code: 6004,
      hex: "0x1774",
      name: "Unauthorized",
      meaning: "Missing signer or authority != vault.authority",
    },
    {
      code: 6005,
      hex: "0x1775",
      name: "Locked",
      meaning: "clock.slot < vault.unlock_slot",
    },
    {
      code: 6006,
      hex: "0x1776",
      name: "BadToken",
      meaning:
        "Token account mismatch, backdoor delegate/close_authority, dest == src, or insufficient balance",
    },
    {
      code: 6007,
      hex: "0x1777",
      name: "BadProgram",
      meaning: "Wrong SPL Token or System program ID",
    },
  ],
  mainnetCostSol: {
    deployExactLenImmutable: 0.027384375,
    deployUpgradeable2x: 0.052845975,
    perVaultCreation: 0.00129265,
  },
  quickstart: [
    "npx @ratum/cli digest --json",
    "npx @ratum/cli verify --json",
    "npx @ratum/cli list --authority <PUBKEY> --json",
    "npx @ratum/cli init --mint <MINT> [--unlock-slot <U64>] --json",
    "npx @ratum/cli deposit --vault <PDA> --amount <RAW_U64> --json",
    "npx @ratum/cli withdraw --vault <PDA> --amount <RAW_U64> --json",
  ],
};

// ---------------------------------------------------------------------------
// Argument Parsing
// ---------------------------------------------------------------------------

function parseArgs(argv) {
  const positionals = [];
  const flags = {};

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--") {
      positionals.push(...argv.slice(i + 1));
      break;
    }
    if (arg.startsWith("--")) {
      const eqIdx = arg.indexOf("=");
      if (eqIdx !== -1) {
        const key = arg.slice(2, eqIdx);
        const val = arg.slice(eqIdx + 1);
        flags[key] = val;
      } else {
        const key = arg.slice(2);
        if (key === "json" || key === "help" || key === "version") {
          flags[key] = true;
        } else {
          const next = argv[i + 1];
          if (next === undefined || next.startsWith("--")) {
            throw new Error(`Missing value for flag --${key}`);
          }
          flags[key] = next;
          i++;
        }
      }
    } else if (arg === "-h") {
      flags.help = true;
    } else if (arg === "-v") {
      flags.version = true;
    } else {
      positionals.push(arg);
    }
  }

  return { command: positionals[0] ?? null, positionals, flags };
}

function getRpcUrl(flags) {
  return typeof flags.rpc === "string" ? flags.rpc : DEFAULT_RPC_URL;
}

function getProgramId(flags) {
  const raw =
    typeof flags.program === "string" ? flags.program : DEFAULT_PROGRAM_ID;
  try {
    return new PublicKey(raw);
  } catch {
    throw new Error(`Invalid --program public key: ${raw}`);
  }
}

function parsePubkey(value, label) {
  if (!value || typeof value !== "string") {
    throw new Error(`Missing required option --${label} <PUBKEY>`);
  }
  try {
    return new PublicKey(value);
  } catch {
    throw new Error(`Invalid public key for --${label}: ${value}`);
  }
}

function parseU64(value, label, { allowZero = true } = {}) {
  if (value === undefined || value === null || value === "") {
    throw new Error(`Missing required option --${label} <U64>`);
  }
  const normalized = String(value).trim().toLowerCase();
  let parsed;
  if (normalized === "max" || normalized === "u64::max") {
    parsed = U64_MAX;
  } else if (/^\d+$/.test(normalized)) {
    parsed = BigInt(normalized);
  } else {
    throw new Error(
      `Invalid u64 for --${label}: "${value}" (expected non-negative integer or "max")`
    );
  }
  if (parsed < 0n || parsed > U64_MAX) {
    throw new Error(`Value for --${label} out of u64 range: ${value}`);
  }
  if (!allowZero && parsed === 0n) {
    throw new Error(`Value for --${label} must be > 0`);
  }
  return parsed;
}

function resolveKeypairPath(flags) {
  const raw =
    typeof flags.keypair === "string"
      ? flags.keypair
      : process.env.SOLANA_KEYPAIR ??
        path.join(os.homedir(), ".config", "solana", "id.json");
  if (raw.startsWith("~/")) {
    return path.join(os.homedir(), raw.slice(2));
  }
  return path.resolve(raw);
}

function loadKeypair(flags) {
  const kpPath = resolveKeypairPath(flags);
  let raw;
  try {
    raw = JSON.parse(readFileSync(kpPath, "utf8"));
  } catch (err) {
    throw new Error(`Failed to read keypair at ${kpPath}: ${err.message}`);
  }
  if (!Array.isArray(raw) || raw.length !== 64) {
    throw new Error(
      `Invalid Solana keypair JSON at ${kpPath} (expected 64-byte integer array)`
    );
  }
  return Keypair.fromSecretKey(Uint8Array.from(raw));
}

// ---------------------------------------------------------------------------
// Protocol Encoding / Decoding Helpers
// ---------------------------------------------------------------------------

function encodeU64Le(value) {
  const buf = Buffer.alloc(8);
  buf.writeBigUInt64LE(value, 0);
  return buf;
}

function deriveVaultPda(authority, tokenAccount, programId) {
  return PublicKey.findProgramAddressSync(
    [VAULT_SEED, authority.toBuffer(), tokenAccount.toBuffer()],
    programId
  );
}

function deriveAta(owner, mint, tokenProgramId = SPL_TOKEN_PROGRAM_ID) {
  return PublicKey.findProgramAddressSync(
    [owner.toBuffer(), tokenProgramId.toBuffer(), mint.toBuffer()],
    ASSOCIATED_TOKEN_PROGRAM_ID
  )[0];
}

function decodeVault(data) {
  if (!data || data.length !== VAULT_SIZE) {
    throw new Error(
      `Invalid Vault account size: expected ${VAULT_SIZE} bytes, got ${data ? data.length : 0}`
    );
  }
  const buf = Buffer.from(data);
  if (!buf.subarray(0, 8).equals(VAULT_DISC_BYTES)) {
    throw new Error(
      `Invalid Vault discriminator: expected "RATUM002", got 0x${buf.subarray(0, 8).toString("hex")}`
    );
  }
  return {
    discriminator: "RATUM002",
    authority: new PublicKey(buf.subarray(8, 40)),
    tokenAccount: new PublicKey(buf.subarray(40, 72)),
    unlockSlot: buf.readBigUInt64LE(72),
    bump: buf[80],
  };
}

function decodeSplTokenAccount(data) {
  if (!data || data.length !== SPL_TOKEN_ACCOUNT_SIZE) {
    return null;
  }
  const buf = Buffer.from(data);
  return {
    mint: new PublicKey(buf.subarray(0, 32)),
    owner: new PublicKey(buf.subarray(32, 64)),
    amount: buf.readBigUInt64LE(64),
    state: buf[108],
  };
}

function vaultMode(unlockSlot) {
  if (unlockSlot === 0n) return "standard";
  if (unlockSlot === U64_MAX) return "honeypot";
  return "timed";
}

function createInitializeAccount3Ix(tokenAccount, mint, owner) {
  const data = Buffer.alloc(33);
  data[0] = SPL_TOKEN_INITIALIZE_ACCOUNT3_TAG;
  owner.toBuffer().copy(data, 1);
  return new TransactionInstruction({
    programId: SPL_TOKEN_PROGRAM_ID,
    keys: [
      { pubkey: tokenAccount, isSigner: false, isWritable: true },
      { pubkey: mint, isSigner: false, isWritable: false },
    ],
    data,
  });
}

function createVaultInitIx(authority, vaultPda, tokenAccount, unlockSlot, programId) {
  const data = Buffer.concat([INIT_DISC_BYTES, encodeU64Le(unlockSlot)]);
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: authority, isSigner: true, isWritable: true },
      { pubkey: vaultPda, isSigner: false, isWritable: true },
      { pubkey: tokenAccount, isSigner: false, isWritable: false },
      { pubkey: SPL_TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
      { pubkey: SYSTEM_PROGRAM_ID, isSigner: false, isWritable: false },
    ],
    data,
  });
}

function createSplTransferIx(source, destination, owner, amount) {
  const data = Buffer.concat([
    Buffer.from([SPL_TOKEN_TRANSFER_TAG]),
    encodeU64Le(amount),
  ]);
  return new TransactionInstruction({
    programId: SPL_TOKEN_PROGRAM_ID,
    keys: [
      { pubkey: source, isSigner: false, isWritable: true },
      { pubkey: destination, isSigner: false, isWritable: true },
      { pubkey: owner, isSigner: true, isWritable: false },
    ],
    data,
  });
}

function createAtaIdempotentIx(payer, ata, owner, mint) {
  return new TransactionInstruction({
    programId: ASSOCIATED_TOKEN_PROGRAM_ID,
    keys: [
      { pubkey: payer, isSigner: true, isWritable: true },
      { pubkey: ata, isSigner: false, isWritable: true },
      { pubkey: owner, isSigner: false, isWritable: false },
      { pubkey: mint, isSigner: false, isWritable: false },
      { pubkey: SYSTEM_PROGRAM_ID, isSigner: false, isWritable: false },
      { pubkey: SPL_TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
    ],
    data: Buffer.from([ATA_CREATE_IDEMPOTENT_TAG]),
  });
}

function createVaultWithdrawIx(
  authority,
  vaultPda,
  tokenAccount,
  destTokenAccount,
  amount,
  programId
) {
  const data = Buffer.concat([WITHDRAW_DISC_BYTES, encodeU64Le(amount)]);
  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: authority, isSigner: true, isWritable: false },
      { pubkey: vaultPda, isSigner: false, isWritable: false },
      { pubkey: tokenAccount, isSigner: false, isWritable: true },
      { pubkey: destTokenAccount, isSigner: false, isWritable: true },
      { pubkey: SPL_TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
    ],
    data,
  });
}

async function fetchAndVerifyVault(connection, vaultPda, programId) {
  const info = await connection.getAccountInfo(vaultPda, "confirmed");
  if (!info) {
    throw new Error(`Vault account not found: ${vaultPda.toBase58()}`);
  }
  if (!info.owner.equals(programId)) {
    throw new Error(
      `Account ${vaultPda.toBase58()} is owned by ${info.owner.toBase58()}, expected program ${programId.toBase58()}`
    );
  }
  return decodeVault(info.data);
}

// ---------------------------------------------------------------------------
// Commands
// ---------------------------------------------------------------------------

function printHelp() {
  console.log(`ratum v${CLI_VERSION} — Formally verified SPL Token vault on Solana (Lean 4 -> sBPF v3)

Usage:
  ratum <command> [options]

Commands:
  digest                               Print concise protocol summary & verification pitch
  verify                               Verify on-chain ProgramData SHA-256 & immutability via pure RPC
  list                                 List all Ratum vaults for an authority with live SPL balances
  init     --mint <MINT>               Atomically create & initialize a new vault (1 tx)
  deposit  --vault <PDA> --amount <N>  Deposit SPL tokens into a vault via native SPL Transfer
  withdraw --vault <PDA> --amount <N>  Withdraw SPL tokens from a vault (auto-creates ATA if --dest omitted)

Global Options:
  --rpc <URL>          Solana RPC endpoint (default: ${DEFAULT_RPC_URL})
  --program <ID>       Ratum program ID (default: ${DEFAULT_PROGRAM_ID})
  --keypair <PATH>     Signer keypair JSON (default: ~/.config/solana/id.json)
  --json               Output deterministic machine-readable JSON
  -h, --help           Show help
  -v, --version        Show CLI version

Command Options:
  list:     --authority <PUBKEY>       Authority pubkey (defaults to --keypair pubkey)
  init:     --mint <MINT>              SPL Token mint address (required)
            --unlock-slot <U64|max>    0 = standard (default), >0 = timed, max = permanent honeypot
  deposit:  --vault <PDA>              Vault PDA address (required)
            --amount <RAW_U64>         Raw token base units to deposit (required, >0)
            --from <TOKEN_ACCOUNT>     Source SPL token account (defaults to signer's ATA)
  withdraw: --vault <PDA>              Vault PDA address (required)
            --amount <RAW_U64>         Raw token base units to withdraw (required, >0)
            --dest <TOKEN_ACCOUNT>     Destination SPL token account (defaults to authority's ATA, created idempotently)`);
}

function cmdDigest(flags) {
  if (flags.json) {
    console.log(JSON.stringify(PROTOCOL_DIGEST, null, 2));
    return;
  }

  console.log(`RATUM v${PROTOCOL_DIGEST.version} — "${PROTOCOL_DIGEST.tagline}"

Formally verified SPL Token vault in Lean 4 compiled directly to certified Solana sBPF v3.

  Program ID (Devnet):  ${PROTOCOL_DIGEST.devnetProgramId}
  Certified Binary:     9,880 B sBPF v3 (3/3 CERTIFIED, 1,143 insns, 0 heap, 6 syscalls)
  Canonical SHA-256:    ${EXPECTED_ELF_SHA256}
  Minimal Surface:      2 instructions (Init, Withdraw) | 1 account (Vault, 81 B) | 8 errors (6000-6007)
  Formal Proofs:        7/7 irreducible Lean 4 theorems (0 sorry, standard axioms only)
  Adversarial Testing:  10,000 fuzz cases + 7 red-team vectors (0 stolen) | 26 LiteSVM | 12 Devnet E2E
  Mainnet Cost:         0.02738 SOL immutable deploy (--exact-len) | 0.00129 SOL per vault

Quickstart:
  ratum verify --json
  ratum list --authority <PUBKEY> --json
  ratum init --mint <MINT> [--unlock-slot <U64>] --json
  ratum deposit --vault <PDA> --amount <RAW_U64> --json
  ratum withdraw --vault <PDA> --amount <RAW_U64> --json`);
}

async function cmdVerify(flags) {
  const rpcUrl = getRpcUrl(flags);
  const programId = getProgramId(flags);
  const connection = new Connection(rpcUrl, "confirmed");

  const programInfo = await connection.getAccountInfo(programId, "confirmed");
  if (!programInfo) {
    throw new Error(
      `Program account not found on ${rpcUrl}: ${programId.toBase58()}`
    );
  }
  if (!programInfo.owner.equals(BPF_LOADER_UPGRADEABLE_ID)) {
    throw new Error(
      `Program ${programId.toBase58()} is not owned by BPF Loader Upgradeable (owner: ${programInfo.owner.toBase58()})`
    );
  }
  if (!programInfo.executable) {
    throw new Error(`Account ${programId.toBase58()} is not executable`);
  }
  if (programInfo.data.length < 36 || programInfo.data.readUInt32LE(0) !== 2) {
    throw new Error(
      `Unexpected UpgradeableLoaderState for program ${programId.toBase58()}`
    );
  }

  const programDataAddress = new PublicKey(programInfo.data.subarray(4, 36));
  const programDataInfo = await connection.getAccountInfo(
    programDataAddress,
    "confirmed"
  );
  if (!programDataInfo) {
    throw new Error(
      `ProgramData account not found: ${programDataAddress.toBase58()}`
    );
  }
  if (
    programDataInfo.data.length < PROGRAMDATA_HEADER_SIZE + EXPECTED_ELF_SIZE ||
    programDataInfo.data.readUInt32LE(0) !== 3
  ) {
    throw new Error(
      `Invalid ProgramData account ${programDataAddress.toBase58()} (len=${programDataInfo.data.length})`
    );
  }

  const deployedSlot = programDataInfo.data.readBigUInt64LE(4);
  const hasUpgradeAuthority = programDataInfo.data[12] === 1;
  const upgradeAuthority = hasUpgradeAuthority
    ? new PublicKey(programDataInfo.data.subarray(13, 45)).toBase58()
    : null;
  const immutable = !hasUpgradeAuthority;

  const elfSlice = programDataInfo.data.subarray(
    PROGRAMDATA_HEADER_SIZE,
    PROGRAMDATA_HEADER_SIZE + EXPECTED_ELF_SIZE
  );
  const trailingBytes = programDataInfo.data.subarray(
    PROGRAMDATA_HEADER_SIZE + EXPECTED_ELF_SIZE
  );
  let trailingNonZeroBytes = 0;
  for (let i = 0; i < trailingBytes.length; i++) {
    if (trailingBytes[i] !== 0) trailingNonZeroBytes++;
  }

  const sha256 = createHash("sha256").update(elfSlice).digest("hex");
  const sha256Match = sha256 === EXPECTED_ELF_SHA256;
  const verified = sha256Match && trailingNonZeroBytes === 0;

  const result = {
    verified,
    programId: programId.toBase58(),
    programDataAddress: programDataAddress.toBase58(),
    rpc: rpcUrl,
    deployedSlot: deployedSlot.toString(),
    immutable,
    upgradeAuthority,
    bytecodeSizeBytes: EXPECTED_ELF_SIZE,
    programDataAllocatedElfBytes:
      programDataInfo.data.length - PROGRAMDATA_HEADER_SIZE,
    trailingNonZeroBytes,
    sha256,
    expectedSha256: EXPECTED_ELF_SHA256,
  };

  if (flags.json) {
    console.log(JSON.stringify(result, null, 2));
  } else {
    console.log(
      `${verified ? "VERIFIED" : "MISMATCH"} — Ratum on-chain bytecode check`
    );
    console.log(`  RPC:               ${result.rpc}`);
    console.log(`  Program ID:        ${result.programId}`);
    console.log(`  ProgramData:       ${result.programDataAddress}`);
    console.log(`  Deployed Slot:     ${result.deployedSlot}`);
    console.log(
      `  Immutable:         ${result.immutable ? "true (upgrade authority burned)" : `false (authority: ${result.upgradeAuthority})`}`
    );
    console.log(
      `  Bytecode Slice:    ${result.bytecodeSizeBytes} B (allocated ${result.programDataAllocatedElfBytes} B, trailing non-zero: ${result.trailingNonZeroBytes})`
    );
    console.log(`  On-chain SHA-256:  ${result.sha256}`);
    console.log(`  Expected SHA-256:  ${result.expectedSha256}`);
  }

  if (!verified) {
    process.exitCode = 1;
  }
}

async function cmdList(flags) {
  const rpcUrl = getRpcUrl(flags);
  const programId = getProgramId(flags);
  const authority =
    typeof flags.authority === "string"
      ? parsePubkey(flags.authority, "authority")
      : loadKeypair(flags).publicKey;

  const connection = new Connection(rpcUrl, "confirmed");
  const [accounts, currentSlot] = await Promise.all([
    connection.getProgramAccounts(programId, {
      commitment: "confirmed",
      filters: [
        { dataSize: VAULT_SIZE },
        { memcmp: { offset: 0, bytes: VAULT_DISC_BASE58 } },
        { memcmp: { offset: 8, bytes: authority.toBase58() } },
      ],
    }),
    connection.getSlot("confirmed"),
  ]);

  const decodedVaults = [];
  for (const { pubkey, account } of accounts) {
    if (
      account.data.length === VAULT_SIZE &&
      Buffer.from(account.data.subarray(0, 8)).equals(VAULT_DISC_BYTES)
    ) {
      decodedVaults.push({
        address: pubkey,
        vault: decodeVault(account.data),
      });
    }
  }

  const tokenInfos = [];
  for (let i = 0; i < decodedVaults.length; i += MAX_MULTIPLE_ACCOUNTS) {
    const chunk = decodedVaults
      .slice(i, i + MAX_MULTIPLE_ACCOUNTS)
      .map((entry) => entry.vault.tokenAccount);
    const infos = await connection.getMultipleAccountsInfo(chunk, "confirmed");
    tokenInfos.push(...infos);
  }

  const currentSlotBigInt = BigInt(currentSlot);
  const vaults = decodedVaults.map((entry, idx) => {
    const tokenInfo = tokenInfos[idx];
    const token =
      tokenInfo && tokenInfo.owner.equals(SPL_TOKEN_PROGRAM_ID)
        ? decodeSplTokenAccount(tokenInfo.data)
        : null;
    const unlockSlot = entry.vault.unlockSlot;
    const mode = vaultMode(unlockSlot);
    const locked = unlockSlot > 0n && currentSlotBigInt < unlockSlot;

    return {
      vault: entry.address.toBase58(),
      authority: entry.vault.authority.toBase58(),
      tokenAccount: entry.vault.tokenAccount.toBase58(),
      mint: token ? token.mint.toBase58() : null,
      balance: token ? token.amount.toString() : "0",
      unlockSlot: unlockSlot.toString(),
      bump: entry.vault.bump,
      mode,
      locked,
    };
  });

  const result = {
    rpc: rpcUrl,
    programId: programId.toBase58(),
    authority: authority.toBase58(),
    currentSlot,
    count: vaults.length,
    vaults,
  };

  if (flags.json) {
    console.log(JSON.stringify(result, null, 2));
    return;
  }

  console.log(
    `Found ${vaults.length} Ratum vault(s) for ${authority.toBase58()} (slot ${currentSlot}):`
  );
  if (vaults.length === 0) return;

  console.log("");
  for (const v of vaults) {
    const lockLabel =
      v.mode === "standard"
        ? "standard (unlocked)"
        : v.mode === "honeypot"
          ? "honeypot (permanent lock)"
          : v.locked
            ? `timed (LOCKED until slot ${v.unlockSlot})`
            : `timed (unlocked at slot ${v.unlockSlot})`;
    console.log(`  Vault PDA:      ${v.vault}`);
    console.log(`  Token Account:  ${v.tokenAccount}`);
    console.log(`  Mint:           ${v.mint ?? "unknown"}`);
    console.log(`  Balance (raw):  ${v.balance}`);
    console.log(`  Status:         ${lockLabel} | bump=${v.bump}`);
    console.log("");
  }
}

async function cmdInit(flags) {
  const rpcUrl = getRpcUrl(flags);
  const programId = getProgramId(flags);
  const mint = parsePubkey(flags.mint, "mint");
  const unlockSlot =
    flags["unlock-slot"] !== undefined
      ? parseU64(flags["unlock-slot"], "unlock-slot", { allowZero: true })
      : 0n;
  const authority = loadKeypair(flags);
  const connection = new Connection(rpcUrl, "confirmed");

  const tokenAccountKeypair = Keypair.generate();
  const [vaultPda, bump] = deriveVaultPda(
    authority.publicKey,
    tokenAccountKeypair.publicKey,
    programId
  );

  const rentLamports = await connection.getMinimumBalanceForRentExemption(
    SPL_TOKEN_ACCOUNT_SIZE,
    "confirmed"
  );

  const tx = new Transaction().add(
    SystemProgram.createAccount({
      fromPubkey: authority.publicKey,
      newAccountPubkey: tokenAccountKeypair.publicKey,
      lamports: rentLamports,
      space: SPL_TOKEN_ACCOUNT_SIZE,
      programId: SPL_TOKEN_PROGRAM_ID,
    }),
    createInitializeAccount3Ix(tokenAccountKeypair.publicKey, mint, vaultPda),
    createVaultInitIx(
      authority.publicKey,
      vaultPda,
      tokenAccountKeypair.publicKey,
      unlockSlot,
      programId
    )
  );

  const signature = await sendAndConfirmTransaction(
    connection,
    tx,
    [authority, tokenAccountKeypair],
    { commitment: "confirmed" }
  );

  const result = {
    ok: true,
    action: "init",
    rpc: rpcUrl,
    programId: programId.toBase58(),
    authority: authority.publicKey.toBase58(),
    vault: vaultPda.toBase58(),
    tokenAccount: tokenAccountKeypair.publicKey.toBase58(),
    mint: mint.toBase58(),
    unlockSlot: unlockSlot.toString(),
    mode: vaultMode(unlockSlot),
    bump,
    signature,
  };

  if (flags.json) {
    console.log(JSON.stringify(result, null, 2));
  } else {
    console.log("Vault created atomically (1 tx):");
    console.log(`  Vault PDA:      ${result.vault}`);
    console.log(`  Token Account:  ${result.tokenAccount}`);
    console.log(`  Mint:           ${result.mint}`);
    console.log(`  Authority:      ${result.authority}`);
    console.log(`  Unlock Slot:    ${result.unlockSlot} (${result.mode})`);
    console.log(`  Bump:           ${result.bump}`);
    console.log(`  Signature:      ${result.signature}`);
  }
}

async function cmdDeposit(flags) {
  const rpcUrl = getRpcUrl(flags);
  const programId = getProgramId(flags);
  const vaultPda = parsePubkey(flags.vault, "vault");
  const amount = parseU64(flags.amount, "amount", { allowZero: false });
  const signer = loadKeypair(flags);
  const connection = new Connection(rpcUrl, "confirmed");

  const vault = await fetchAndVerifyVault(connection, vaultPda, programId);

  let fromAccount;
  let mint = null;
  if (typeof flags.from === "string") {
    fromAccount = parsePubkey(flags.from, "from");
  } else {
    const vaultTokenInfo = await connection.getAccountInfo(
      vault.tokenAccount,
      "confirmed"
    );
    const decodedToken =
      vaultTokenInfo && vaultTokenInfo.owner.equals(SPL_TOKEN_PROGRAM_ID)
        ? decodeSplTokenAccount(vaultTokenInfo.data)
        : null;
    if (!decodedToken) {
      throw new Error(
        `Unable to read mint from vault token account ${vault.tokenAccount.toBase58()}; pass --from <TOKEN_ACCOUNT> explicitly`
      );
    }
    mint = decodedToken.mint;
    fromAccount = deriveAta(signer.publicKey, mint);
  }

  const tx = new Transaction().add(
    createSplTransferIx(fromAccount, vault.tokenAccount, signer.publicKey, amount)
  );

  const signature = await sendAndConfirmTransaction(connection, tx, [signer], {
    commitment: "confirmed",
  });

  const result = {
    ok: true,
    action: "deposit",
    rpc: rpcUrl,
    programId: programId.toBase58(),
    vault: vaultPda.toBase58(),
    from: fromAccount.toBase58(),
    to: vault.tokenAccount.toBase58(),
    mint: mint ? mint.toBase58() : null,
    signer: signer.publicKey.toBase58(),
    amount: amount.toString(),
    signature,
  };

  if (flags.json) {
    console.log(JSON.stringify(result, null, 2));
  } else {
    console.log("Deposit confirmed (native SPL Token Transfer):");
    console.log(`  Vault PDA:   ${result.vault}`);
    console.log(`  From:        ${result.from}`);
    console.log(`  To:          ${result.to}`);
    console.log(`  Amount:      ${result.amount}`);
    console.log(`  Signature:   ${result.signature}`);
  }
}

async function cmdWithdraw(flags) {
  const rpcUrl = getRpcUrl(flags);
  const programId = getProgramId(flags);
  const vaultPda = parsePubkey(flags.vault, "vault");
  const amount = parseU64(flags.amount, "amount", { allowZero: false });
  const authority = loadKeypair(flags);
  const connection = new Connection(rpcUrl, "confirmed");

  const vault = await fetchAndVerifyVault(connection, vaultPda, programId);

  const instructions = [];
  let destAccount;
  let mint = null;
  let createdAtaIdempotent = false;

  if (typeof flags.dest === "string") {
    destAccount = parsePubkey(flags.dest, "dest");
  } else {
    const vaultTokenInfo = await connection.getAccountInfo(
      vault.tokenAccount,
      "confirmed"
    );
    const decodedToken =
      vaultTokenInfo && vaultTokenInfo.owner.equals(SPL_TOKEN_PROGRAM_ID)
        ? decodeSplTokenAccount(vaultTokenInfo.data)
        : null;
    if (!decodedToken) {
      throw new Error(
        `Unable to read mint from vault token account ${vault.tokenAccount.toBase58()}; pass --dest <TOKEN_ACCOUNT> explicitly`
      );
    }
    mint = decodedToken.mint;
    destAccount = deriveAta(authority.publicKey, mint);
    instructions.push(
      createAtaIdempotentIx(
        authority.publicKey,
        destAccount,
        authority.publicKey,
        mint
      )
    );
    createdAtaIdempotent = true;
  }

  instructions.push(
    createVaultWithdrawIx(
      authority.publicKey,
      vaultPda,
      vault.tokenAccount,
      destAccount,
      amount,
      programId
    )
  );

  const tx = new Transaction().add(...instructions);
  const signature = await sendAndConfirmTransaction(
    connection,
    tx,
    [authority],
    { commitment: "confirmed" }
  );

  const result = {
    ok: true,
    action: "withdraw",
    rpc: rpcUrl,
    programId: programId.toBase58(),
    authority: authority.publicKey.toBase58(),
    vault: vaultPda.toBase58(),
    source: vault.tokenAccount.toBase58(),
    dest: destAccount.toBase58(),
    mint: mint ? mint.toBase58() : null,
    createdAtaIdempotent,
    amount: amount.toString(),
    signature,
  };

  if (flags.json) {
    console.log(JSON.stringify(result, null, 2));
  } else {
    console.log("Withdraw confirmed:");
    console.log(`  Vault PDA:   ${result.vault}`);
    console.log(`  Source:      ${result.source}`);
    console.log(`  Dest:        ${result.dest}`);
    console.log(`  Amount:      ${result.amount}`);
    console.log(`  Signature:   ${result.signature}`);
  }
}

// ---------------------------------------------------------------------------
// Entrypoint
// ---------------------------------------------------------------------------

async function main() {
  const { command, flags } = parseArgs(process.argv.slice(2));

  if (flags.version) {
    if (flags.json) {
      console.log(JSON.stringify({ name: "@ratum/cli", version: CLI_VERSION }));
    } else {
      console.log(CLI_VERSION);
    }
    return;
  }

  if (flags.help || !command) {
    printHelp();
    return;
  }

  switch (command) {
    case "digest":
      cmdDigest(flags);
      break;
    case "verify":
      await cmdVerify(flags);
      break;
    case "list":
      await cmdList(flags);
      break;
    case "init":
      await cmdInit(flags);
      break;
    case "deposit":
      await cmdDeposit(flags);
      break;
    case "withdraw":
      await cmdWithdraw(flags);
      break;
    default:
      throw new Error(
        `Unknown command "${command}". Run "ratum --help" for usage.`
      );
  }
}

main().catch((err) => {
  const wantJson = process.argv.includes("--json");
  const message = err instanceof Error ? err.message : String(err);
  if (wantJson) {
    console.error(JSON.stringify({ ok: false, error: message }, null, 2));
  } else {
    console.error(`Error: ${message}`);
  }
  process.exit(1);
});

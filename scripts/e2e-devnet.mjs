#!/usr/bin/env node
/**
 * Live Devnet End-to-End Real-User QA Script for Ratum
 * Program ID: A4Upp78sJ5fncc2iAst677aw1Ct7dvMxHq3hNTHczbGA
 *
 * Tests:
 *   1. Bytecode parity check (Devnet dump vs local build/ratum.so SHA-256)
 *   2. Real User Flow 1: Standard Vault (unlock_slot = 0)
 *      - Create real SPL Token Mint (6 decimals, no freeze authority) + user token account + mint 1,000,000
 *      - Atomic 1-tx vault creation (CreateAccount + InitializeAccount3 + Ratum::Init)
 *      - On-chain 81-byte Vault state verification
 *      - Auto-discovery via getProgramAccounts (dataSize + RATUM002 + authority memcmp)
 *      - Native SPL Token Transfer deposit (750,000)
 *      - Partial Ratum::Withdraw (250,000)
 *      - Full Ratum::Withdraw (500,000)
 *   3. Real User Flow 2: Timed Vault (unlock_slot = currentSlot + 12)
 *      - Atomic timed vault creation + deposit (100,000)
 *      - Early Ratum::Withdraw -> must fail on-chain with custom error 6005 (0x1775 / Locked)
 *      - Poll Devnet slot until slot >= unlock_slot
 *      - Unlocked Ratum::Withdraw (100,000) -> must succeed
 *   4. Real Adversarial Check on Live Devnet
 *      - Random wrong signer attempts Ratum::Withdraw -> must fail on-chain with custom error 6004 (0x1774 / Unauthorized)
 */

import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, "..");

// Resolve @solana/web3.js from workspace pnpm layout
const require = createRequire(
  path.join(REPO_ROOT, "packages", "sdk", "package.json")
);
const {
  Connection,
  Keypair,
  PublicKey,
  SystemProgram,
  Transaction,
  TransactionInstruction,
  sendAndConfirmTransaction,
} = require("@solana/web3.js");

// --- Constants ---
const RPC_URL = process.env.SOLANA_RPC_URL ?? "https://api.devnet.solana.com";
const PROGRAM_ID = new PublicKey("A4Upp78sJ5fncc2iAst677aw1Ct7dvMxHq3hNTHczbGA");
const SPL_TOKEN_PROGRAM_ID = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SYSTEM_PROGRAM_ID = SystemProgram.programId;

const EXPECTED_SO_SIZE = 9880;
const EXPECTED_SO_SHA256 =
  "52063ab9e9f1ffcdba172453d20193ca8aa9329f1ac941c3a1529a2f75f08b81";
const LOCAL_SO_PATH = path.join(REPO_ROOT, "build", "ratum.so");
const DUMP_SO_PATH = "/tmp/ratum_devnet.so";

const VAULT_SEED = Buffer.from("vault", "utf8");
const VAULT_SIZE = 81;
const VAULT_DISC_BYTES = Buffer.from("RATUM002", "utf8");
const VAULT_DISC_U64 = 0x3230304d55544152n;
const INIT_DISC_U64 = 0x3254494e49544c56n; // b"VLTINIT2"
const WITHDRAW_DISC_U64 = 0x3257524448544957n; // b"WITHDRW2"

const MINT_SIZE = 82;
const TOKEN_ACCOUNT_SIZE = 165;

const ERR_UNAUTHORIZED = 6004; // 0x1774
const ERR_LOCKED = 6005; // 0x1775

// --- Helpers ---
const BASE58_ALPHABET =
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

function encodeBase58(bytes) {
  let num = 0n;
  for (const b of bytes) {
    num = (num << 8n) + BigInt(b);
  }
  let out = "";
  while (num > 0n) {
    const rem = Number(num % 58n);
    out = BASE58_ALPHABET[rem] + out;
    num /= 58n;
  }
  for (const b of bytes) {
    if (b === 0) out = "1" + out;
    else break;
  }
  return out;
}

function explorerTx(sig) {
  return `https://explorer.solana.com/tx/${sig}?cluster=devnet`;
}

function explorerAddr(pubkey) {
  return `https://explorer.solana.com/address/${pubkey.toBase58()}?cluster=devnet`;
}

function assert(cond, msg) {
  if (!cond) {
    throw new Error(`ASSERTION FAILED: ${msg}`);
  }
}

function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function loadKeypair() {
  const keypairPath =
    process.env.SOLANA_KEYPAIR ??
    path.join(os.homedir(), ".config", "solana", "id.json");
  const raw = JSON.parse(readFileSync(keypairPath, "utf8"));
  return Keypair.fromSecretKey(Uint8Array.from(raw));
}

function sha256Hex(buf) {
  return createHash("sha256").update(buf).digest("hex");
}

function deriveVaultPda(authority, tokenAccount) {
  return PublicKey.findProgramAddressSync(
    [VAULT_SEED, authority.toBuffer(), tokenAccount.toBuffer()],
    PROGRAM_ID
  );
}

// --- SPL Token Instruction Builders (no @solana/spl-token dependency needed) ---
function createInitializeMint2Ix(mint, decimals, mintAuthority) {
  // Tag 20 (InitializeMint2): u8(20) | u8(decimals) | pubkey(32) | u8(0 = None freeze_authority)
  const data = Buffer.alloc(35);
  data.writeUInt8(20, 0);
  data.writeUInt8(decimals, 1);
  mintAuthority.toBuffer().copy(data, 2);
  data.writeUInt8(0, 34); // COption::None
  return new TransactionInstruction({
    programId: SPL_TOKEN_PROGRAM_ID,
    keys: [{ pubkey: mint, isSigner: false, isWritable: true }],
    data,
  });
}

function createInitializeAccount3Ix(tokenAccount, mint, owner) {
  // Tag 18 (InitializeAccount3): u8(18) | pubkey(owner, 32)
  const data = Buffer.alloc(33);
  data.writeUInt8(18, 0);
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

function createMintToIx(mint, destTokenAccount, mintAuthority, amount) {
  // Tag 7 (MintTo): u8(7) | u64 LE(amount)
  const data = Buffer.alloc(9);
  data.writeUInt8(7, 0);
  data.writeBigUInt64LE(BigInt(amount), 1);
  return new TransactionInstruction({
    programId: SPL_TOKEN_PROGRAM_ID,
    keys: [
      { pubkey: mint, isSigner: false, isWritable: true },
      { pubkey: destTokenAccount, isSigner: false, isWritable: true },
      { pubkey: mintAuthority, isSigner: true, isWritable: false },
    ],
    data,
  });
}

function createSplTransferIx(source, destination, owner, amount) {
  // Tag 3 (Transfer): u8(3) | u64 LE(amount)
  const data = Buffer.alloc(9);
  data.writeUInt8(3, 0);
  data.writeBigUInt64LE(BigInt(amount), 1);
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

// --- Ratum Instruction Builders ---
function createRatumInitIx(authority, vaultPda, tokenAccount, unlockSlot) {
  const data = Buffer.alloc(16);
  data.writeBigUInt64LE(INIT_DISC_U64, 0);
  data.writeBigUInt64LE(BigInt(unlockSlot), 8);
  return new TransactionInstruction({
    programId: PROGRAM_ID,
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

function createRatumWithdrawIx(
  authority,
  vaultPda,
  tokenAccount,
  destTokenAccount,
  amount
) {
  const data = Buffer.alloc(16);
  data.writeBigUInt64LE(WITHDRAW_DISC_U64, 0);
  data.writeBigUInt64LE(BigInt(amount), 8);
  return new TransactionInstruction({
    programId: PROGRAM_ID,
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

// --- Account Decoders ---
function decodeVault(buf) {
  assert(buf.length === VAULT_SIZE, `Vault length expected ${VAULT_SIZE}, got ${buf.length}`);
  const disc = buf.readBigUInt64LE(0);
  const authority = new PublicKey(buf.subarray(8, 40));
  const tokenAccount = new PublicKey(buf.subarray(40, 72));
  const unlockSlot = buf.readBigUInt64LE(72);
  const bump = buf.readUInt8(80);
  return { disc, authority, tokenAccount, unlockSlot, bump };
}

async function getTokenBalance(connection, tokenAccount) {
  const info = await connection.getAccountInfo(tokenAccount, "confirmed");
  assert(info !== null, `Token account ${tokenAccount.toBase58()} not found`);
  assert(
    info.owner.equals(SPL_TOKEN_PROGRAM_ID),
    `Token account owner mismatch: ${info.owner.toBase58()}`
  );
  assert(
    info.data.length === TOKEN_ACCOUNT_SIZE,
    `Token account size expected ${TOKEN_ACCOUNT_SIZE}, got ${info.data.length}`
  );
  return info.data.readBigUInt64LE(64);
}

/**
 * Send a transaction expected to fail on-chain with a specific custom error code.
 * Uses skipPreflight: true so the rejection is recorded on-chain on Devnet with a
 * verifiable transaction signature and Explorer link.
 */
async function sendExpectedFailureTx(connection, tx, signers, expectedCode, label) {
  const { blockhash, lastValidBlockHeight } =
    await connection.getLatestBlockhash("confirmed");
  tx.recentBlockhash = blockhash;
  tx.feePayer = signers[0].publicKey;
  tx.sign(...signers);

  const sig = await connection.sendRawTransaction(tx.serialize(), {
    skipPreflight: true,
    preflightCommitment: "confirmed",
  });
  await connection.confirmTransaction(
    { signature: sig, blockhash, lastValidBlockHeight },
    "confirmed"
  );

  const parsed = await connection.getTransaction(sig, {
    commitment: "confirmed",
    maxSupportedTransactionVersion: 0,
  });
  assert(parsed !== null, `${label}: failed to fetch confirmed tx ${sig}`);
  assert(parsed.meta?.err !== null, `${label}: transaction unexpectedly SUCCEEDED! (${sig})`);

  const errJson = JSON.stringify(parsed.meta.err);
  const logs = parsed.meta.logMessages ?? [];
  const hexCode = `0x${expectedCode.toString(16)}`;

  const hasCustomErr =
    errJson.includes(`"Custom":${expectedCode}`) ||
    logs.some((l) => l.toLowerCase().includes(`custom program error: ${hexCode}`));

  assert(
    hasCustomErr,
    `${label}: expected custom error ${expectedCode} (${hexCode}), got err=${errJson}, logs=${JSON.stringify(logs)}`
  );

  return { sig, err: parsed.meta.err, logs };
}

// --- Main E2E Suite ---
const results = [];
function record(step, status, details) {
  results.push({ step, status, details });
  const icon = status === "PASS" ? "✅" : "❌";
  console.log(`${icon} [${status}] ${step}`);
  if (details) console.log(`   ${details}`);
}

async function main() {
  console.log("=================================================================");
  console.log("  RATUM LIVE DEVNET END-TO-END REAL-USER QA SUITE");
  console.log("=================================================================");
  console.log(`Program ID : ${PROGRAM_ID.toBase58()}`);
  console.log(`RPC URL    : ${RPC_URL}`);

  const wallet = loadKeypair();
  const connection = new Connection(RPC_URL, "confirmed");
  const startBal = await connection.getBalance(wallet.publicKey, "confirmed");
  console.log(`Wallet     : ${wallet.publicKey.toBase58()}`);
  console.log(`SOL Balance: ${(startBal / 1e9).toFixed(6)} SOL\n`);
  assert(startBal > 50_000_000, "Need at least 0.05 SOL on Devnet to run E2E suite");

  // ---------------------------------------------------------------------------
  // 1. BYTECODE PARITY CHECK
  // ---------------------------------------------------------------------------
  console.log("--- Step 1: Bytecode Parity Check ---");
  execFileSync(
    "solana",
    ["program", "dump", "--url", "devnet", PROGRAM_ID.toBase58(), DUMP_SO_PATH],
    { stdio: "pipe" }
  );
  const localSo = readFileSync(LOCAL_SO_PATH);
  const devnetSo = readFileSync(DUMP_SO_PATH);
  const devnetPrefix = devnetSo.subarray(0, EXPECTED_SO_SIZE);

  const localHash = sha256Hex(localSo);
  const devnetHash = sha256Hex(devnetPrefix);

  assert(
    localSo.length === EXPECTED_SO_SIZE,
    `Local build/ratum.so expected ${EXPECTED_SO_SIZE} bytes, got ${localSo.length}`
  );
  assert(
    localHash === EXPECTED_SO_SHA256,
    `Local SHA-256 mismatch: ${localHash} !== ${EXPECTED_SO_SHA256}`
  );
  assert(
    devnetHash === EXPECTED_SO_SHA256,
    `Devnet first ${EXPECTED_SO_SIZE}B SHA-256 mismatch: ${devnetHash} !== ${EXPECTED_SO_SHA256}`
  );
  record(
    "1. Bytecode Parity Check",
    "PASS",
    `Devnet dump (${devnetSo.length} B, first ${EXPECTED_SO_SIZE} B) === build/ratum.so === SHA-256 ${devnetHash}`
  );

  // ---------------------------------------------------------------------------
  // 2. REAL USER FLOW 1 — STANDARD VAULT (unlock_slot = 0)
  // ---------------------------------------------------------------------------
  console.log("\n--- Step 2: Real User Flow 1 — Standard Vault (unlock_slot = 0) ---");

  const mintKeypair = Keypair.generate();
  const userTokenKeypair = Keypair.generate();
  const mintRent = await connection.getMinimumBalanceForRentExemption(MINT_SIZE);
  const tokenRent = await connection.getMinimumBalanceForRentExemption(TOKEN_ACCOUNT_SIZE);

  // 2a. Create Mint + User Token Account + Mint 1,000,000 tokens
  const setupTx = new Transaction().add(
    SystemProgram.createAccount({
      fromPubkey: wallet.publicKey,
      newAccountPubkey: mintKeypair.publicKey,
      lamports: mintRent,
      space: MINT_SIZE,
      programId: SPL_TOKEN_PROGRAM_ID,
    }),
    createInitializeMint2Ix(mintKeypair.publicKey, 6, wallet.publicKey),
    SystemProgram.createAccount({
      fromPubkey: wallet.publicKey,
      newAccountPubkey: userTokenKeypair.publicKey,
      lamports: tokenRent,
      space: TOKEN_ACCOUNT_SIZE,
      programId: SPL_TOKEN_PROGRAM_ID,
    }),
    createInitializeAccount3Ix(
      userTokenKeypair.publicKey,
      mintKeypair.publicKey,
      wallet.publicKey
    ),
    createMintToIx(
      mintKeypair.publicKey,
      userTokenKeypair.publicKey,
      wallet.publicKey,
      1_000_000n
    )
  );
  const setupSig = await sendAndConfirmTransaction(
    connection,
    setupTx,
    [wallet, mintKeypair, userTokenKeypair],
    { commitment: "confirmed" }
  );
  const initUserBal = await getTokenBalance(connection, userTokenKeypair.publicKey);
  assert(initUserBal === 1_000_000n, `Expected 1,000,000 minted tokens, got ${initUserBal}`);
  record(
    "2a. Create SPL Mint + User Token Account + Mint 1,000,000",
    "PASS",
    `mint=${mintKeypair.publicKey.toBase58()} userATA=${userTokenKeypair.publicKey.toBase58()} balance=${initUserBal}\n   tx=${setupSig}\n   ${explorerTx(setupSig)}`
  );

  // 2b. Atomic 1-tx Standard Vault Creation
  const stdVaultTokenKeypair = Keypair.generate();
  const [stdVaultPda, stdBump] = deriveVaultPda(
    wallet.publicKey,
    stdVaultTokenKeypair.publicKey
  );
  const atomicStdInitTx = new Transaction().add(
    SystemProgram.createAccount({
      fromPubkey: wallet.publicKey,
      newAccountPubkey: stdVaultTokenKeypair.publicKey,
      lamports: tokenRent,
      space: TOKEN_ACCOUNT_SIZE,
      programId: SPL_TOKEN_PROGRAM_ID,
    }),
    createInitializeAccount3Ix(
      stdVaultTokenKeypair.publicKey,
      mintKeypair.publicKey,
      stdVaultPda
    ),
    createRatumInitIx(
      wallet.publicKey,
      stdVaultPda,
      stdVaultTokenKeypair.publicKey,
      0n
    )
  );
  const stdInitSig = await sendAndConfirmTransaction(
    connection,
    atomicStdInitTx,
    [wallet, stdVaultTokenKeypair],
    { commitment: "confirmed" }
  );

  // Verify on-chain 81-byte Vault PDA state
  const stdVaultInfo = await connection.getAccountInfo(stdVaultPda, "confirmed");
  assert(stdVaultInfo !== null, "Standard Vault PDA not found on-chain");
  assert(
    stdVaultInfo.owner.equals(PROGRAM_ID),
    `Vault owner mismatch: ${stdVaultInfo.owner.toBase58()}`
  );
  const decodedStd = decodeVault(stdVaultInfo.data);
  assert(decodedStd.disc === VAULT_DISC_U64, "Bad discriminator");
  assert(decodedStd.authority.equals(wallet.publicKey), "Authority mismatch");
  assert(
    decodedStd.tokenAccount.equals(stdVaultTokenKeypair.publicKey),
    "Token account mismatch"
  );
  assert(decodedStd.unlockSlot === 0n, `Expected unlockSlot=0, got ${decodedStd.unlockSlot}`);
  assert(decodedStd.bump === stdBump, `Expected bump=${stdBump}, got ${decodedStd.bump}`);
  record(
    "2b. Atomic Standard Vault Init (1 tx) + On-Chain 81B Verification",
    "PASS",
    `vaultPda=${stdVaultPda.toBase58()} (${explorerAddr(stdVaultPda)})\n   vaultToken=${stdVaultTokenKeypair.publicKey.toBase58()} unlockSlot=0 bump=${stdBump}\n   tx=${stdInitSig}\n   ${explorerTx(stdInitSig)}`
  );

  // 2c. Auto-discovery via getProgramAccounts
  const discB58 = encodeBase58(VAULT_DISC_BYTES);
  const discovered = await connection.getProgramAccounts(PROGRAM_ID, {
    commitment: "confirmed",
    filters: [
      { dataSize: VAULT_SIZE },
      { memcmp: { offset: 0, bytes: discB58 } },
      { memcmp: { offset: 8, bytes: wallet.publicKey.toBase58() } },
    ],
  });
  const foundStd = discovered.some((acc) => acc.pubkey.equals(stdVaultPda));
  assert(
    foundStd,
    `Standard vault ${stdVaultPda.toBase58()} not found in getProgramAccounts (${discovered.length} results)`
  );
  record(
    "2c. Auto-Discovery Check (getProgramAccounts)",
    "PASS",
    `Discovered ${discovered.length} vault(s) for authority; confirmed ${stdVaultPda.toBase58()} present (disc b58=${discB58})`
  );

  // 2d. Deposit 750,000 tokens via native SPL Token Transfer
  const depositStdTx = new Transaction().add(
    createSplTransferIx(
      userTokenKeypair.publicKey,
      stdVaultTokenKeypair.publicKey,
      wallet.publicKey,
      750_000n
    )
  );
  const depositStdSig = await sendAndConfirmTransaction(
    connection,
    depositStdTx,
    [wallet],
    { commitment: "confirmed" }
  );
  let userBal = await getTokenBalance(connection, userTokenKeypair.publicKey);
  let stdVaultBal = await getTokenBalance(connection, stdVaultTokenKeypair.publicKey);
  assert(userBal === 250_000n && stdVaultBal === 750_000n, `Unexpected balances: user=${userBal}, vault=${stdVaultBal}`);
  record(
    "2d. Standard Vault Deposit (750,000 via SPL Token Transfer)",
    "PASS",
    `balances: user=${userBal} / vault=${stdVaultBal}\n   tx=${depositStdSig}\n   ${explorerTx(depositStdSig)}`
  );

  // 2e. Partial Withdraw (250,000)
  const partialWithdrawTx = new Transaction().add(
    createRatumWithdrawIx(
      wallet.publicKey,
      stdVaultPda,
      stdVaultTokenKeypair.publicKey,
      userTokenKeypair.publicKey,
      250_000n
    )
  );
  const partialWithdrawSig = await sendAndConfirmTransaction(
    connection,
    partialWithdrawTx,
    [wallet],
    { commitment: "confirmed" }
  );
  userBal = await getTokenBalance(connection, userTokenKeypair.publicKey);
  stdVaultBal = await getTokenBalance(connection, stdVaultTokenKeypair.publicKey);
  assert(userBal === 500_000n && stdVaultBal === 500_000n, `Unexpected balances: user=${userBal}, vault=${stdVaultBal}`);
  record(
    "2e. Standard Vault Partial Withdraw (250,000)",
    "PASS",
    `balances: user=${userBal} / vault=${stdVaultBal}\n   tx=${partialWithdrawSig}\n   ${explorerTx(partialWithdrawSig)}`
  );

  // 2f. Full Withdraw (500,000)
  const fullWithdrawTx = new Transaction().add(
    createRatumWithdrawIx(
      wallet.publicKey,
      stdVaultPda,
      stdVaultTokenKeypair.publicKey,
      userTokenKeypair.publicKey,
      500_000n
    )
  );
  const fullWithdrawSig = await sendAndConfirmTransaction(
    connection,
    fullWithdrawTx,
    [wallet],
    { commitment: "confirmed" }
  );
  userBal = await getTokenBalance(connection, userTokenKeypair.publicKey);
  stdVaultBal = await getTokenBalance(connection, stdVaultTokenKeypair.publicKey);
  assert(userBal === 1_000_000n && stdVaultBal === 0n, `Unexpected balances: user=${userBal}, vault=${stdVaultBal}`);
  record(
    "2f. Standard Vault Full Withdraw (500,000)",
    "PASS",
    `balances: user=${userBal} / vault=${stdVaultBal}\n   tx=${fullWithdrawSig}\n   ${explorerTx(fullWithdrawSig)}`
  );

  // ---------------------------------------------------------------------------
  // 3. REAL USER FLOW 2 — TIMED VAULT (unlock_slot = currentSlot + 12)
  // ---------------------------------------------------------------------------
  console.log("\n--- Step 3: Real User Flow 2 — Timed Vault (unlock_slot = currentSlot + 12) ---");

  const timedVaultTokenKeypair = Keypair.generate();
  const [timedVaultPda, timedBump] = deriveVaultPda(
    wallet.publicKey,
    timedVaultTokenKeypair.publicKey
  );
  const slotBeforeInit = await connection.getSlot("confirmed");
  const unlockSlot = BigInt(slotBeforeInit + 12);

  // Atomic Create + Init + Deposit 100,000 so early withdraw executes well before unlockSlot
  const timedInitTx = new Transaction().add(
    SystemProgram.createAccount({
      fromPubkey: wallet.publicKey,
      newAccountPubkey: timedVaultTokenKeypair.publicKey,
      lamports: tokenRent,
      space: TOKEN_ACCOUNT_SIZE,
      programId: SPL_TOKEN_PROGRAM_ID,
    }),
    createInitializeAccount3Ix(
      timedVaultTokenKeypair.publicKey,
      mintKeypair.publicKey,
      timedVaultPda
    ),
    createRatumInitIx(
      wallet.publicKey,
      timedVaultPda,
      timedVaultTokenKeypair.publicKey,
      unlockSlot
    ),
    createSplTransferIx(
      userTokenKeypair.publicKey,
      timedVaultTokenKeypair.publicKey,
      wallet.publicKey,
      100_000n
    )
  );
  const timedInitSig = await sendAndConfirmTransaction(
    connection,
    timedInitTx,
    [wallet, timedVaultTokenKeypair],
    { commitment: "confirmed" }
  );
  const timedVaultInfo = await connection.getAccountInfo(timedVaultPda, "confirmed");
  const decodedTimed = decodeVault(timedVaultInfo.data);
  assert(decodedTimed.unlockSlot === unlockSlot, `unlockSlot mismatch: ${decodedTimed.unlockSlot} !== ${unlockSlot}`);
  assert(decodedTimed.bump === timedBump, `bump mismatch`);
  userBal = await getTokenBalance(connection, userTokenKeypair.publicKey);
  let timedVaultBal = await getTokenBalance(connection, timedVaultTokenKeypair.publicKey);
  assert(userBal === 900_000n && timedVaultBal === 100_000n, `Unexpected timed balances: user=${userBal}, vault=${timedVaultBal}`);
  record(
    "3a. Timed Vault Atomic Create + Init + Deposit (100,000)",
    "PASS",
    `vaultPda=${timedVaultPda.toBase58()} slotBefore=${slotBeforeInit} unlockSlot=${unlockSlot}\n   balances: user=${userBal} / vault=${timedVaultBal}\n   tx=${timedInitSig}\n   ${explorerTx(timedInitSig)}`
  );

  // 3b. Early Withdraw -> MUST fail on-chain with 6005 (0x1775 / Locked)
  const earlyWithdrawTx = new Transaction().add(
    createRatumWithdrawIx(
      wallet.publicKey,
      timedVaultPda,
      timedVaultTokenKeypair.publicKey,
      userTokenKeypair.publicKey,
      100_000n
    )
  );
  const earlyRes = await sendExpectedFailureTx(
    connection,
    earlyWithdrawTx,
    [wallet],
    ERR_LOCKED,
    "Early Timed Withdraw"
  );
  record(
    "3b. Early Withdraw Rejected On-Chain (6005 / 0x1775 / Locked)",
    "PASS",
    `err=${JSON.stringify(earlyRes.err)}\n   tx=${earlyRes.sig}\n   ${explorerTx(earlyRes.sig)}`
  );

  // 3c. Poll Devnet slot until slot >= unlockSlot
  let curSlot = await connection.getSlot("confirmed");
  console.log(`   Polling Devnet slot: current=${curSlot}, target unlockSlot=${unlockSlot}...`);
  while (BigInt(curSlot) < unlockSlot) {
    await sleep(1000);
    curSlot = await connection.getSlot("confirmed");
    console.log(`   ... slot=${curSlot} / ${unlockSlot}`);
  }
  record(
    "3c. Devnet Slot Reached unlock_slot",
    "PASS",
    `confirmedSlot=${curSlot} >= unlockSlot=${unlockSlot}`
  );

  // 3d. Unlocked Withdraw (100,000) -> MUST succeed
  const unlockedWithdrawTx = new Transaction().add(
    createRatumWithdrawIx(
      wallet.publicKey,
      timedVaultPda,
      timedVaultTokenKeypair.publicKey,
      userTokenKeypair.publicKey,
      100_000n
    )
  );
  const unlockedWithdrawSig = await sendAndConfirmTransaction(
    connection,
    unlockedWithdrawTx,
    [wallet],
    { commitment: "confirmed" }
  );
  userBal = await getTokenBalance(connection, userTokenKeypair.publicKey);
  timedVaultBal = await getTokenBalance(connection, timedVaultTokenKeypair.publicKey);
  assert(userBal === 1_000_000n && timedVaultBal === 0n, `Unexpected post-unlock balances: user=${userBal}, vault=${timedVaultBal}`);
  record(
    "3d. Unlocked Timed Vault Withdraw (100,000)",
    "PASS",
    `balances: user=${userBal} / vault=${timedVaultBal}\n   tx=${unlockedWithdrawSig}\n   ${explorerTx(unlockedWithdrawSig)}`
  );

  // ---------------------------------------------------------------------------
  // 4. REAL ADVERSARIAL CHECK ON LIVE DEVNET
  // ---------------------------------------------------------------------------
  console.log("\n--- Step 4: Real Adversarial Check on Live Devnet ---");

  const attacker = Keypair.generate();
  const attackTx = new Transaction().add(
    createRatumWithdrawIx(
      attacker.publicKey,
      stdVaultPda,
      stdVaultTokenKeypair.publicKey,
      userTokenKeypair.publicKey,
      1n
    )
  );
  // Main wallet pays tx fee, attacker signs as claimed authority
  const attackRes = await sendExpectedFailureTx(
    connection,
    attackTx,
    [wallet, attacker],
    ERR_UNAUTHORIZED,
    "Unauthorized Attacker Withdraw"
  );
  record(
    "4. Unauthorized Withdraw Rejected On-Chain (6004 / 0x1774 / Unauthorized)",
    "PASS",
    `attacker=${attacker.publicKey.toBase58()} err=${JSON.stringify(attackRes.err)}\n   tx=${attackRes.sig}\n   ${explorerTx(attackRes.sig)}`
  );

  // ---------------------------------------------------------------------------
  // SUMMARY
  // ---------------------------------------------------------------------------
  const endBal = await connection.getBalance(wallet.publicKey, "confirmed");
  console.log("\n=================================================================");
  console.log(`  ALL ${results.length}/${results.length} LIVE DEVNET E2E CHECKS PASSED`);
  console.log(`  SOL Spent: ${((startBal - endBal) / 1e9).toFixed(6)} SOL (Remaining: ${(endBal / 1e9).toFixed(6)} SOL)`);
  console.log("=================================================================");
}

main().catch((err) => {
  console.error("\n❌ E2E DEVNET SUITE FAILED:", err);
  process.exit(1);
});

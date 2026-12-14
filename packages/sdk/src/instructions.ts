import {
  PublicKey,
  SystemProgram,
  TransactionInstruction,
} from "@solana/web3.js";
import {
  SPL_TOKEN_ACCOUNT_SIZE,
  SPL_TOKEN_INITIALIZE_ACCOUNT3_TAG,
  SPL_TOKEN_PROGRAM_ID,
  SPL_TOKEN_TRANSFER_TAG,
  SYSTEM_PROGRAM_ID,
  RATUM_PROGRAM_ID,
} from "./constants.js";
import {
  encodeInitData,
  encodeU64Le,
  encodeWithdrawData,
} from "./layout.js";
import { deriveVaultPda } from "./pda.js";

export interface InitInstructionParams {
  authority: PublicKey;
  tokenAccount: PublicKey;
  unlockSlot: bigint;
  /** Optional override; derived canonically from (authority, tokenAccount, programId) if omitted. */
  vaultPda?: PublicKey;
  tokenProgramId?: PublicKey;
  systemProgramId?: PublicKey;
  programId?: PublicKey;
}

export interface WithdrawInstructionParams {
  authority: PublicKey;
  vaultPda: PublicKey;
  tokenAccount: PublicKey;
  destTokenAccount: PublicKey;
  amount: bigint;
  tokenProgramId?: PublicKey;
  programId?: PublicKey;
}

/**
 * Build an Init TransactionInstruction (5 accounts, 16-byte data, SPEC.md §3.1).
 */
export function createInitInstruction(
  params: InitInstructionParams
): TransactionInstruction {
  const programId = params.programId ?? RATUM_PROGRAM_ID;
  const tokenProgramId = params.tokenProgramId ?? SPL_TOKEN_PROGRAM_ID;
  const systemProgramId = params.systemProgramId ?? SYSTEM_PROGRAM_ID;
  const vaultPda =
    params.vaultPda ??
    deriveVaultPda(params.authority, params.tokenAccount, programId)[0];

  const data = encodeInitData({ unlockSlot: params.unlockSlot });

  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: true },
      { pubkey: vaultPda, isSigner: false, isWritable: true },
      { pubkey: params.tokenAccount, isSigner: false, isWritable: false },
      { pubkey: tokenProgramId, isSigner: false, isWritable: false },
      { pubkey: systemProgramId, isSigner: false, isWritable: false },
    ],
    data: Buffer.from(data),
  });
}

/**
 * Build a Withdraw TransactionInstruction (5 accounts, 16-byte data, SPEC.md §3.2).
 */
export function createWithdrawInstruction(
  params: WithdrawInstructionParams
): TransactionInstruction {
  const programId = params.programId ?? RATUM_PROGRAM_ID;
  const tokenProgramId = params.tokenProgramId ?? SPL_TOKEN_PROGRAM_ID;

  const data = encodeWithdrawData({ amount: params.amount });

  return new TransactionInstruction({
    programId,
    keys: [
      { pubkey: params.authority, isSigner: true, isWritable: false },
      { pubkey: params.vaultPda, isSigner: false, isWritable: false },
      { pubkey: params.tokenAccount, isSigner: false, isWritable: true },
      { pubkey: params.destTokenAccount, isSigner: false, isWritable: true },
      { pubkey: tokenProgramId, isSigner: false, isWritable: false },
    ],
    data: Buffer.from(data),
  });
}

/**
 * Build a standard 33-byte SPL Token `InitializeAccount3` (tag 18) instruction.
 * Zero extra dependencies (no @solana/spl-token required).
 *
 * Data layout (33 bytes): `[18 (u8), owner (32 bytes)]`
 * Accounts (2): `[tokenAccount (writable), mint (readonly)]`
 */
export function createInitializeTokenAccount3Instruction(
  tokenAccount: PublicKey,
  mint: PublicKey,
  owner: PublicKey,
  tokenProgramId: PublicKey = SPL_TOKEN_PROGRAM_ID
): TransactionInstruction {
  const data = new Uint8Array(33);
  data[0] = SPL_TOKEN_INITIALIZE_ACCOUNT3_TAG;
  data.set(owner.toBytes(), 1);

  return new TransactionInstruction({
    programId: tokenProgramId,
    keys: [
      { pubkey: tokenAccount, isSigner: false, isWritable: true },
      { pubkey: mint, isSigner: false, isWritable: false },
    ],
    data: Buffer.from(data),
  });
}

/**
 * Build a standard 9-byte SPL Token `Transfer` (tag 3) instruction for native deposits.
 * Zero extra dependencies (no @solana/spl-token required).
 *
 * Data layout (9 bytes): `[3 (u8), amount (u64 LE, 8 bytes)]`
 * Accounts (3): `[source (writable), destination (writable), owner (signer)]`
 */
export function createSplTransferInstruction(
  source: PublicKey,
  destination: PublicKey,
  owner: PublicKey,
  amount: bigint,
  tokenProgramId: PublicKey = SPL_TOKEN_PROGRAM_ID
): TransactionInstruction {
  const data = new Uint8Array(9);
  data[0] = SPL_TOKEN_TRANSFER_TAG;
  data.set(encodeU64Le(amount, "amount"), 1);

  return new TransactionInstruction({
    programId: tokenProgramId,
    keys: [
      { pubkey: source, isSigner: false, isWritable: true },
      { pubkey: destination, isSigner: false, isWritable: true },
      { pubkey: owner, isSigner: true, isWritable: false },
    ],
    data: Buffer.from(data),
  });
}

export interface BuildCreateVaultInstructionsParams {
  /** Vault owner / rent payer (must sign the transaction). */
  authority: PublicKey;
  /** SPL Token mint to store in the vault. */
  mint: PublicKey;
  /** Freshly generated Keypair public key for the 165-byte SPL Token account (must sign the transaction). */
  tokenAccount: PublicKey;
  /** Unlock slot: 0n = Standard Vault, > 0n = Timed Honeypot, U64_MAX = Permanent Honeypot. Defaults to 0n. */
  unlockSlot?: bigint;
  /** Rent-exempt lamports for the 165-byte SPL Token account. */
  rentLamports: number;
  /** Ratum program ID (defaults to RATUM_PROGRAM_ID). */
  programId?: PublicKey;
  /** SPL Token program ID (defaults to SPL_TOKEN_PROGRAM_ID). */
  tokenProgramId?: PublicKey;
  /** System program ID (defaults to SYSTEM_PROGRAM_ID). */
  systemProgramId?: PublicKey;
}

export interface CreateVaultInstructionsResult {
  /** Exact 3 atomic instructions: [createAccount(165B), InitializeAccount3(owner=vaultPda), Ratum::Init(unlockSlot)]. */
  instructions: [
    TransactionInstruction,
    TransactionInstruction,
    TransactionInstruction,
  ];
  /** Derived canonical Vault PDA. */
  vaultPda: PublicKey;
  /** Canonical PDA bump. */
  bump: number;
}

/**
 * Build the 3 atomic instructions required to create and initialize a Ratum vault
 * in a single transaction (preventing init front-running):
 *
 *   1. `SystemProgram.createAccount` (165 bytes, owned by SPL Token Program)
 *   2. SPL Token `InitializeAccount3` (`owner = vaultPda`, no delegate / close_authority)
 *   3. `Ratum::Init(unlockSlot)` (creates the 81-byte Vault PDA)
 */
export function buildCreateVaultInstructions(
  params: BuildCreateVaultInstructionsParams
): CreateVaultInstructionsResult {
  if (!Number.isSafeInteger(params.rentLamports) || params.rentLamports < 0) {
    throw new RangeError(
      `rentLamports must be a non-negative safe integer, got ${params.rentLamports}`
    );
  }

  const programId = params.programId ?? RATUM_PROGRAM_ID;
  const tokenProgramId = params.tokenProgramId ?? SPL_TOKEN_PROGRAM_ID;
  const systemProgramId = params.systemProgramId ?? SYSTEM_PROGRAM_ID;
  const unlockSlot = params.unlockSlot ?? 0n;

  const [vaultPda, bump] = deriveVaultPda(
    params.authority,
    params.tokenAccount,
    programId
  );

  const createTokenAccountIx = SystemProgram.createAccount({
    fromPubkey: params.authority,
    newAccountPubkey: params.tokenAccount,
    lamports: params.rentLamports,
    space: SPL_TOKEN_ACCOUNT_SIZE,
    programId: tokenProgramId,
  });

  const initTokenAccountIx = createInitializeTokenAccount3Instruction(
    params.tokenAccount,
    params.mint,
    vaultPda,
    tokenProgramId
  );

  const initVaultIx = createInitInstruction({
    authority: params.authority,
    tokenAccount: params.tokenAccount,
    unlockSlot,
    vaultPda,
    tokenProgramId,
    systemProgramId,
    programId,
  });

  return {
    instructions: [createTokenAccountIx, initTokenAccountIx, initVaultIx],
    vaultPda,
    bump,
  };
}

import { PublicKey } from "@solana/web3.js";
import {
  INIT_DATA_SIZE,
  INIT_DISCRIMINATOR,
  SPL_TOKEN_ACCOUNT_SIZE,
  U64_MAX,
  VAULT_DISCRIMINATOR,
  VAULT_SIZE,
  WITHDRAW_DATA_SIZE,
  WITHDRAW_DISCRIMINATOR,
} from "./constants.js";
import { RatumError, RatumErrorCode } from "./errors.js";

/** Decoded 81-byte Vault account (SPEC.md §2). */
export interface Vault {
  disc: bigint;
  authority: PublicKey;
  tokenAccount: PublicKey;
  unlockSlot: bigint;
  bump: number;
}

export type VaultInput = Omit<Vault, "disc"> & {
  disc?: bigint;
};

export interface InitArgs {
  unlockSlot: bigint;
}

export interface WithdrawArgs {
  amount: bigint;
}

export function assertU64(value: bigint, fieldName: string): void {
  if (value < 0n || value > U64_MAX) {
    throw new RangeError(`${fieldName} must be in [0, 2^64 - 1], got ${value}`);
  }
}

export function assertU8(value: number, fieldName: string): void {
  if (!Number.isInteger(value) || value < 0 || value > 255) {
    throw new RangeError(`${fieldName} must be an integer in [0, 255], got ${value}`);
  }
}

export function encodeU64Le(value: bigint, fieldName = "u64"): Uint8Array {
  assertU64(value, fieldName);
  const out = new Uint8Array(8);
  const view = new DataView(out.buffer, out.byteOffset, out.byteLength);
  view.setBigUint64(0, value, true);
  return out;
}

export function readU64Le(data: Uint8Array, offset: number): bigint {
  const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
  return view.getBigUint64(offset, true);
}

/**
 * Encode a Vault into its exact 81-byte binary layout (SPEC.md §2).
 */
export function encodeVault(state: VaultInput): Uint8Array {
  const disc = state.disc ?? VAULT_DISCRIMINATOR;
  assertU64(disc, "disc");
  assertU64(state.unlockSlot, "unlockSlot");
  assertU8(state.bump, "bump");

  const out = new Uint8Array(VAULT_SIZE);
  const view = new DataView(out.buffer, out.byteOffset, out.byteLength);

  view.setBigUint64(0, disc, true);
  out.set(state.authority.toBytes(), 8);
  out.set(state.tokenAccount.toBytes(), 40);
  view.setBigUint64(72, state.unlockSlot, true);
  out[80] = state.bump;

  return out;
}

/**
 * Decode an 81-byte Vault account buffer (SPEC.md §2).
 */
export function decodeVault(data: Uint8Array): Vault {
  if (data.byteLength !== VAULT_SIZE) {
    throw new RatumError(
      RatumErrorCode.BadVault,
      `expected ${VAULT_SIZE} bytes, got ${data.byteLength}`
    );
  }

  const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const disc = view.getBigUint64(0, true);
  if (disc !== VAULT_DISCRIMINATOR) {
    throw new RatumError(
      RatumErrorCode.BadVault,
      `invalid discriminator 0x${disc.toString(16)}`
    );
  }

  return {
    disc,
    authority: new PublicKey(data.subarray(8, 40)),
    tokenAccount: new PublicKey(data.subarray(40, 72)),
    unlockSlot: view.getBigUint64(72, true),
    bump: data[80],
  };
}

/**
 * Encode Init instruction data (16 bytes, SPEC.md §3.1).
 */
export function encodeInitData(args: InitArgs): Uint8Array {
  assertU64(args.unlockSlot, "unlockSlot");

  const out = new Uint8Array(INIT_DATA_SIZE);
  const view = new DataView(out.buffer, out.byteOffset, out.byteLength);

  view.setBigUint64(0, INIT_DISCRIMINATOR, true);
  view.setBigUint64(8, args.unlockSlot, true);

  return out;
}

/**
 * Decode Init instruction data (16 bytes).
 */
export function decodeInitData(data: Uint8Array): InitArgs {
  if (data.byteLength !== INIT_DATA_SIZE) {
    throw new RatumError(
      RatumErrorCode.BadData,
      `expected ${INIT_DATA_SIZE} bytes, got ${data.byteLength}`
    );
  }
  const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const disc = view.getBigUint64(0, true);
  if (disc !== INIT_DISCRIMINATOR) {
    throw new RatumError(
      RatumErrorCode.BadData,
      `expected VLTINIT2 discriminator, got 0x${disc.toString(16)}`
    );
  }
  return {
    unlockSlot: view.getBigUint64(8, true),
  };
}

/**
 * Encode Withdraw instruction data (16 bytes, SPEC.md §3.2).
 */
export function encodeWithdrawData(args: WithdrawArgs): Uint8Array {
  assertU64(args.amount, "amount");
  if (args.amount === 0n) {
    throw new RatumError(RatumErrorCode.BadData, "amount == 0");
  }

  const out = new Uint8Array(WITHDRAW_DATA_SIZE);
  const view = new DataView(out.buffer, out.byteOffset, out.byteLength);

  view.setBigUint64(0, WITHDRAW_DISCRIMINATOR, true);
  view.setBigUint64(8, args.amount, true);

  return out;
}

/**
 * Decode Withdraw instruction data (16 bytes).
 */
export function decodeWithdrawData(data: Uint8Array): WithdrawArgs {
  if (data.byteLength !== WITHDRAW_DATA_SIZE) {
    throw new RatumError(
      RatumErrorCode.BadData,
      `expected ${WITHDRAW_DATA_SIZE} bytes, got ${data.byteLength}`
    );
  }
  const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
  const disc = view.getBigUint64(0, true);
  if (disc !== WITHDRAW_DISCRIMINATOR) {
    throw new RatumError(
      RatumErrorCode.BadData,
      `expected WITHDRW2 discriminator, got 0x${disc.toString(16)}`
    );
  }
  const amount = view.getBigUint64(8, true);
  if (amount === 0n) {
    throw new RatumError(RatumErrorCode.BadData, "amount == 0");
  }
  return { amount };
}

/** Decoded subset of a 165-byte SPL Token Account relevant to Ratum pure storage. */
export interface SplTokenAccountInfo {
  mint: PublicKey;
  owner: PublicKey;
  amount: bigint;
  state: number;
  hasDelegate: boolean;
  hasCloseAuthority: boolean;
}

/**
 * Decode a 165-byte SPL Token Account buffer without depending on @solana/spl-token.
 */
export function decodeSplTokenAccount(data: Uint8Array): SplTokenAccountInfo {
  if (data.byteLength !== SPL_TOKEN_ACCOUNT_SIZE) {
    throw new RatumError(
      RatumErrorCode.BadToken,
      `expected ${SPL_TOKEN_ACCOUNT_SIZE}-byte SPL token account, got ${data.byteLength}`
    );
  }
  const view = new DataView(data.buffer, data.byteOffset, data.byteLength);
  return {
    mint: new PublicKey(data.subarray(0, 32)),
    owner: new PublicKey(data.subarray(32, 64)),
    amount: view.getBigUint64(64, true),
    state: data[108],
    hasDelegate: view.getUint32(72, true) !== 0,
    hasCloseAuthority: view.getUint32(129, true) !== 0,
  };
}

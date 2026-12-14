import { PublicKey } from "@solana/web3.js";

/** Default Ratum Program ID (base58). The on-chain program verifies ctx.programId dynamically. */
export const RATUM_PROGRAM_ID_STR = "raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe";
export const RATUM_PROGRAM_ID = new PublicKey(RATUM_PROGRAM_ID_STR);

/** SPL Token Program ID. */
export const SPL_TOKEN_PROGRAM_ID = new PublicKey(
  "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
);

/** System Program ID. */
export const SYSTEM_PROGRAM_ID = new PublicKey(
  "11111111111111111111111111111111"
);

/** Seed prefix for Vault PDA derivation: "vault" (ASCII bytes). */
export const VAULT_SEED = new Uint8Array([0x76, 0x61, 0x75, 0x6c, 0x74]);

/** Fixed byte size of the on-chain Vault account (SPEC.md §2). */
export const VAULT_SIZE = 81;

/** Standard SPL Token Account size in bytes. */
export const SPL_TOKEN_ACCOUNT_SIZE = 165;

/** SPL Token instruction tags (zero-dependency pure storage helpers). */
export const SPL_TOKEN_TRANSFER_TAG = 3;
export const SPL_TOKEN_INITIALIZE_ACCOUNT3_TAG = 18;

/** Instruction payload sizes in bytes (SPEC.md §3). */
export const INIT_DATA_SIZE = 16;
export const WITHDRAW_DATA_SIZE = 16;

/** Maximum unsigned 64-bit integer (used for permanent honeypot unlock_slot). */
export const U64_MAX = 0xffff_ffff_ffff_ffffn;

/** Account discriminator: b"RATUM002" as u64 LE. */
export const VAULT_DISCRIMINATOR = 0x3230304d55544152n;
export const VAULT_DISCRIMINATOR_BYTES = new Uint8Array([
  0x52, 0x41, 0x54, 0x55, 0x4d, 0x30, 0x30, 0x32,
]);
/** Base58 encoding of b"RATUM002" for RPC memcmp filters. */
export const VAULT_DISCRIMINATOR_BASE58 = "EkykNW7GXsF";

/** Init instruction discriminator: b"VLTINIT2" as u64 LE. */
export const INIT_DISCRIMINATOR = 0x3254494e49544c56n;
export const INIT_DISCRIMINATOR_BYTES = new Uint8Array([
  0x56, 0x4c, 0x54, 0x49, 0x4e, 0x49, 0x54, 0x32,
]);

/** Withdraw instruction discriminator: b"WITHDRW2" as u64 LE. */
export const WITHDRAW_DISCRIMINATOR = 0x3257524448544957n;
export const WITHDRAW_DISCRIMINATOR_BYTES = new Uint8Array([
  0x57, 0x49, 0x54, 0x48, 0x44, 0x52, 0x57, 0x32,
]);

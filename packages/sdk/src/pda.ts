import { PublicKey } from "@solana/web3.js";
import { VAULT_SEED, RATUM_PROGRAM_ID } from "./constants.js";

/**
 * Derive the canonical Vault PDA and bump (SPEC.md §2).
 * Seeds: ["vault", authority (32 bytes), token_account (32 bytes)]
 */
export function deriveVaultPda(
  authority: PublicKey,
  tokenAccount: PublicKey,
  programId: PublicKey = RATUM_PROGRAM_ID
): [PublicKey, number] {
  return PublicKey.findProgramAddressSync(
    [VAULT_SEED, authority.toBytes(), tokenAccount.toBytes()],
    programId
  );
}

/**
 * Build the signer seed array for a Vault PDA, including the canonical bump byte.
 */
export function getVaultSignerSeeds(
  authority: PublicKey,
  tokenAccount: PublicKey,
  bump: number
): Uint8Array[] {
  return [
    VAULT_SEED,
    authority.toBytes(),
    tokenAccount.toBytes(),
    new Uint8Array([bump]),
  ];
}

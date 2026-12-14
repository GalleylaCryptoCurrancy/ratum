import type { AccountInfo, Commitment, Connection } from "@solana/web3.js";
import { PublicKey } from "@solana/web3.js";
import {
  SPL_TOKEN_ACCOUNT_SIZE,
  SPL_TOKEN_PROGRAM_ID,
  VAULT_DISCRIMINATOR_BASE58,
  VAULT_SIZE,
  RATUM_PROGRAM_ID,
} from "./constants.js";
import { decodeSplTokenAccount, decodeVault, type Vault } from "./layout.js";

/** Decoded 81-byte Vault enriched with its PDA address and live SPL Token account state. */
export interface VaultWithBalance extends Vault {
  /** Vault PDA address. */
  address: PublicKey;
  /** SPL Token mint stored in `tokenAccount`, or null if the token account is missing/unreadable. */
  mint: PublicKey | null;
  /** Live raw SPL Token balance (in base units) held by `tokenAccount`. */
  balance: bigint;
}

const MAX_MULTIPLE_ACCOUNTS = 100;

function extractTokenMintAndBalance(
  tokenAccountInfo: AccountInfo<Buffer> | null
): { mint: PublicKey | null; balance: bigint } {
  if (
    !tokenAccountInfo ||
    !tokenAccountInfo.owner.equals(SPL_TOKEN_PROGRAM_ID) ||
    tokenAccountInfo.data.byteLength !== SPL_TOKEN_ACCOUNT_SIZE
  ) {
    return { mint: null, balance: 0n };
  }
  const decoded = decodeSplTokenAccount(tokenAccountInfo.data);
  return { mint: decoded.mint, balance: decoded.amount };
}

/**
 * Fetch and decode an 81-byte Vault account along with the live SPL Token
 * balance and mint from its associated `tokenAccount`.
 *
 * Returns `null` if no account exists at `vaultPda`.
 */
export async function fetchVault(
  connection: Connection,
  vaultPda: PublicKey,
  commitment?: Commitment
): Promise<VaultWithBalance | null> {
  const vaultInfo = await connection.getAccountInfo(vaultPda, commitment);
  if (!vaultInfo) {
    return null;
  }

  const vault = decodeVault(vaultInfo.data);
  const tokenInfo = await connection.getAccountInfo(
    vault.tokenAccount,
    commitment
  );
  const { mint, balance } = extractTokenMintAndBalance(tokenInfo);

  return {
    address: vaultPda,
    ...vault,
    mint,
    balance,
  };
}

/**
 * Discover all Ratum vaults owned by `authority` using `getProgramAccounts`
 * (`dataSize: 81`, `memcmp` at offset 0 = `RATUM002`, `memcmp` at offset 8 = `authority`)
 * and batch-fetch live SPL Token balances and mints for every discovered vault.
 */
export async function fetchVaultsByAuthority(
  connection: Connection,
  authority: PublicKey,
  programId: PublicKey = RATUM_PROGRAM_ID,
  commitment?: Commitment
): Promise<VaultWithBalance[]> {
  const accounts = await connection.getProgramAccounts(programId, {
    commitment,
    filters: [
      { dataSize: VAULT_SIZE },
      { memcmp: { offset: 0, bytes: VAULT_DISCRIMINATOR_BASE58 } },
      { memcmp: { offset: 8, bytes: authority.toBase58() } },
    ],
  });

  if (accounts.length === 0) {
    return [];
  }

  const decodedVaults = accounts.map(({ pubkey, account }) => ({
    address: pubkey,
    vault: decodeVault(account.data),
  }));

  const tokenPubkeys = decodedVaults.map((entry) => entry.vault.tokenAccount);
  const tokenInfos: Array<AccountInfo<Buffer> | null> = [];

  for (let i = 0; i < tokenPubkeys.length; i += MAX_MULTIPLE_ACCOUNTS) {
    const chunk = tokenPubkeys.slice(i, i + MAX_MULTIPLE_ACCOUNTS);
    const chunkInfos = await connection.getMultipleAccountsInfo(
      chunk,
      commitment
    );
    tokenInfos.push(...chunkInfos);
  }

  return decodedVaults.map((entry, idx) => {
    const { mint, balance } = extractTokenMintAndBalance(
      tokenInfos[idx] ?? null
    );
    return {
      address: entry.address,
      ...entry.vault,
      mint,
      balance,
    };
  });
}

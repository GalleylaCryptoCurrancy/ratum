import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import {
  type AccountInfo,
  type Connection,
  Keypair,
  PublicKey,
  SystemInstruction,
} from "@solana/web3.js";
import { describe, expect, it, vi } from "vitest";
import {
  buildCreateVaultInstructions,
  createInitializeTokenAccount3Instruction,
  createInitInstruction,
  createSplTransferInstruction,
  createWithdrawInstruction,
  decodeInitData,
  decodeSplTokenAccount,
  decodeVault,
  decodeWithdrawData,
  deriveVaultPda,
  encodeInitData,
  encodeU64Le,
  encodeVault,
  encodeWithdrawData,
  fetchVault,
  fetchVaultsByAuthority,
  getVaultSignerSeeds,
  INIT_DATA_SIZE,
  INIT_DISCRIMINATOR,
  INIT_DISCRIMINATOR_BYTES,
  parseRatumErrorCode,
  parseRatumErrorFromLogs,
  readU64Le,
  SPL_TOKEN_ACCOUNT_SIZE,
  SPL_TOKEN_INITIALIZE_ACCOUNT3_TAG,
  SPL_TOKEN_PROGRAM_ID,
  SPL_TOKEN_TRANSFER_TAG,
  SYSTEM_PROGRAM_ID,
  U64_MAX,
  VAULT_DISCRIMINATOR,
  VAULT_DISCRIMINATOR_BASE58,
  VAULT_DISCRIMINATOR_BYTES,
  VAULT_SIZE,
  RATUM_ERROR_MESSAGES,
  RATUM_PROGRAM_ID,
  RatumError,
  RatumErrorCode,
  WITHDRAW_DATA_SIZE,
  WITHDRAW_DISCRIMINATOR,
  WITHDRAW_DISCRIMINATOR_BYTES,
} from "../src/index.js";

describe("constants & discriminators", () => {
  it("matches exact ASCII and u64 LE discriminators from SPEC.md v0.2", () => {
    const decodeAscii = (b: Uint8Array) => new TextDecoder().decode(b);

    expect(decodeAscii(VAULT_DISCRIMINATOR_BYTES)).toBe("RATUM002");
    expect(readU64Le(VAULT_DISCRIMINATOR_BYTES, 0)).toBe(VAULT_DISCRIMINATOR);
    expect(VAULT_DISCRIMINATOR).toBe(0x3230304d55544152n);

    expect(decodeAscii(INIT_DISCRIMINATOR_BYTES)).toBe("VLTINIT2");
    expect(readU64Le(INIT_DISCRIMINATOR_BYTES, 0)).toBe(INIT_DISCRIMINATOR);
    expect(INIT_DISCRIMINATOR).toBe(0x3254494e49544c56n);

    expect(decodeAscii(WITHDRAW_DISCRIMINATOR_BYTES)).toBe("WITHDRW2");
    expect(readU64Le(WITHDRAW_DISCRIMINATOR_BYTES, 0)).toBe(WITHDRAW_DISCRIMINATOR);
    expect(WITHDRAW_DISCRIMINATOR).toBe(0x3257524448544957n);
  });

  it("matches canonical program IDs", () => {
    expect(RATUM_PROGRAM_ID.toBase58()).toBe("raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe");
    expect(SPL_TOKEN_PROGRAM_ID.toBase58()).toBe("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
    expect(SYSTEM_PROGRAM_ID.toBase58()).toBe("11111111111111111111111111111111");
  });
});

describe("Vault 81-byte layout", () => {
  it("encodes and decodes Standard vault with exact field offsets", () => {
    const authority = Keypair.generate().publicKey;
    const tokenAccount = Keypair.generate().publicKey;
    const unlockSlot = 0n;
    const bump = 253;

    const bytes = encodeVault({
      authority,
      tokenAccount,
      unlockSlot,
      bump,
    });

    expect(bytes.byteLength).toBe(VAULT_SIZE);
    expect(bytes.byteLength).toBe(81);

    expect(bytes.subarray(0, 8)).toEqual(VAULT_DISCRIMINATOR_BYTES);
    expect(bytes.subarray(8, 40)).toEqual(authority.toBytes());
    expect(bytes.subarray(40, 72)).toEqual(tokenAccount.toBytes());
    expect(readU64Le(bytes, 72)).toBe(0n);
    expect(bytes[80]).toBe(253);

    const decoded = decodeVault(bytes);
    expect(decoded.disc).toBe(VAULT_DISCRIMINATOR);
    expect(decoded.authority.equals(authority)).toBe(true);
    expect(decoded.tokenAccount.equals(tokenAccount)).toBe(true);
    expect(decoded.unlockSlot).toBe(0n);
    expect(decoded.bump).toBe(253);
  });

  it("encodes and decodes permanent honeypot with u64::MAX unlock_slot", () => {
    const authority = Keypair.generate().publicKey;
    const tokenAccount = Keypair.generate().publicKey;

    const bytes = encodeVault({
      authority,
      tokenAccount,
      unlockSlot: U64_MAX,
      bump: 255,
    });

    const decoded = decodeVault(bytes);
    expect(decoded.unlockSlot).toBe(U64_MAX);
    expect(decoded.bump).toBe(255);
  });

  it("rejects wrong length and bad discriminator", () => {
    expect(() => decodeVault(new Uint8Array(80))).toThrow(RatumError);
    expect(() => decodeVault(new Uint8Array(82))).toThrow(RatumError);

    const valid = encodeVault({
      authority: Keypair.generate().publicKey,
      tokenAccount: Keypair.generate().publicKey,
      unlockSlot: 0n,
      bump: 250,
    });

    const badDisc = new Uint8Array(valid);
    badDisc[0] ^= 0xff;
    try {
      decodeVault(badDisc);
      expect.unreachable("should throw BadVault");
    } catch (err) {
      expect(err).toBeInstanceOf(RatumError);
      expect((err as RatumError).code).toBe(RatumErrorCode.BadVault);
    }
  });
});

describe("PDA derivation", () => {
  it("derives deterministic canonical PDA matching createProgramAddressSync", () => {
    const authority = Keypair.generate().publicKey;
    const tokenAccount = Keypair.generate().publicKey;

    const [pda, bump] = deriveVaultPda(authority, tokenAccount);
    const seeds = getVaultSignerSeeds(authority, tokenAccount, bump);
    const recreated = PublicKey.createProgramAddressSync(seeds, RATUM_PROGRAM_ID);

    expect(pda.equals(recreated)).toBe(true);
    expect(PublicKey.isOnCurve(pda.toBytes())).toBe(false);

    // Distinct token accounts produce distinct PDAs
    const otherTokenAccount = Keypair.generate().publicKey;
    const [pda2] = deriveVaultPda(authority, otherTokenAccount);
    expect(pda.equals(pda2)).toBe(false);

    // Custom programId produces distinct PDA
    const customProgram = Keypair.generate().publicKey;
    const [pdaCustom] = deriveVaultPda(authority, tokenAccount, customProgram);
    expect(pda.equals(pdaCustom)).toBe(false);
  });
});

describe("Instruction payloads & builders", () => {
  it("builds Init instruction with exact 16-byte payload and 5 accounts", () => {
    const authority = Keypair.generate().publicKey;
    const tokenAccount = Keypair.generate().publicKey;
    const unlockSlot = 999_000_000n;

    const ix = createInitInstruction({
      authority,
      tokenAccount,
      unlockSlot,
    });

    expect(ix.programId.equals(RATUM_PROGRAM_ID)).toBe(true);
    expect(ix.data.byteLength).toBe(INIT_DATA_SIZE);
    expect(ix.data.byteLength).toBe(16);
    expect(Uint8Array.from(ix.data.subarray(0, 8))).toEqual(INIT_DISCRIMINATOR_BYTES);
    expect(Uint8Array.from(ix.data.subarray(8, 16))).toEqual(encodeU64Le(unlockSlot));

    const decoded = decodeInitData(ix.data);
    expect(decoded).toEqual({ unlockSlot });

    const [expectedPda] = deriveVaultPda(authority, tokenAccount);
    expect(ix.keys).toHaveLength(5);
    expect(ix.keys[0]).toEqual({ pubkey: authority, isSigner: true, isWritable: true });
    expect(ix.keys[1]).toEqual({ pubkey: expectedPda, isSigner: false, isWritable: true });
    expect(ix.keys[2]).toEqual({ pubkey: tokenAccount, isSigner: false, isWritable: false });
    expect(ix.keys[3]).toEqual({ pubkey: SPL_TOKEN_PROGRAM_ID, isSigner: false, isWritable: false });
    expect(ix.keys[4]).toEqual({ pubkey: SYSTEM_PROGRAM_ID, isSigner: false, isWritable: false });
  });

  it("builds Withdraw instruction with exact 16-byte payload and 5 accounts", () => {
    const authority = Keypair.generate().publicKey;
    const vaultPda = Keypair.generate().publicKey;
    const tokenAccount = Keypair.generate().publicKey;
    const destTokenAccount = Keypair.generate().publicKey;
    const amount = 2_500_000n;

    const ix = createWithdrawInstruction({
      authority,
      vaultPda,
      tokenAccount,
      destTokenAccount,
      amount,
    });

    expect(ix.data.byteLength).toBe(WITHDRAW_DATA_SIZE);
    expect(ix.data.byteLength).toBe(16);
    expect(Uint8Array.from(ix.data.subarray(0, 8))).toEqual(WITHDRAW_DISCRIMINATOR_BYTES);
    expect(decodeWithdrawData(ix.data)).toEqual({ amount });

    expect(ix.keys).toHaveLength(5);
    expect(ix.keys[0]).toEqual({ pubkey: authority, isSigner: true, isWritable: false });
    expect(ix.keys[1]).toEqual({ pubkey: vaultPda, isSigner: false, isWritable: false });
    expect(ix.keys[2]).toEqual({ pubkey: tokenAccount, isSigner: false, isWritable: true });
    expect(ix.keys[3]).toEqual({ pubkey: destTokenAccount, isSigner: false, isWritable: true });
    expect(ix.keys[4]).toEqual({ pubkey: SPL_TOKEN_PROGRAM_ID, isSigner: false, isWritable: false });
  });

  it("rejects zero amount in Withdraw encoder and bad lengths in decoders", () => {
    expect(() => encodeWithdrawData({ amount: 0n })).toThrow(RatumError);
    expect(() => decodeInitData(new Uint8Array(15))).toThrow(RatumError);
    expect(() => decodeWithdrawData(new Uint8Array(15))).toThrow(RatumError);
    expect(encodeInitData({ unlockSlot: 0n }).byteLength).toBe(16);
  });
});

describe("Error codes & IDL consistency", () => {
  it("covers all 8 error codes 6000-6007 and parses Solana logs", () => {
    for (let code = 6000; code <= 6007; code++) {
      const err = parseRatumErrorCode(code);
      expect(err).not.toBeNull();
      expect(err!.code).toBe(code);
      expect(RATUM_ERROR_MESSAGES[code as RatumErrorCode]).toBeTruthy();
    }
    expect(parseRatumErrorCode(5999)).toBeNull();
    expect(parseRatumErrorCode(6008)).toBeNull();

    // 6005 = 0x1775 (Locked)
    const parsedHex = parseRatumErrorFromLogs([
      "Program raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe invoke [1]",
      "Program raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe failed: custom program error: 0x1775",
    ]);
    expect(parsedHex?.code).toBe(RatumErrorCode.Locked);

    const parsedDec = parseRatumErrorFromLogs(["InstructionError(0, Custom(6004))"]);
    expect(parsedDec?.code).toBe(RatumErrorCode.Unauthorized);
  });

  it("matches idl/ratum.json discriminators, sizes, and error codes", () => {
    const idlPath = resolve(process.cwd(), "../../idl/ratum.json");
    const idl = JSON.parse(readFileSync(idlPath, "utf8"));

    expect(idl.address).toBe(RATUM_PROGRAM_ID.toBase58());
    expect(idl.accounts[0].size).toBe(VAULT_SIZE);
    expect(idl.accounts[0].discriminator).toEqual(Array.from(VAULT_DISCRIMINATOR_BYTES));

    expect(idl.instructions).toHaveLength(2);
    const ixByName = Object.fromEntries(
      idl.instructions.map((ix: { name: string }) => [ix.name, ix])
    );
    expect(ixByName.init.discriminator).toEqual(Array.from(INIT_DISCRIMINATOR_BYTES));
    expect(ixByName.init.data_size).toBe(INIT_DATA_SIZE);
    expect(ixByName.withdraw.discriminator).toEqual(Array.from(WITHDRAW_DISCRIMINATOR_BYTES));
    expect(ixByName.withdraw.data_size).toBe(WITHDRAW_DATA_SIZE);

    expect(idl.errors).toHaveLength(8);
    for (const err of idl.errors) {
      expect(RatumErrorCode[err.code]).toBe(err.name);
      expect(RATUM_ERROR_MESSAGES[err.code as RatumErrorCode]).toBe(err.msg);
    }
  });
});

function makeSplTokenAccountData(params: {
  mint: PublicKey;
  owner: PublicKey;
  amount: bigint;
  state?: number;
  hasDelegate?: boolean;
  hasCloseAuthority?: boolean;
}): Buffer {
  const buf = Buffer.alloc(SPL_TOKEN_ACCOUNT_SIZE);
  buf.set(params.mint.toBytes(), 0);
  buf.set(params.owner.toBytes(), 32);
  buf.writeBigUInt64LE(params.amount, 64);
  if (params.hasDelegate) {
    buf.writeUInt32LE(1, 72);
  }
  buf[108] = params.state ?? 1;
  if (params.hasCloseAuthority) {
    buf.writeUInt32LE(1, 129);
  }
  return buf;
}

describe("Pure-storage SPL Token & atomic vault creation helpers", () => {
  it("encodes SPL Token InitializeAccount3 (tag 18, 33 bytes, 2 accounts)", () => {
    const tokenAccount = Keypair.generate().publicKey;
    const mint = Keypair.generate().publicKey;
    const owner = Keypair.generate().publicKey;

    const ix = createInitializeTokenAccount3Instruction(tokenAccount, mint, owner);

    expect(ix.programId.equals(SPL_TOKEN_PROGRAM_ID)).toBe(true);
    expect(ix.data.byteLength).toBe(33);
    expect(ix.data[0]).toBe(SPL_TOKEN_INITIALIZE_ACCOUNT3_TAG);
    expect(ix.data[0]).toBe(18);
    expect(Uint8Array.from(ix.data.subarray(1, 33))).toEqual(owner.toBytes());

    expect(ix.keys).toEqual([
      { pubkey: tokenAccount, isSigner: false, isWritable: true },
      { pubkey: mint, isSigner: false, isWritable: false },
    ]);
  });

  it("encodes SPL Token Transfer (tag 3, 9 bytes, 3 accounts) and validates amount", () => {
    const source = Keypair.generate().publicKey;
    const destination = Keypair.generate().publicKey;
    const owner = Keypair.generate().publicKey;
    const amount = 42_000_000n;

    const ix = createSplTransferInstruction(source, destination, owner, amount);

    expect(ix.programId.equals(SPL_TOKEN_PROGRAM_ID)).toBe(true);
    expect(ix.data.byteLength).toBe(9);
    expect(ix.data[0]).toBe(SPL_TOKEN_TRANSFER_TAG);
    expect(ix.data[0]).toBe(3);
    expect(readU64Le(ix.data, 1)).toBe(amount);

    expect(ix.keys).toEqual([
      { pubkey: source, isSigner: false, isWritable: true },
      { pubkey: destination, isSigner: false, isWritable: true },
      { pubkey: owner, isSigner: true, isWritable: false },
    ]);

    const maxIx = createSplTransferInstruction(source, destination, owner, U64_MAX);
    expect(readU64Le(maxIx.data, 1)).toBe(U64_MAX);

    expect(() =>
      createSplTransferInstruction(source, destination, owner, -1n)
    ).toThrow(RangeError);
    expect(() =>
      createSplTransferInstruction(source, destination, owner, U64_MAX + 1n)
    ).toThrow(RangeError);
  });

  it("builds exact 3 atomic instructions for buildCreateVaultInstructions", () => {
    const authority = Keypair.generate().publicKey;
    const mint = Keypair.generate().publicKey;
    const tokenAccount = Keypair.generate().publicKey;
    const customProgram = Keypair.generate().publicKey;
    const unlockSlot = 123_456_789n;
    const rentLamports = 2_039_280;

    const { instructions, vaultPda, bump } = buildCreateVaultInstructions({
      authority,
      mint,
      tokenAccount,
      unlockSlot,
      rentLamports,
      programId: customProgram,
    });

    const [expectedPda, expectedBump] = deriveVaultPda(
      authority,
      tokenAccount,
      customProgram
    );
    expect(vaultPda.equals(expectedPda)).toBe(true);
    expect(bump).toBe(expectedBump);
    expect(instructions).toHaveLength(3);

    // 1. SystemProgram.createAccount(165 bytes, owned by SPL Token Program)
    const [createIx, initTokenIx, initVaultIx] = instructions;
    expect(createIx.programId.equals(SYSTEM_PROGRAM_ID)).toBe(true);
    expect(createIx.keys).toEqual([
      { pubkey: authority, isSigner: true, isWritable: true },
      { pubkey: tokenAccount, isSigner: true, isWritable: true },
    ]);
    const decodedCreate = SystemInstruction.decodeCreateAccount(createIx);
    expect(decodedCreate.fromPubkey.equals(authority)).toBe(true);
    expect(decodedCreate.newAccountPubkey.equals(tokenAccount)).toBe(true);
    expect(decodedCreate.lamports).toBe(rentLamports);
    expect(decodedCreate.space).toBe(SPL_TOKEN_ACCOUNT_SIZE);
    expect(decodedCreate.programId.equals(SPL_TOKEN_PROGRAM_ID)).toBe(true);

    // 2. SPL Token InitializeAccount3(owner = vaultPda)
    expect(initTokenIx.programId.equals(SPL_TOKEN_PROGRAM_ID)).toBe(true);
    expect(initTokenIx.data.byteLength).toBe(33);
    expect(initTokenIx.data[0]).toBe(18);
    expect(new PublicKey(initTokenIx.data.subarray(1, 33)).equals(vaultPda)).toBe(
      true
    );
    expect(initTokenIx.keys).toEqual([
      { pubkey: tokenAccount, isSigner: false, isWritable: true },
      { pubkey: mint, isSigner: false, isWritable: false },
    ]);

    // 3. Ratum::Init(unlockSlot)
    expect(initVaultIx.programId.equals(customProgram)).toBe(true);
    expect(decodeInitData(initVaultIx.data)).toEqual({ unlockSlot });
    expect(initVaultIx.keys).toEqual([
      { pubkey: authority, isSigner: true, isWritable: true },
      { pubkey: vaultPda, isSigner: false, isWritable: true },
      { pubkey: tokenAccount, isSigner: false, isWritable: false },
      { pubkey: SPL_TOKEN_PROGRAM_ID, isSigner: false, isWritable: false },
      { pubkey: SYSTEM_PROGRAM_ID, isSigner: false, isWritable: false },
    ]);

    // Default unlockSlot = 0n (Standard Vault) and invalid rentLamports rejected
    const standard = buildCreateVaultInstructions({
      authority,
      mint,
      tokenAccount,
      rentLamports,
    });
    expect(decodeInitData(standard.instructions[2].data)).toEqual({
      unlockSlot: 0n,
    });
    expect(() =>
      buildCreateVaultInstructions({
        authority,
        mint,
        tokenAccount,
        rentLamports: -1,
      })
    ).toThrow(RangeError);
  });

  it("decodes 165-byte SPL Token Account and rejects invalid lengths", () => {
    const mint = Keypair.generate().publicKey;
    const owner = Keypair.generate().publicKey;
    const raw = makeSplTokenAccountData({
      mint,
      owner,
      amount: 9_876_543_210n,
      state: 1,
      hasDelegate: false,
      hasCloseAuthority: true,
    });

    const decoded = decodeSplTokenAccount(raw);
    expect(decoded.mint.equals(mint)).toBe(true);
    expect(decoded.owner.equals(owner)).toBe(true);
    expect(decoded.amount).toBe(9_876_543_210n);
    expect(decoded.state).toBe(1);
    expect(decoded.hasDelegate).toBe(false);
    expect(decoded.hasCloseAuthority).toBe(true);

    expect(() => decodeSplTokenAccount(new Uint8Array(164))).toThrow(RatumError);
  });
});

describe("RPC vault readers (fetchVault & fetchVaultsByAuthority)", () => {
  it("encodes VAULT_DISCRIMINATOR_BASE58 matching RATUM002 bytes", () => {
    const ALPHABET =
      "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let num = 0n;
    for (const ch of VAULT_DISCRIMINATOR_BASE58) {
      num = num * 58n + BigInt(ALPHABET.indexOf(ch));
    }
    const decoded: number[] = [];
    while (num > 0n) {
      decoded.unshift(Number(num & 0xffn));
      num >>= 8n;
    }
    expect(Uint8Array.from(decoded)).toEqual(VAULT_DISCRIMINATOR_BYTES);
  });

  it("fetchVault decodes 81-byte Vault + live SPL token mint & balance", async () => {
    const authority = Keypair.generate().publicKey;
    const tokenAccount = Keypair.generate().publicKey;
    const mint = Keypair.generate().publicKey;
    const [vaultPda, bump] = deriveVaultPda(authority, tokenAccount);

    const vaultData = Buffer.from(
      encodeVault({
        authority,
        tokenAccount,
        unlockSlot: 555_000n,
        bump,
      })
    );
    const tokenData = makeSplTokenAccountData({
      mint,
      owner: vaultPda,
      amount: 123_456_789n,
    });

    const getAccountInfo = vi.fn(async (pubkey: PublicKey) => {
      if (pubkey.equals(vaultPda)) {
        return {
          data: vaultData,
          executable: false,
          lamports: 1_461_600,
          owner: RATUM_PROGRAM_ID,
        } satisfies AccountInfo<Buffer>;
      }
      if (pubkey.equals(tokenAccount)) {
        return {
          data: tokenData,
          executable: false,
          lamports: 2_039_280,
          owner: SPL_TOKEN_PROGRAM_ID,
        } satisfies AccountInfo<Buffer>;
      }
      return null;
    });

    const mockConn = { getAccountInfo } as unknown as Connection;

    const result = await fetchVault(mockConn, vaultPda);
    expect(result).not.toBeNull();
    expect(result!.address.equals(vaultPda)).toBe(true);
    expect(result!.authority.equals(authority)).toBe(true);
    expect(result!.tokenAccount.equals(tokenAccount)).toBe(true);
    expect(result!.unlockSlot).toBe(555_000n);
    expect(result!.bump).toBe(bump);
    expect(result!.mint?.equals(mint)).toBe(true);
    expect(result!.balance).toBe(123_456_789n);

    const missing = await fetchVault(mockConn, Keypair.generate().publicKey);
    expect(missing).toBeNull();
  });

  it("fetchVaultsByAuthority filters by size 81 + RATUM002 + authority and batch-fetches balances", async () => {
    const authority = Keypair.generate().publicKey;
    const customProgram = Keypair.generate().publicKey;

    const tokenAccount1 = Keypair.generate().publicKey;
    const mint1 = Keypair.generate().publicKey;
    const [vaultPda1, bump1] = deriveVaultPda(
      authority,
      tokenAccount1,
      customProgram
    );

    const tokenAccount2 = Keypair.generate().publicKey;
    const mint2 = Keypair.generate().publicKey;
    const [vaultPda2, bump2] = deriveVaultPda(
      authority,
      tokenAccount2,
      customProgram
    );

    const getProgramAccounts = vi.fn(async () => [
      {
        pubkey: vaultPda1,
        account: {
          data: Buffer.from(
            encodeVault({
              authority,
              tokenAccount: tokenAccount1,
              unlockSlot: 0n,
              bump: bump1,
            })
          ),
          executable: false,
          lamports: 1_461_600,
          owner: customProgram,
        },
      },
      {
        pubkey: vaultPda2,
        account: {
          data: Buffer.from(
            encodeVault({
              authority,
              tokenAccount: tokenAccount2,
              unlockSlot: U64_MAX,
              bump: bump2,
            })
          ),
          executable: false,
          lamports: 1_461_600,
          owner: customProgram,
        },
      },
    ]);

    const getMultipleAccountsInfo = vi.fn(async () => [
      {
        data: makeSplTokenAccountData({
          mint: mint1,
          owner: vaultPda1,
          amount: 1_000_000n,
        }),
        executable: false,
        lamports: 2_039_280,
        owner: SPL_TOKEN_PROGRAM_ID,
      },
      {
        data: makeSplTokenAccountData({
          mint: mint2,
          owner: vaultPda2,
          amount: 5_000_000_000n,
        }),
        executable: false,
        lamports: 2_039_280,
        owner: SPL_TOKEN_PROGRAM_ID,
      },
    ]);

    const mockConn = {
      getProgramAccounts,
      getMultipleAccountsInfo,
    } as unknown as Connection;

    const vaults = await fetchVaultsByAuthority(
      mockConn,
      authority,
      customProgram
    );

    expect(getProgramAccounts).toHaveBeenCalledWith(customProgram, {
      commitment: undefined,
      filters: [
        { dataSize: VAULT_SIZE },
        { memcmp: { offset: 0, bytes: VAULT_DISCRIMINATOR_BASE58 } },
        { memcmp: { offset: 8, bytes: authority.toBase58() } },
      ],
    });
    expect(getMultipleAccountsInfo).toHaveBeenCalledTimes(1);

    expect(vaults).toHaveLength(2);
    expect(vaults[0].address.equals(vaultPda1)).toBe(true);
    expect(vaults[0].mint?.equals(mint1)).toBe(true);
    expect(vaults[0].balance).toBe(1_000_000n);
    expect(vaults[0].unlockSlot).toBe(0n);

    expect(vaults[1].address.equals(vaultPda2)).toBe(true);
    expect(vaults[1].mint?.equals(mint2)).toBe(true);
    expect(vaults[1].balance).toBe(5_000_000_000n);
    expect(vaults[1].unlockSlot).toBe(U64_MAX);

    // Empty authority returns [] without calling getMultipleAccountsInfo
    const emptyConn = {
      getProgramAccounts: vi.fn(async () => []),
      getMultipleAccountsInfo: vi.fn(),
    } as unknown as Connection;
    const none = await fetchVaultsByAuthority(emptyConn, authority);
    expect(none).toEqual([]);
    expect(emptyConn.getMultipleAccountsInfo).not.toHaveBeenCalled();
  });
});

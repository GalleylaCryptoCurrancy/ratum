/** Custom on-chain error codes defined in SPEC.md §4 (6000-6007). */
export enum RatumErrorCode {
  BadData = 6000,
  BadPda = 6001,
  AlreadyInit = 6002,
  BadVault = 6003,
  Unauthorized = 6004,
  Locked = 6005,
  BadToken = 6006,
  BadProgram = 6007,
}

export const RATUM_ERROR_MESSAGES: Record<RatumErrorCode, string> = {
  [RatumErrorCode.BadData]:
    "Wrong instruction data length, unknown discriminator, or amount == 0",
  [RatumErrorCode.BadPda]: "PDA does not match canonical derivation",
  [RatumErrorCode.AlreadyInit]: "vault_pda is already initialized",
  [RatumErrorCode.BadVault]: "Wrong vault owner, length != 81, or bad discriminator",
  [RatumErrorCode.Unauthorized]: "Missing signer or authority != vault.authority",
  [RatumErrorCode.Locked]: "clock.slot < vault.unlock_slot",
  [RatumErrorCode.BadToken]:
    "Token account mismatch, backdoor delegate/close_authority, dest == src, or insufficient balance",
  [RatumErrorCode.BadProgram]: "Wrong SPL Token or System program ID",
};

export class RatumError extends Error {
  public readonly code: RatumErrorCode;
  public readonly errorName: string;

  constructor(code: RatumErrorCode, detail?: string) {
    const errorName = RatumErrorCode[code] ?? `Unknown(${code})`;
    const baseMsg = RATUM_ERROR_MESSAGES[code] ?? "Unknown Ratum error";
    const fullMsg = detail
      ? `RatumError [${code} ${errorName}]: ${baseMsg} (${detail})`
      : `RatumError [${code} ${errorName}]: ${baseMsg}`;
    super(fullMsg);
    this.name = "RatumError";
    this.code = code;
    this.errorName = errorName;
  }
}

export function isRatumErrorCode(code: number): code is RatumErrorCode {
  return (
    Number.isInteger(code) &&
    code >= RatumErrorCode.BadData &&
    code <= RatumErrorCode.BadProgram
  );
}

export function parseRatumErrorCode(code: number): RatumError | null {
  if (!isRatumErrorCode(code)) {
    return null;
  }
  return new RatumError(code);
}

/**
 * Parse a Ratum custom program error from Solana transaction logs.
 * Recognizes standard SVM error log formats like "custom program error: 0x1775".
 */
export function parseRatumErrorFromLogs(logs: readonly string[]): RatumError | null {
  const hexPattern = /custom program error:\s*0x([0-9a-fA-F]+)/;
  const decPattern = /Custom\((\d+)\)/;
  for (const line of logs) {
    const hexMatch = hexPattern.exec(line);
    if (hexMatch) {
      const code = parseInt(hexMatch[1], 16);
      const parsed = parseRatumErrorCode(code);
      if (parsed) return parsed;
    }
    const decMatch = decPattern.exec(line);
    if (decMatch) {
      const code = parseInt(decMatch[1], 10);
      const parsed = parseRatumErrorCode(code);
      if (parsed) return parsed;
    }
  }
  return null;
}

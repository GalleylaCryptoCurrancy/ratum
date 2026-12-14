use std::path::PathBuf;
use std::str::FromStr;

use litesvm::types::FailedTransactionMetadata;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use spl_token_interface::state::{Account as TokenAccount, AccountState, Mint};

pub const DEFAULT_PROGRAM_ID_STR: &str = "raTm2F2agsf3k66D9daJbbF65LcdYvopt166dasnWGe";

pub const SPL_TOKEN_PROGRAM_ID: Pubkey = spl_token_interface::ID;
pub const SYSTEM_PROGRAM_ID: Pubkey = solana_sdk_ids::system_program::ID;

pub const VAULT_LEN: usize = 81;
pub const VAULT_DISC: u64 = 0x3230_304d_5554_4152; // b"RATUM002"

pub const DISC_INIT: u64 = 0x3254_494e_4954_4c56; // b"VLTINIT2"
pub const DISC_WITHDRAW: u64 = 0x3257_5244_4854_4957; // b"WITHDRW2"

pub const ERR_BAD_DATA: u32 = 6000;
pub const ERR_BAD_PDA: u32 = 6001;
pub const ERR_ALREADY_INIT: u32 = 6002;
pub const ERR_BAD_VAULT: u32 = 6003;
pub const ERR_UNAUTHORIZED: u32 = 6004;
pub const ERR_LOCKED: u32 = 6005;
pub const ERR_BAD_TOKEN: u32 = 6006;
pub const ERR_BAD_PROGRAM: u32 = 6007;

pub fn default_program_id() -> Pubkey {
    Pubkey::from_str(DEFAULT_PROGRAM_ID_STR).expect("valid default Ratum program id")
}

pub fn ratum_so_path() -> PathBuf {
    if let Ok(p) = std::env::var("RATUM_SO") {
        return PathBuf::from(p);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../build/ratum.so")
}

/// LiteSVM configured with Solana mainnet features (including sBPF v3 and SIMD-0449).
pub fn mainnet_svm() -> LiteSVM {
    let mut features = LiteSVM::mainnet_feature_set();
    features.activate(
        &agave_feature_set::direct_account_pointers_in_program_input::ID,
        476_064_000,
    );
    LiteSVM::new().with_feature_set(features)
}

/// Create a LiteSVM instance with `build/ratum.so` loaded at `program_id`.
pub fn svm_with_ratum(program_id: Pubkey) -> LiteSVM {
    let mut svm = mainnet_svm();
    let so_path = ratum_so_path();
    let so = std::fs::read(&so_path).unwrap_or_else(|e| {
        panic!(
            "failed to read Ratum program binary at {}: {e}\nRun `bash scripts/build.sh` first.",
            so_path.display()
        )
    });
    svm.add_program(program_id, &so)
        .expect("load ratum.so into LiteSVM (sBPF v3)");
    svm
}

pub fn derive_vault_pda(
    program_id: &Pubkey,
    authority: &Pubkey,
    token_account: &Pubkey,
) -> (Pubkey, u8) {
    Pubkey::find_program_address(
        &[b"vault", authority.as_ref(), token_account.as_ref()],
        program_id,
    )
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Vault {
    pub disc: u64,
    pub authority: Pubkey,
    pub token_account: Pubkey,
    pub unlock_slot: u64,
    pub bump: u8,
}

impl Vault {
    pub fn unpack(data: &[u8]) -> Result<Self, String> {
        if data.len() != VAULT_LEN {
            return Err(format!(
                "expected {VAULT_LEN} bytes for Vault, got {}",
                data.len()
            ));
        }
        let disc = u64::from_le_bytes(data[0..8].try_into().unwrap());
        let authority = Pubkey::new_from_array(data[8..40].try_into().unwrap());
        let token_account = Pubkey::new_from_array(data[40..72].try_into().unwrap());
        let unlock_slot = u64::from_le_bytes(data[72..80].try_into().unwrap());
        let bump = data[80];
        Ok(Self {
            disc,
            authority,
            token_account,
            unlock_slot,
            bump,
        })
    }
}

pub fn create_mint(svm: &mut LiteSVM, decimals: u8) -> Pubkey {
    let mint_key = Keypair::new().pubkey();
    let mint_authority = Keypair::new().pubkey();
    let mint = Mint {
        mint_authority: COption::Some(mint_authority),
        supply: 0,
        decimals,
        is_initialized: true,
        freeze_authority: COption::None,
    };
    let mut data = vec![0u8; Mint::LEN];
    Mint::pack(mint, &mut data).expect("pack Mint");
    svm.set_account(
        mint_key,
        Account {
            lamports: 10_000_000,
            data,
            owner: SPL_TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .expect("set mint account");
    mint_key
}

pub fn create_token_account(
    svm: &mut LiteSVM,
    mint: Pubkey,
    owner: Pubkey,
    amount: u64,
) -> Pubkey {
    let key = Keypair::new().pubkey();
    create_token_account_at_with_options(svm, key, mint, owner, amount, COption::None, COption::None);
    key
}

pub fn create_token_account_at(
    svm: &mut LiteSVM,
    key: Pubkey,
    mint: Pubkey,
    owner: Pubkey,
    amount: u64,
) {
    create_token_account_at_with_options(svm, key, mint, owner, amount, COption::None, COption::None);
}

pub fn create_token_account_at_with_options(
    svm: &mut LiteSVM,
    key: Pubkey,
    mint: Pubkey,
    owner: Pubkey,
    amount: u64,
    delegate: COption<Pubkey>,
    close_authority: COption<Pubkey>,
) {
    let delegated_amount = if delegate.is_some() { amount.max(1) } else { 0 };
    let token_acc = TokenAccount {
        mint,
        owner,
        amount,
        delegate,
        state: AccountState::Initialized,
        is_native: COption::None,
        delegated_amount,
        close_authority,
    };
    let mut data = vec![0u8; TokenAccount::LEN];
    TokenAccount::pack(token_acc, &mut data).expect("pack TokenAccount");
    svm.set_account(
        key,
        Account {
            lamports: 10_000_000,
            data,
            owner: SPL_TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .expect("set token account");
}

pub fn token_balance(svm: &LiteSVM, token_account: &Pubkey) -> u64 {
    let acc = svm
        .get_account(token_account)
        .expect("token account should exist");
    let state = TokenAccount::unpack(&acc.data).expect("unpack TokenAccount");
    state.amount
}

pub fn read_vault(svm: &LiteSVM, vault_pda: &Pubkey) -> Vault {
    let acc = svm.get_account(vault_pda).expect("vault_pda should exist");
    Vault::unpack(&acc.data).expect("unpack Vault")
}

pub fn warp_to_slot(svm: &mut LiteSVM, slot: u64) {
    let mut clock: Clock = svm.get_sysvar();
    clock.slot = slot;
    svm.set_sysvar(&clock);
    svm.expire_blockhash();
}

/// Native SPL Token `Transfer` instruction (tag = 3) for permissionless deposits.
pub fn ix_spl_transfer(src: Pubkey, dst: Pubkey, authority: Pubkey, amount: u64) -> Instruction {
    let mut data = Vec::with_capacity(9);
    data.push(3u8);
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: SPL_TOKEN_PROGRAM_ID,
        accounts: vec![
            AccountMeta::new(src, false),
            AccountMeta::new(dst, false),
            AccountMeta::new_readonly(authority, true),
        ],
        data,
    }
}

pub fn ix_init(
    program_id: Pubkey,
    authority: Pubkey,
    vault_pda: Pubkey,
    token_account: Pubkey,
    unlock_slot: u64,
) -> Instruction {
    let mut data = Vec::with_capacity(16);
    data.extend_from_slice(&DISC_INIT.to_le_bytes());
    data.extend_from_slice(&unlock_slot.to_le_bytes());
    Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new(authority, true),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(token_account, false),
            AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ],
        data,
    }
}

pub fn ix_withdraw(
    program_id: Pubkey,
    authority: Pubkey,
    vault_pda: Pubkey,
    token_account: Pubkey,
    dest_token_account: Pubkey,
    amount: u64,
) -> Instruction {
    let mut data = Vec::with_capacity(16);
    data.extend_from_slice(&DISC_WITHDRAW.to_le_bytes());
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(authority, true),
            AccountMeta::new_readonly(vault_pda, false),
            AccountMeta::new(token_account, false),
            AccountMeta::new(dest_token_account, false),
            AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
        ],
        data,
    }
}

pub fn send_ix(
    svm: &mut LiteSVM,
    ix: Instruction,
    payer: &Keypair,
    signers: &[&Keypair],
) -> Result<litesvm::types::TransactionMetadata, FailedTransactionMetadata> {
    let tx = Transaction::new_signed_with_payer(
        &[ix],
        Some(&payer.pubkey()),
        signers,
        svm.latest_blockhash(),
    );
    svm.send_transaction(tx)
}

pub fn assert_custom_error(
    res: Result<litesvm::types::TransactionMetadata, FailedTransactionMetadata>,
    expected_code: u32,
) {
    match res {
        Ok(meta) => panic!(
            "expected Custom({expected_code}) error, but transaction succeeded! logs:\n{}",
            meta.logs.join("\n")
        ),
        Err(failed) => match failed.err {
            TransactionError::InstructionError(_, InstructionError::Custom(code))
                if code == expected_code => {}
            other => panic!(
                "expected Custom({expected_code}), got {other:?}\nlogs:\n{}",
                failed.meta.logs.join("\n")
            ),
        },
    }
}

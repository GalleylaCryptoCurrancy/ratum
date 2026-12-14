use solana_account::Account;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use spl_token_interface::state::{Account as TokenAccount, AccountState};
use ratum_svm_tests::*;

struct VaultFixture {
    svm: litesvm::LiteSVM,
    program_id: Pubkey,
    authority: Keypair,
    mint: Pubkey,
    vault_pda: Pubkey,
    bump: u8,
    token_account: Pubkey,
}

fn setup_vault(unlock_slot: u64, initial_balance: u64) -> VaultFixture {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000)
        .expect("airdrop authority");

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, bump) = derive_vault_pda(&program_id, &authority.pubkey(), &token_account);
    create_token_account_at(&mut svm, token_account, mint, vault_pda, 0);

    let init_ix = ix_init(
        program_id,
        authority.pubkey(),
        vault_pda,
        token_account,
        unlock_slot,
    );
    send_ix(&mut svm, init_ix, &authority, &[&authority]).expect("Init should succeed");

    if initial_balance > 0 {
        let funder = Keypair::new();
        svm.airdrop(&funder.pubkey(), 1_000_000_000)
            .expect("airdrop funder");
        let funder_ata = create_token_account(&mut svm, mint, funder.pubkey(), initial_balance);
        let transfer_ix = ix_spl_transfer(funder_ata, token_account, funder.pubkey(), initial_balance);
        send_ix(&mut svm, transfer_ix, &funder, &[&funder])
            .expect("native SPL Token transfer deposit should succeed");
    }

    VaultFixture {
        svm,
        program_id,
        authority,
        mint,
        vault_pda,
        bump,
        token_account,
    }
}

// ============================================================================
// Functional Tests
// ============================================================================

#[test]
fn test_init_standard_vault() {
    let f = setup_vault(0, 0);

    let acc = f
        .svm
        .get_account(&f.vault_pda)
        .expect("vault_pda account must exist");
    assert_eq!(acc.owner, f.program_id, "vault_pda must be owned by Ratum");
    assert_eq!(acc.data.len(), VAULT_LEN, "Vault must be exactly 81 bytes");

    let state = Vault::unpack(&acc.data).expect("valid Vault");
    assert_eq!(state.disc, VAULT_DISC);
    assert_eq!(state.authority, f.authority.pubkey());
    assert_eq!(state.token_account, f.token_account);
    assert_eq!(state.unlock_slot, 0);
    assert_eq!(state.bump, f.bump);
}

#[test]
fn test_deposit_and_withdraw_standard_vault() {
    let mut f = setup_vault(0, 0);

    // Permissionless third-party deposit via native SPL Token Transfer
    let depositor = Keypair::new();
    f.svm
        .airdrop(&depositor.pubkey(), 1_000_000_000)
        .expect("airdrop depositor");
    let depositor_ata = create_token_account(&mut f.svm, f.mint, depositor.pubkey(), 500_000);

    let dep_ix = ix_spl_transfer(depositor_ata, f.token_account, depositor.pubkey(), 250_000);
    send_ix(&mut f.svm, dep_ix, &depositor, &[&depositor])
        .expect("third-party native SPL transfer succeeds");
    assert_eq!(token_balance(&f.svm, &depositor_ata), 250_000);
    assert_eq!(token_balance(&f.svm, &f.token_account), 250_000);

    // Partial withdraw by authority
    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);
    let w1 = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        100_000,
    );
    send_ix(&mut f.svm, w1, &f.authority, &[&f.authority]).expect("partial Withdraw succeeds");
    assert_eq!(token_balance(&f.svm, &f.token_account), 150_000);
    assert_eq!(token_balance(&f.svm, &dest_ata), 100_000);

    // Full withdraw of remaining balance
    let w2 = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        150_000,
    );
    send_ix(&mut f.svm, w2, &f.authority, &[&f.authority]).expect("full Withdraw succeeds");
    assert_eq!(token_balance(&f.svm, &f.token_account), 0);
    assert_eq!(token_balance(&f.svm, &dest_ata), 250_000);
}

#[test]
fn test_timed_honeypot_unlock_after_slot() {
    let unlock_slot = 1_000;
    let mut f = setup_vault(unlock_slot, 1_000_000);
    warp_to_slot(&mut f.svm, 100);

    let state = read_vault(&f.svm, &f.vault_pda);
    assert_eq!(state.unlock_slot, unlock_slot);

    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);

    // Early withdraw at slot 100 fails with 6005 (Locked)
    let early_ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        1_000_000,
    );
    assert_custom_error(
        send_ix(&mut f.svm, early_ix, &f.authority, &[&f.authority]),
        ERR_LOCKED,
    );

    // One slot before unlock still fails with 6005 (Locked)
    warp_to_slot(&mut f.svm, unlock_slot - 1);
    let boundary_early_ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        1_000_000,
    );
    assert_custom_error(
        send_ix(&mut f.svm, boundary_early_ix, &f.authority, &[&f.authority]),
        ERR_LOCKED,
    );

    // Warp to unlock_slot -> authority can reclaim
    warp_to_slot(&mut f.svm, unlock_slot);
    let reclaim_ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        1_000_000,
    );
    send_ix(&mut f.svm, reclaim_ix, &f.authority, &[&f.authority])
        .expect("reclaim at unlock_slot succeeds");
    assert_eq!(token_balance(&f.svm, &f.token_account), 0);
    assert_eq!(token_balance(&f.svm, &dest_ata), 1_000_000);
}

#[test]
fn test_permanent_honeypot_u64_max() {
    let mut f = setup_vault(u64::MAX, 1_000_000);
    warp_to_slot(&mut f.svm, u64::MAX - 1);

    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);
    let ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        1,
    );
    assert_custom_error(
        send_ix(&mut f.svm, ix, &f.authority, &[&f.authority]),
        ERR_LOCKED,
    );
    assert_eq!(token_balance(&f.svm, &f.token_account), 1_000_000);
}

// ============================================================================
// Adversarial / Exploit Tests
// ============================================================================

#[test]
fn test_attack_unauthorized_withdraw_wrong_signer() {
    let mut f = setup_vault(0, 500_000);

    let attacker = Keypair::new();
    f.svm
        .airdrop(&attacker.pubkey(), 1_000_000_000)
        .expect("airdrop attacker");
    let attacker_ata = create_token_account(&mut f.svm, f.mint, attacker.pubkey(), 0);

    let ix = ix_withdraw(
        f.program_id,
        attacker.pubkey(),
        f.vault_pda,
        f.token_account,
        attacker_ata,
        500_000,
    );
    assert_custom_error(
        send_ix(&mut f.svm, ix, &attacker, &[&attacker]),
        ERR_UNAUTHORIZED,
    );
    assert_eq!(token_balance(&f.svm, &f.token_account), 500_000);
    assert_eq!(token_balance(&f.svm, &attacker_ata), 0);
}

#[test]
fn test_attack_unauthorized_withdraw_missing_signer() {
    let mut f = setup_vault(0, 500_000);

    let attacker = Keypair::new();
    f.svm
        .airdrop(&attacker.pubkey(), 1_000_000_000)
        .expect("airdrop attacker");
    let attacker_ata = create_token_account(&mut f.svm, f.mint, attacker.pubkey(), 0);

    let mut data = Vec::with_capacity(16);
    data.extend_from_slice(&DISC_WITHDRAW.to_le_bytes());
    data.extend_from_slice(&500_000u64.to_le_bytes());
    let ix = Instruction {
        program_id: f.program_id,
        accounts: vec![
            AccountMeta::new_readonly(f.authority.pubkey(), false),
            AccountMeta::new_readonly(f.vault_pda, false),
            AccountMeta::new(f.token_account, false),
            AccountMeta::new(attacker_ata, false),
            AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
        ],
        data,
    };
    assert_custom_error(
        send_ix(&mut f.svm, ix, &attacker, &[&attacker]),
        ERR_UNAUTHORIZED,
    );
    assert_eq!(token_balance(&f.svm, &f.token_account), 500_000);
}

#[test]
fn test_attack_honeypot_early_drain() {
    let mut f = setup_vault(5_000, 1_000_000);
    warp_to_slot(&mut f.svm, 100);

    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);
    let ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        1,
    );
    assert_custom_error(
        send_ix(&mut f.svm, ix, &f.authority, &[&f.authority]),
        ERR_LOCKED,
    );
    assert_eq!(token_balance(&f.svm, &f.token_account), 1_000_000);
}

#[test]
fn test_attack_reinitialize_vault() {
    let mut f = setup_vault(u64::MAX, 1_000_000);

    // Attempt to re-initialize existing vault PDA with unlock_slot = 0
    let reinit_ix = ix_init(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        0,
    );
    assert_custom_error(
        send_ix(&mut f.svm, reinit_ix, &f.authority, &[&f.authority]),
        ERR_ALREADY_INIT,
    );

    // Original state untouched
    let state = read_vault(&f.svm, &f.vault_pda);
    assert_eq!(state.unlock_slot, u64::MAX);
}

#[test]
fn test_attack_spoofed_pda() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000)
        .expect("airdrop authority");

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let other_token_account = Keypair::new().pubkey();
    let (spoofed_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &other_token_account);
    create_token_account_at(&mut svm, token_account, mint, spoofed_pda, 0);

    let ix = ix_init(
        program_id,
        authority.pubkey(),
        spoofed_pda,
        token_account,
        0,
    );
    assert_custom_error(
        send_ix(&mut svm, ix, &authority, &[&authority]),
        ERR_BAD_PDA,
    );
}

#[test]
fn test_attack_fake_token_program_cpi() {
    let mut f = setup_vault(0, 100_000);
    let fake_token_program = Keypair::new().pubkey();

    // 1) Init with fake token program
    let ta2 = Keypair::new().pubkey();
    let (pda2, _) = derive_vault_pda(&f.program_id, &f.authority.pubkey(), &ta2);
    create_token_account_at(&mut f.svm, ta2, f.mint, pda2, 0);
    let mut init_ix = ix_init(f.program_id, f.authority.pubkey(), pda2, ta2, 0);
    init_ix.accounts[3] = AccountMeta::new_readonly(fake_token_program, false);
    assert_custom_error(
        send_ix(&mut f.svm, init_ix, &f.authority, &[&f.authority]),
        ERR_BAD_PROGRAM,
    );

    // 2) Withdraw with fake token program
    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);
    let mut w_ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        10_000,
    );
    w_ix.accounts[4] = AccountMeta::new_readonly(fake_token_program, false);
    assert_custom_error(
        send_ix(&mut f.svm, w_ix, &f.authority, &[&f.authority]),
        ERR_BAD_PROGRAM,
    );
}

#[test]
fn test_attack_fake_system_program_cpi() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000)
        .expect("airdrop authority");

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &token_account);
    create_token_account_at(&mut svm, token_account, mint, vault_pda, 0);
    let fake_system_program = Keypair::new().pubkey();

    let mut ix = ix_init(program_id, authority.pubkey(), vault_pda, token_account, 0);
    ix.accounts[4] = AccountMeta::new_readonly(fake_system_program, false);
    assert_custom_error(
        send_ix(&mut svm, ix, &authority, &[&authority]),
        ERR_BAD_PROGRAM,
    );
}

#[test]
fn test_attack_token_account_substitution() {
    let mut f = setup_vault(0, 100_000);

    // Rogue token account also owned by vault_pda, but NOT registered in Vault
    let rogue_ta = create_token_account(&mut f.svm, f.mint, f.vault_pda, 100_000);
    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);

    let w_ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        rogue_ta,
        dest_ata,
        10_000,
    );
    assert_custom_error(
        send_ix(&mut f.svm, w_ix, &f.authority, &[&f.authority]),
        ERR_BAD_TOKEN,
    );
}

#[test]
fn test_attack_preset_delegate_on_init() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000)
        .expect("airdrop authority");

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &token_account);
    let attacker_delegate = Keypair::new().pubkey();
    create_token_account_at_with_options(
        &mut svm,
        token_account,
        mint,
        vault_pda,
        0,
        COption::Some(attacker_delegate),
        COption::None,
    );

    let ix = ix_init(
        program_id,
        authority.pubkey(),
        vault_pda,
        token_account,
        u64::MAX,
    );
    assert_custom_error(
        send_ix(&mut svm, ix, &authority, &[&authority]),
        ERR_BAD_TOKEN,
    );
}

#[test]
fn test_attack_preset_close_authority_on_init() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000)
        .expect("airdrop authority");

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &token_account);
    let attacker_closer = Keypair::new().pubkey();
    create_token_account_at_with_options(
        &mut svm,
        token_account,
        mint,
        vault_pda,
        0,
        COption::None,
        COption::Some(attacker_closer),
    );

    let ix = ix_init(
        program_id,
        authority.pubkey(),
        vault_pda,
        token_account,
        u64::MAX,
    );
    assert_custom_error(
        send_ix(&mut svm, ix, &authority, &[&authority]),
        ERR_BAD_TOKEN,
    );
}

#[test]
fn test_attack_same_source_and_dest_withdraw() {
    let mut f = setup_vault(0, 100_000);

    let ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        f.token_account,
        10_000,
    );
    assert_custom_error(
        send_ix(&mut f.svm, ix, &f.authority, &[&f.authority]),
        ERR_BAD_TOKEN,
    );
}

#[test]
fn test_attack_zero_amount_withdraw() {
    let mut f = setup_vault(0, 100_000);
    let user_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);

    let w_ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        user_ata,
        0,
    );
    assert_custom_error(
        send_ix(&mut f.svm, w_ix, &f.authority, &[&f.authority]),
        ERR_BAD_DATA,
    );
}

#[test]
fn test_attack_insufficient_balance_withdraw() {
    let mut f = setup_vault(0, 1_000);
    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);

    let ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        1_001,
    );
    assert_custom_error(
        send_ix(&mut f.svm, ix, &f.authority, &[&f.authority]),
        ERR_BAD_TOKEN,
    );
    assert_eq!(token_balance(&f.svm, &f.token_account), 1_000);
}

#[test]
fn test_attack_bad_vault_account() {
    let mut f = setup_vault(0, 100_000);
    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);

    // Fake vault account with wrong discriminator owned by program_id
    let fake_vault = Keypair::new().pubkey();
    let mut bad_data = vec![0u8; VAULT_LEN];
    bad_data[0..8].copy_from_slice(b"FAKEVLT2");
    f.svm
        .set_account(
            fake_vault,
            Account {
                lamports: 10_000_000,
                data: bad_data,
                owner: f.program_id,
                executable: false,
                rent_epoch: 0,
            },
        )
        .expect("set fake vault");

    let ix = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        fake_vault,
        f.token_account,
        dest_ata,
        1_000,
    );
    assert_custom_error(
        send_ix(&mut f.svm, ix, &f.authority, &[&f.authority]),
        ERR_BAD_VAULT,
    );
}

#[test]
fn test_attack_bad_data_len_and_unknown_disc() {
    let mut f = setup_vault(0, 100_000);
    let user_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);

    // 1) Shorter than 8-byte discriminator
    let short_ix = Instruction {
        program_id: f.program_id,
        accounts: vec![],
        data: vec![1, 2, 3, 4],
    };
    assert_custom_error(
        send_ix(&mut f.svm, short_ix, &f.authority, &[&f.authority]),
        ERR_BAD_DATA,
    );

    // 2) Init with 15 bytes (1 byte short)
    let ta2 = Keypair::new().pubkey();
    let (pda2, _) = derive_vault_pda(&f.program_id, &f.authority.pubkey(), &ta2);
    create_token_account_at(&mut f.svm, ta2, f.mint, pda2, 0);
    let mut bad_init = ix_init(f.program_id, f.authority.pubkey(), pda2, ta2, 0);
    bad_init.data.pop();
    assert_custom_error(
        send_ix(&mut f.svm, bad_init, &f.authority, &[&f.authority]),
        ERR_BAD_DATA,
    );

    // 3) Withdraw with 15 bytes (1 byte short)
    let mut bad_w = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        user_ata,
        1_000,
    );
    bad_w.data.pop();
    assert_custom_error(
        send_ix(&mut f.svm, bad_w, &f.authority, &[&f.authority]),
        ERR_BAD_DATA,
    );

    // 4) Unknown discriminator
    let mut unknown_data = b"HACKME02".to_vec();
    unknown_data.extend_from_slice(&0u64.to_le_bytes());
    let unknown_ix = Instruction {
        program_id: f.program_id,
        accounts: vec![],
        data: unknown_data,
    };
    assert_custom_error(
        send_ix(&mut f.svm, unknown_ix, &f.authority, &[&f.authority]),
        ERR_BAD_DATA,
    );
}

// ============================================================================
// Pure-Storage Edge-Case Tests
// ============================================================================

#[test]
fn test_edge_exact_full_balance_withdraw_and_redeposit() {
    let mut f = setup_vault(0, 123_456);
    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);

    // 1) Exact full-balance withdrawal (amount == balance) leaves 0 tokens
    let full_w = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        123_456,
    );
    send_ix(&mut f.svm, full_w, &f.authority, &[&f.authority])
        .expect("exact full-balance Withdraw succeeds");
    assert_eq!(token_balance(&f.svm, &f.token_account), 0);
    assert_eq!(token_balance(&f.svm, &dest_ata), 123_456);

    // 2) Withdrawing 1 base unit from an empty vault fails cleanly with BadToken (6006)
    let empty_w = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        1,
    );
    assert_custom_error(
        send_ix(&mut f.svm, empty_w, &f.authority, &[&f.authority]),
        ERR_BAD_TOKEN,
    );

    // 3) Re-deposit 1 base unit into the emptied vault and withdraw the exact 1 unit
    let redep_ix = ix_spl_transfer(dest_ata, f.token_account, f.authority.pubkey(), 1);
    send_ix(&mut f.svm, redep_ix, &f.authority, &[&f.authority])
        .expect("re-deposit of 1 base unit succeeds");
    assert_eq!(token_balance(&f.svm, &f.token_account), 1);

    // Advance blockhash since `one_w` has identical payload/accounts to `empty_w`
    f.svm.expire_blockhash();
    let one_w = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        dest_ata,
        1,
    );
    send_ix(&mut f.svm, one_w, &f.authority, &[&f.authority])
        .expect("exact 1-unit Withdraw succeeds");
    assert_eq!(token_balance(&f.svm, &f.token_account), 0);
    assert_eq!(token_balance(&f.svm, &dest_ata), 123_456);
}

#[test]
fn test_edge_multi_deposit_partial_withdraw_redeposit_lifecycle() {
    let mut f = setup_vault(0, 0);
    let initial_vault = read_vault(&f.svm, &f.vault_pda);

    let dep1 = Keypair::new();
    let dep2 = Keypair::new();
    f.svm.airdrop(&dep1.pubkey(), 1_000_000_000).unwrap();
    f.svm.airdrop(&dep2.pubkey(), 1_000_000_000).unwrap();
    let dep1_ata = create_token_account(&mut f.svm, f.mint, dep1.pubkey(), 500_000);
    let dep2_ata = create_token_account(&mut f.svm, f.mint, dep2.pubkey(), 300_000);

    let auth_dest = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);
    let other_recipient = Keypair::new().pubkey();
    let other_dest = create_token_account(&mut f.svm, f.mint, other_recipient, 0);

    // Deposit 1: 200_000 from dep1
    send_ix(
        &mut f.svm,
        ix_spl_transfer(dep1_ata, f.token_account, dep1.pubkey(), 200_000),
        &dep1,
        &[&dep1],
    )
    .expect("deposit 1");
    assert_eq!(token_balance(&f.svm, &f.token_account), 200_000);

    // Deposit 2: 150_000 from dep2
    send_ix(
        &mut f.svm,
        ix_spl_transfer(dep2_ata, f.token_account, dep2.pubkey(), 150_000),
        &dep2,
        &[&dep2],
    )
    .expect("deposit 2");
    assert_eq!(token_balance(&f.svm, &f.token_account), 350_000);

    // Partial withdraw 1: 100_000 to authority's ATA
    send_ix(
        &mut f.svm,
        ix_withdraw(
            f.program_id,
            f.authority.pubkey(),
            f.vault_pda,
            f.token_account,
            auth_dest,
            100_000,
        ),
        &f.authority,
        &[&f.authority],
    )
    .expect("partial withdraw 1");
    assert_eq!(token_balance(&f.svm, &f.token_account), 250_000);
    assert_eq!(token_balance(&f.svm, &auth_dest), 100_000);

    // Deposit 3 (interleaved re-deposit): 50_000 from dep1
    send_ix(
        &mut f.svm,
        ix_spl_transfer(dep1_ata, f.token_account, dep1.pubkey(), 50_000),
        &dep1,
        &[&dep1],
    )
    .expect("deposit 3");
    assert_eq!(token_balance(&f.svm, &f.token_account), 300_000);

    // Partial withdraw 2: 120_000 to third-party recipient ATA
    send_ix(
        &mut f.svm,
        ix_withdraw(
            f.program_id,
            f.authority.pubkey(),
            f.vault_pda,
            f.token_account,
            other_dest,
            120_000,
        ),
        &f.authority,
        &[&f.authority],
    )
    .expect("partial withdraw 2");
    assert_eq!(token_balance(&f.svm, &f.token_account), 180_000);
    assert_eq!(token_balance(&f.svm, &other_dest), 120_000);

    // Full withdraw of remaining 180_000 to authority's ATA
    send_ix(
        &mut f.svm,
        ix_withdraw(
            f.program_id,
            f.authority.pubkey(),
            f.vault_pda,
            f.token_account,
            auth_dest,
            180_000,
        ),
        &f.authority,
        &[&f.authority],
    )
    .expect("full withdraw");
    assert_eq!(token_balance(&f.svm, &f.token_account), 0);
    assert_eq!(token_balance(&f.svm, &auth_dest), 280_000);
    assert_eq!(token_balance(&f.svm, &other_dest), 120_000);

    // Re-deposit after hitting 0, then withdraw again
    send_ix(
        &mut f.svm,
        ix_spl_transfer(dep2_ata, f.token_account, dep2.pubkey(), 75_000),
        &dep2,
        &[&dep2],
    )
    .expect("re-deposit after zero");
    assert_eq!(token_balance(&f.svm, &f.token_account), 75_000);

    send_ix(
        &mut f.svm,
        ix_withdraw(
            f.program_id,
            f.authority.pubkey(),
            f.vault_pda,
            f.token_account,
            auth_dest,
            75_000,
        ),
        &f.authority,
        &[&f.authority],
    )
    .expect("withdraw after re-deposit");
    assert_eq!(token_balance(&f.svm, &f.token_account), 0);
    assert_eq!(token_balance(&f.svm, &auth_dest), 355_000);

    // Vault state remained completely immutable across the entire lifecycle
    assert_eq!(read_vault(&f.svm, &f.vault_pda), initial_vault);
}

#[test]
fn test_edge_dust_sol_on_vault_pda_before_init_rejected() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000).unwrap();

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &token_account);
    create_token_account_at(&mut svm, token_account, mint, vault_pda, 0);

    // Pre-fund vault_pda with 1 lamport of dust SOL before Init
    svm.set_account(
        vault_pda,
        Account {
            lamports: 1,
            data: vec![],
            owner: SYSTEM_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .expect("fund vault_pda with 1 lamport dust");

    let ix = ix_init(program_id, authority.pubkey(), vault_pda, token_account, 0);
    assert_custom_error(
        send_ix(&mut svm, ix, &authority, &[&authority]),
        ERR_ALREADY_INIT,
    );

    // vault_pda remains untouched (not partially written or owned by Ratum)
    let pda_acc = svm.get_account(&vault_pda).expect("dust account exists");
    assert_eq!(pda_acc.lamports, 1);
    assert_eq!(pda_acc.data.len(), 0);
    assert_eq!(pda_acc.owner, SYSTEM_PROGRAM_ID);
}

#[test]
fn test_edge_prefunded_token_account_on_init() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000).unwrap();

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &token_account);

    // Token account ALREADY holds 777_000 tokens before Init is called
    create_token_account_at(&mut svm, token_account, mint, vault_pda, 777_000);

    let init_ix = ix_init(program_id, authority.pubkey(), vault_pda, token_account, 0);
    send_ix(&mut svm, init_ix, &authority, &[&authority])
        .expect("Init allows pre-funded token account");

    // Authority can withdraw the full pre-existing 777_000 balance
    let dest_ata = create_token_account(&mut svm, mint, authority.pubkey(), 0);
    let w_ix = ix_withdraw(
        program_id,
        authority.pubkey(),
        vault_pda,
        token_account,
        dest_ata,
        777_000,
    );
    send_ix(&mut svm, w_ix, &authority, &[&authority])
        .expect("Withdraw of pre-funded balance succeeds");
    assert_eq!(token_balance(&svm, &token_account), 0);
    assert_eq!(token_balance(&svm, &dest_ata), 777_000);
}

#[test]
fn test_edge_frozen_and_uninitialized_token_account_on_init() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000).unwrap();
    let mint = create_mint(&mut svm, 6);

    // 1) Frozen token account (state == 2) -> rejected with BadToken (6006)
    let frozen_ta = Keypair::new().pubkey();
    let (frozen_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &frozen_ta);
    let frozen_acc = TokenAccount {
        mint,
        owner: frozen_pda,
        amount: 100_000,
        delegate: COption::None,
        state: AccountState::Frozen,
        is_native: COption::None,
        delegated_amount: 0,
        close_authority: COption::None,
    };
    let mut frozen_data = vec![0u8; TokenAccount::LEN];
    TokenAccount::pack(frozen_acc, &mut frozen_data).unwrap();
    svm.set_account(
        frozen_ta,
        Account {
            lamports: 10_000_000,
            data: frozen_data,
            owner: SPL_TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    let frozen_ix = ix_init(program_id, authority.pubkey(), frozen_pda, frozen_ta, 0);
    assert_custom_error(
        send_ix(&mut svm, frozen_ix, &authority, &[&authority]),
        ERR_BAD_TOKEN,
    );

    // 2) Uninitialized token account (state == 0) -> rejected with BadToken (6006)
    let uninit_ta = Keypair::new().pubkey();
    let (uninit_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &uninit_ta);
    let mut uninit_data = vec![0u8; TokenAccount::LEN];
    // Write owner = uninit_pda at offset 32..64, but leave state byte at offset 108 as 0
    uninit_data[32..64].copy_from_slice(uninit_pda.as_ref());
    svm.set_account(
        uninit_ta,
        Account {
            lamports: 10_000_000,
            data: uninit_data,
            owner: SPL_TOKEN_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    let uninit_ix = ix_init(program_id, authority.pubkey(), uninit_pda, uninit_ta, 0);
    assert_custom_error(
        send_ix(&mut svm, uninit_ix, &authority, &[&authority]),
        ERR_BAD_TOKEN,
    );

    // 3) Token account with wrong owner (owner == authority instead of vault_pda) -> BadToken (6006)
    let wrong_owner_ta = Keypair::new().pubkey();
    let (wrong_owner_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &wrong_owner_ta);
    create_token_account_at(&mut svm, wrong_owner_ta, mint, authority.pubkey(), 0);
    let wrong_owner_ix = ix_init(
        program_id,
        authority.pubkey(),
        wrong_owner_pda,
        wrong_owner_ta,
        0,
    );
    assert_custom_error(
        send_ix(&mut svm, wrong_owner_ix, &authority, &[&authority]),
        ERR_BAD_TOKEN,
    );
}

#[test]
fn test_edge_account_aliasing_init_and_withdraw() {
    let mut f = setup_vault(0, 100_000);
    let dest_ata = create_token_account(&mut f.svm, f.mint, f.authority.pubkey(), 0);

    // 1) Init aliasing: passing token_account as vault_pda -> BadPda (6001)
    let ta_alias = Keypair::new().pubkey();
    let (real_pda, _) = derive_vault_pda(&f.program_id, &f.authority.pubkey(), &ta_alias);
    create_token_account_at(&mut f.svm, ta_alias, f.mint, real_pda, 0);
    let init_ta_as_pda = ix_init(f.program_id, f.authority.pubkey(), ta_alias, ta_alias, 0);
    assert_custom_error(
        send_ix(&mut f.svm, init_ta_as_pda, &f.authority, &[&f.authority]),
        ERR_BAD_PDA,
    );

    // 2) Init aliasing: passing authority as token_account -> BadToken (6006)
    let (auth_as_ta_pda, _) =
        derive_vault_pda(&f.program_id, &f.authority.pubkey(), &f.authority.pubkey());
    let init_auth_as_ta = ix_init(
        f.program_id,
        f.authority.pubkey(),
        auth_as_ta_pda,
        f.authority.pubkey(),
        0,
    );
    assert_custom_error(
        send_ix(&mut f.svm, init_auth_as_ta, &f.authority, &[&f.authority]),
        ERR_BAD_TOKEN,
    );

    // 3) Withdraw aliasing: passing vault_pda as authority (non-signer) -> Unauthorized (6004)
    let mut w_data = Vec::with_capacity(16);
    w_data.extend_from_slice(&DISC_WITHDRAW.to_le_bytes());
    w_data.extend_from_slice(&10_000u64.to_le_bytes());
    let w_pda_as_auth = Instruction {
        program_id: f.program_id,
        accounts: vec![
            AccountMeta::new_readonly(f.vault_pda, false),
            AccountMeta::new_readonly(f.vault_pda, false),
            AccountMeta::new(f.token_account, false),
            AccountMeta::new(dest_ata, false),
            AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
        ],
        data: w_data,
    };
    assert_custom_error(
        send_ix(&mut f.svm, w_pda_as_auth, &f.authority, &[&f.authority]),
        ERR_UNAUTHORIZED,
    );

    // 4) Withdraw aliasing: passing token_account as vault_pda -> BadVault (6003)
    let w_ta_as_pda = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.token_account,
        f.token_account,
        dest_ata,
        10_000,
    );
    assert_custom_error(
        send_ix(&mut f.svm, w_ta_as_pda, &f.authority, &[&f.authority]),
        ERR_BAD_VAULT,
    );

    // 5) Withdraw aliasing: passing vault_pda as dest_token_account -> rejected by SPL Token CPI
    let w_pda_as_dest = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        f.vault_pda,
        10_000,
    );
    assert!(
        send_ix(&mut f.svm, w_pda_as_dest, &f.authority, &[&f.authority]).is_err(),
        "passing vault_pda as dest_token_account must fail"
    );

    // 6) Withdraw to a token account of a DIFFERENT mint -> rejected by SPL Token CPI
    let other_mint = create_mint(&mut f.svm, 6);
    let wrong_mint_dest = create_token_account(&mut f.svm, other_mint, f.authority.pubkey(), 0);
    let w_wrong_mint = ix_withdraw(
        f.program_id,
        f.authority.pubkey(),
        f.vault_pda,
        f.token_account,
        wrong_mint_dest,
        10_000,
    );
    assert!(
        send_ix(&mut f.svm, w_wrong_mint, &f.authority, &[&f.authority]).is_err(),
        "withdrawing to a different-mint token account must fail"
    );

    // Vault balance remains completely intact after all aliasing attempts
    assert_eq!(token_balance(&f.svm, &f.token_account), 100_000);
    assert_eq!(token_balance(&f.svm, &dest_ata), 0);
}

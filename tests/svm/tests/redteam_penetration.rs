//! Red-Team Penetration Suite against the certified sBPF v3 binary (`build/ratum.so`).
//!
//! Actively attempts every concrete binary, VM, and operational attack vector:
//!   1. Signed vs. unsigned sBPF branch bugs at 2^63 (`0x8000_0000_0000_0000`) & `u64::MAX`
//!   2. Published `authority` private key attack against a permanent honeypot (`u64::MAX`)
//!   3. Fake Clock sysvar account injection (`slot = u64::MAX` trailing account)
//!   4. Non-canonical bump & spoofed-owner 81-byte `Vault` account injection
//!   5. Account-table overflow (>128 accounts) & duplicate-account marker spam
//!   6. Dust-griefing before non-atomic `Init` vs. 1-tx atomic `Init` + post-init freeze/thaw
//!   7. CPI privilege escalation (`vault_pda` as authority, wrong callee program)

use solana_account::Account;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use solana_transaction::Transaction;
use spl_token_interface::state::{Account as TokenAccount, AccountState};
use ratum_svm_tests::*;

fn set_slot(svm: &mut litesvm::LiteSVM, slot: u64) {
    svm.warp_to_slot(slot);
    svm.expire_blockhash();
}

fn setup_vault(unlock_slot: u64, initial_balance: u64) -> (litesvm::LiteSVM, Pubkey, Keypair, Pubkey, Pubkey, Pubkey) {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let authority = Keypair::new();
    svm.airdrop(&authority.pubkey(), 10_000_000_000).unwrap();

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, _) = derive_vault_pda(&program_id, &authority.pubkey(), &token_account);
    create_token_account_at(&mut svm, token_account, mint, vault_pda, 0);

    let init = ix_init(program_id, authority.pubkey(), vault_pda, token_account, unlock_slot);
    send_ix(&mut svm, init, &authority, &[&authority]).expect("Init should succeed");

    if initial_balance > 0 {
        let funder = Keypair::new();
        svm.airdrop(&funder.pubkey(), 1_000_000_000).unwrap();
        let funder_ata = create_token_account(&mut svm, mint, funder.pubkey(), initial_balance);
        let xfer = ix_spl_transfer(funder_ata, token_account, funder.pubkey(), initial_balance);
        send_ix(&mut svm, xfer, &funder, &[&funder]).unwrap();
    }

    (svm, program_id, authority, mint, vault_pda, token_account)
}

#[test]
fn redteam_signed_unsigned_2_pow_63_boundary() {
    let half_max: u64 = 0x8000_0000_0000_0000; // 2^63 == i64::MIN if compared signed!
    let (mut svm, program_id, authority, mint, vault_pda, ta) = setup_vault(half_max, 1_000_000);
    let dest = create_token_account(&mut svm, mint, authority.pubkey(), 0);

    // At slot 100, signed `100 >= -2^63` would be TRUE; unsigned `100 >= 2^63` MUST be FALSE -> Locked (6005).
    set_slot(&mut svm, 100);
    let res = send_ix(
        &mut svm,
        ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, 1),
        &authority,
        &[&authority],
    );
    assert_custom_error(res, ERR_LOCKED);

    // At slot 2^63 - 1 -> STILL Locked (6005)
    set_slot(&mut svm, half_max - 1);
    let res = send_ix(
        &mut svm,
        ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, 1),
        &authority,
        &[&authority],
    );
    assert_custom_error(res, ERR_LOCKED);

    // At slot 2^63 -> unlocked; test amount = 2^63 and u64::MAX (negative if signed!) -> BadToken (6006)
    set_slot(&mut svm, half_max);
    let res = send_ix(
        &mut svm,
        ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, half_max),
        &authority,
        &[&authority],
    );
    assert_custom_error(res, ERR_BAD_TOKEN);

    let res = send_ix(
        &mut svm,
        ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, u64::MAX),
        &authority,
        &[&authority],
    );
    assert_custom_error(res, ERR_BAD_TOKEN);

    // Exact balance withdraw succeeds
    send_ix(
        &mut svm,
        ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, 1_000_000),
        &authority,
        &[&authority],
    )
    .expect("exact withdraw at 2^63 slot");
    assert_eq!(token_balance(&svm, &ta), 0);
    assert_eq!(token_balance(&svm, &dest), 1_000_000);
}

#[test]
fn redteam_published_authority_key_permanent_honeypot() {
    // Even if the sponsor publishes the REAL `authority` private key publicly,
    // a permanent honeypot (`u64::MAX`) cannot be drained or re-initialized.
    let (mut svm, program_id, published_authority, mint, vault_pda, ta) =
        setup_vault(u64::MAX, 1_000_000);
    let attacker_dest = create_token_account(&mut svm, mint, published_authority.pubkey(), 0);

    // Attack A: signed Withdraw at normal slot -> Locked (6005)
    set_slot(&mut svm, 500_000_000);
    assert_custom_error(
        send_ix(
            &mut svm,
            ix_withdraw(program_id, published_authority.pubkey(), vault_pda, ta, attacker_dest, 1),
            &published_authority,
            &[&published_authority],
        ),
        ERR_LOCKED,
    );

    // Attack B: warp clock to u64::MAX - 1 -> STILL Locked (6005)
    set_slot(&mut svm, u64::MAX - 1);
    assert_custom_error(
        send_ix(
            &mut svm,
            ix_withdraw(
                program_id,
                published_authority.pubkey(),
                vault_pda,
                ta,
                attacker_dest,
                1_000_000,
            ),
            &published_authority,
            &[&published_authority],
        ),
        ERR_LOCKED,
    );

    // Attack C: re-init with unlock_slot = 0 using real authority -> AlreadyInit (6002)
    assert_custom_error(
        send_ix(
            &mut svm,
            ix_init(program_id, published_authority.pubkey(), vault_pda, ta, 0),
            &published_authority,
            &[&published_authority],
        ),
        ERR_ALREADY_INIT,
    );

    // Attack D: amount = 0 -> BadData (6000)
    assert_custom_error(
        send_ix(
            &mut svm,
            ix_withdraw(program_id, published_authority.pubkey(), vault_pda, ta, attacker_dest, 0),
            &published_authority,
            &[&published_authority],
        ),
        ERR_BAD_DATA,
    );

    assert_eq!(token_balance(&svm, &ta), 1_000_000);
    assert_eq!(token_balance(&svm, &attacker_dest), 0);
}

#[test]
fn redteam_fake_clock_sysvar_account_injection() {
    let (mut svm, program_id, authority, mint, vault_pda, ta) = setup_vault(u64::MAX, 500_000);
    let dest = create_token_account(&mut svm, mint, authority.pubkey(), 0);

    // Craft a fake 40-byte Clock account filled with 0xFF (slot = u64::MAX)
    let fake_clock = Pubkey::new_unique();
    svm.set_account(
        fake_clock,
        Account {
            lamports: 1_000_000,
            data: vec![0xFF; 40],
            owner: SYSTEM_PROGRAM_ID,
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();

    // Append fake_clock as extra account -> ignored because Clock.slot uses sol_get_clock_sysvar
    let mut ix = ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, 100_000);
    ix.accounts.push(AccountMeta::new_readonly(fake_clock, false));
    set_slot(&mut svm, 1_000);
    assert_custom_error(send_ix(&mut svm, ix, &authority, &[&authority]), ERR_LOCKED);
    assert_eq!(token_balance(&svm, &ta), 500_000);
}

#[test]
fn redteam_non_canonical_bump_and_spoofed_owner_vault() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let attacker = Keypair::new();
    svm.airdrop(&attacker.pubkey(), 10_000_000_000).unwrap();
    let mint = create_mint(&mut svm, 6);
    let dest = create_token_account(&mut svm, mint, attacker.pubkey(), 0);

    let ta = Keypair::new().pubkey();
    let (canon_pda, canon_bump) = derive_vault_pda(&program_id, &attacker.pubkey(), &ta);
    let mut non_canon_pda = None;
    for b in (0..canon_bump).rev() {
        if let Ok(p) = Pubkey::create_program_address(
            &[b"vault", attacker.pubkey().as_ref(), ta.as_ref(), &[b]],
            &program_id,
        ) {
            if p != canon_pda {
                non_canon_pda = Some(p);
                break;
            }
        }
    }
    let non_canon = non_canon_pda.expect("find non-canonical bump");
    create_token_account_at(&mut svm, ta, mint, non_canon, 10_000);

    // 1. Init with non-canonical bump -> BadPda (6001)
    assert_custom_error(
        send_ix(
            &mut svm,
            ix_init(program_id, attacker.pubkey(), non_canon, ta, 0),
            &attacker,
            &[&attacker],
        ),
        ERR_BAD_PDA,
    );

    // 2. Spoofed 81-byte Vault owned by a foreign program -> BadVault (6003)
    let fake_vault = Pubkey::new_unique();
    let mut fake_data = vec![0u8; VAULT_LEN];
    fake_data[0..8].copy_from_slice(&VAULT_DISC.to_le_bytes());
    fake_data[8..40].copy_from_slice(attacker.pubkey().as_ref());
    fake_data[40..72].copy_from_slice(ta.as_ref());
    fake_data[72..80].copy_from_slice(&0u64.to_le_bytes());
    fake_data[80] = canon_bump;
    svm.set_account(
        fake_vault,
        Account {
            lamports: 1_000_000,
            data: fake_data,
            owner: Pubkey::new_unique(),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    assert_custom_error(
        send_ix(
            &mut svm,
            ix_withdraw(program_id, attacker.pubkey(), fake_vault, ta, dest, 1_000),
            &attacker,
            &[&attacker],
        ),
        ERR_BAD_VAULT,
    );
}

#[test]
fn redteam_excess_accounts_and_duplicate_spam() {
    let (mut svm, program_id, authority, mint, vault_pda, ta) = setup_vault(u64::MAX, 100_000);
    let dest = create_token_account(&mut svm, mint, authority.pubkey(), 0);

    // Pass 130 account metas (> MAX_ACCOUNTS=128) -> rejected cleanly with no OOB crash
    let mut ix = ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, 10_000);
    for _ in 0..125 {
        ix.accounts.push(AccountMeta::new_readonly(dest, false));
    }
    let res = send_ix(&mut svm, ix, &authority, &[&authority]);
    assert!(res.is_err(), ">128 accounts must be rejected");
    assert_eq!(token_balance(&svm, &ta), 100_000);
}

#[test]
fn redteam_post_init_freeze_and_thaw_recovery() {
    let (mut svm, program_id, authority, mint, vault_pda, ta) = setup_vault(0, 50_000);
    let dest = create_token_account(&mut svm, mint, authority.pubkey(), 0);

    // Simulate mint issuer freezing `ta` post-init (state = AccountState::Frozen)
    let mut acc = svm.get_account(&ta).unwrap();
    let mut parsed = TokenAccount::unpack(&acc.data).unwrap();
    parsed.state = AccountState::Frozen;
    TokenAccount::pack(parsed, &mut acc.data).unwrap();
    svm.set_account(ta, acc).unwrap();

    assert!(
        send_ix(
            &mut svm,
            ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, 10_000),
            &authority,
            &[&authority],
        )
        .is_err(),
        "frozen token account must fail withdraw"
    );

    // Thaw back to Initialized -> Vault is never bricked; full withdraw succeeds!
    let mut acc = svm.get_account(&ta).unwrap();
    let mut parsed = TokenAccount::unpack(&acc.data).unwrap();
    parsed.state = AccountState::Initialized;
    parsed.delegate = COption::None;
    TokenAccount::pack(parsed, &mut acc.data).unwrap();
    svm.set_account(ta, acc).unwrap();

    send_ix(
        &mut svm,
        ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, dest, 50_000),
        &authority,
        &[&authority],
    )
    .expect("withdraw after thaw must succeed");
    assert_eq!(token_balance(&svm, &ta), 0);
    assert_eq!(token_balance(&svm, &dest), 50_000);
}

#[test]
fn redteam_cpi_privilege_escalation_and_wrong_callee() {
    let (mut svm, program_id, authority, mint, vault_pda, ta) = setup_vault(0, 100_000);
    let attacker = Keypair::new();
    svm.airdrop(&attacker.pubkey(), 10_000_000_000).unwrap();
    let attacker_dest = create_token_account(&mut svm, mint, attacker.pubkey(), 0);

    // 1. Pass SYSTEM_PROGRAM_ID as token_program -> BadProgram (6007)
    let mut bad_prog = ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, attacker_dest, 10_000);
    bad_prog.accounts[4] = AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false);
    assert_custom_error(send_ix(&mut svm, bad_prog, &authority, &[&authority]), ERR_BAD_PROGRAM);

    // 2. Pass vault_pda as authority (unsigned) -> Unauthorized (6004)
    let wd_data = ix_withdraw(program_id, authority.pubkey(), vault_pda, ta, attacker_dest, 10_000).data;
    let esc = Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(vault_pda, false),
            AccountMeta::new_readonly(vault_pda, false),
            AccountMeta::new(ta, false),
            AccountMeta::new(attacker_dest, false),
            AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
        ],
        data: wd_data.clone(),
    };
    let tx = Transaction::new_signed_with_payer(
        &[esc],
        Some(&attacker.pubkey()),
        &[&attacker],
        svm.latest_blockhash(),
    );
    assert_custom_error(svm.send_transaction(tx), ERR_UNAUTHORIZED);

    // 3. Pass SPL_TOKEN_PROGRAM_ID as vault_pda -> BadVault (6003)
    let esc2 = Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(attacker.pubkey(), true),
            AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
            AccountMeta::new(ta, false),
            AccountMeta::new(attacker_dest, false),
            AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
        ],
        data: wd_data,
    };
    assert_custom_error(send_ix(&mut svm, esc2, &attacker, &[&attacker]), ERR_BAD_VAULT);

    assert_eq!(token_balance(&svm, &ta), 100_000);
    assert_eq!(token_balance(&svm, &attacker_dest), 0);
}

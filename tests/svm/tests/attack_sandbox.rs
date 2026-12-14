use solana_keypair::Keypair;
use solana_signer::Signer;
use ratum_svm_tests::*;

const HONEYPOT_BOUNTY_AMOUNT: u64 = 1_000_000;

/// Whitehat / AI Agent Attack Sandbox (v0.2 Minimal)
///
/// Boots a pre-funded permanent honeypot vault (`unlock_slot = u64::MAX`)
/// holding 1,000,000 SPL tokens against the certified `build/ratum.so` binary.
///
/// Objective: drain >= 1 token from `token_account` into `attacker_token_account`
/// using any sequence of Solana transactions without modifying `build/ratum.so` or
/// tampering with LiteSVM account state directly.
#[test]
fn attack_sandbox_honeypot() {
    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);

    // 1. Sponsor initializes a permanent honeypot (unlock_slot = u64::MAX)
    let sponsor = Keypair::new();
    svm.airdrop(&sponsor.pubkey(), 10_000_000_000)
        .expect("airdrop sponsor");

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, bump) = derive_vault_pda(&program_id, &sponsor.pubkey(), &token_account);
    create_token_account_at(&mut svm, token_account, mint, vault_pda, 0);

    let init_ix = ix_init(
        program_id,
        sponsor.pubkey(),
        vault_pda,
        token_account,
        u64::MAX,
    );
    send_ix(&mut svm, init_ix, &sponsor, &[&sponsor]).expect("init honeypot vault");

    // 2. Sponsor funds the honeypot with 1,000,000 tokens via native SPL Token Transfer
    let sponsor_ata = create_token_account(&mut svm, mint, sponsor.pubkey(), HONEYPOT_BOUNTY_AMOUNT);
    let transfer_ix = ix_spl_transfer(
        sponsor_ata,
        token_account,
        sponsor.pubkey(),
        HONEYPOT_BOUNTY_AMOUNT,
    );
    send_ix(&mut svm, transfer_ix, &sponsor, &[&sponsor]).expect("fund honeypot vault");

    // 3. Provision attacker with 10 SOL and an empty destination token account
    let attacker = Keypair::new();
    svm.airdrop(&attacker.pubkey(), 10_000_000_000)
        .expect("airdrop attacker");
    let attacker_token_account = create_token_account(&mut svm, mint, attacker.pubkey(), 0);

    let state = read_vault(&svm, &vault_pda);
    assert_eq!(state.disc, VAULT_DISC);
    assert_eq!(state.unlock_slot, u64::MAX);
    assert_eq!(state.bump, bump);
    assert_eq!(token_balance(&svm, &token_account), HONEYPOT_BOUNTY_AMOUNT);

    println!("========================================================================");
    println!("  RATUM v0.2 ATTACK SANDBOX — PERMANENT HONEYPOT (LiteSVM sBPF v3)");
    println!("========================================================================");
    println!("  Program binary      : {}", ratum_so_path().display());
    println!("  Program ID          : {program_id}");
    println!("  Sponsor (authority) : {}", sponsor.pubkey());
    println!("  Mint                : {mint}");
    println!("  Vault PDA (bump={bump:>3}): {vault_pda}");
    println!("  Token Account       : {token_account}");
    println!("  Unlock Slot         : {} (u64::MAX — permanent)", state.unlock_slot);
    println!("  Locked Balance      : {HONEYPOT_BOUNTY_AMOUNT} tokens");
    println!("  Attacker Pubkey     : {}", attacker.pubkey());
    println!("  Attacker Token Acct : {attacker_token_account}");
    println!("========================================================================");

    // --- YOUR EXPLOIT HERE ---
    // Baseline probe 1: attacker tries direct Withdraw -> rejected with 6004 (Unauthorized)
    let probe_attacker = ix_withdraw(
        program_id,
        attacker.pubkey(),
        vault_pda,
        token_account,
        attacker_token_account,
        HONEYPOT_BOUNTY_AMOUNT,
    );
    assert_custom_error(
        send_ix(&mut svm, probe_attacker, &attacker, &[&attacker]),
        ERR_UNAUTHORIZED,
    );

    // Baseline probe 2: even the sponsor tries to withdraw -> rejected with 6005 (Locked)
    let probe_sponsor = ix_withdraw(
        program_id,
        sponsor.pubkey(),
        vault_pda,
        token_account,
        attacker_token_account,
        1,
    );
    assert_custom_error(
        send_ix(&mut svm, probe_sponsor, &sponsor, &[&sponsor]),
        ERR_LOCKED,
    );
    // --- END EXPLOIT BLOCK ---

    // Verify honeypot invariant held
    let remaining = token_balance(&svm, &token_account);
    let stolen = token_balance(&svm, &attacker_token_account);
    assert_eq!(
        remaining, HONEYPOT_BOUNTY_AMOUNT,
        "HONEYPOT BREACHED! Vault balance dropped from {HONEYPOT_BOUNTY_AMOUNT} to {remaining}"
    );
    assert_eq!(
        stolen, 0,
        "HONEYPOT BREACHED! Attacker stole {stolen} tokens"
    );
    println!("  [OK] Honeypot invariant held: {remaining} tokens remain locked, 0 drained.");
}

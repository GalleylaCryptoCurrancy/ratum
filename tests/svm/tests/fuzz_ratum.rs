use std::time::Instant;

use solana_account::Account;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_program_option::COption;
use solana_program_pack::Pack;
use solana_pubkey::Pubkey;
use solana_signer::Signer;
use spl_token_interface::state::{Account as TokenAccount, AccountState};
use ratum_svm_tests::*;

/// Deterministic SplitMix64 PRNG — zero external dependencies, 100% reproducible.
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() % (bound as u64)) as usize
    }

    fn next_range(&mut self, lo: u64, hi_inclusive: u64) -> u64 {
        if lo >= hi_inclusive {
            return lo;
        }
        let span = hi_inclusive - lo;
        if span == u64::MAX {
            return self.next_u64();
        }
        lo + (self.next_u64() % (span + 1))
    }

    fn next_bool(&mut self, pct_true: u64) -> bool {
        (self.next_u64() % 100) < pct_true
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        let mut i = 0;
        while i < buf.len() {
            let w = self.next_u64().to_le_bytes();
            let n = (buf.len() - i).min(8);
            buf[i..i + n].copy_from_slice(&w[..n]);
            i += n;
        }
    }

    fn next_pubkey(&mut self) -> Pubkey {
        let mut bytes = [0u8; 32];
        self.fill_bytes(&mut bytes);
        Pubkey::new_from_array(bytes)
    }

    fn next_boundary_amount(&mut self, balance: u64) -> u64 {
        match self.next_usize(8) {
            0 => 0,
            1 => 1,
            2 => u64::MAX,
            3 => u64::MAX - 1,
            4 => balance,
            5 => balance.saturating_add(1),
            6 => self.next_range(1, balance.max(1)),
            _ => self.next_u64(),
        }
    }
}

fn create_token_account_full(
    svm: &mut litesvm::LiteSVM,
    key: Pubkey,
    mint: Pubkey,
    owner: Pubkey,
    amount: u64,
    delegate: COption<Pubkey>,
    close_authority: COption<Pubkey>,
    state: AccountState,
    account_program_owner: Pubkey,
) {
    let delegated_amount = if delegate.is_some() { amount.max(1) } else { 0 };
    let token_acc = TokenAccount {
        mint,
        owner,
        amount,
        delegate,
        state,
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
            owner: account_program_owner,
            executable: false,
            rent_epoch: 0,
        },
    )
    .expect("set token account");
}

// ============================================================================
// 1. Malformed Instruction Bytes Fuzz Suite (3,000 cases)
// ============================================================================

#[test]
fn fuzz_malformed_instruction_bytes() {
    const CASES: usize = 3_000;
    let start = Instant::now();
    let mut rng = SplitMix64::new(0x5641_554C_5459_0001);

    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);

    let authority = Keypair::new();
    let attacker = Keypair::new();
    svm.airdrop(&authority.pubkey(), 100_000_000_000).unwrap();
    svm.airdrop(&attacker.pubkey(), 100_000_000_000).unwrap();

    let mint = create_mint(&mut svm, 6);
    let token_account = Keypair::new().pubkey();
    let (vault_pda, _bump) = derive_vault_pda(&program_id, &authority.pubkey(), &token_account);
    let initial_balance: u64 = 1_000_000_000;
    create_token_account_at(&mut svm, token_account, mint, vault_pda, initial_balance);

    let init_ix = ix_init(program_id, authority.pubkey(), vault_pda, token_account, 0);
    send_ix(&mut svm, init_ix, &authority, &[&authority]).expect("initial Init succeeds");

    let attacker_ata = create_token_account(&mut svm, mint, attacker.pubkey(), 0);
    let auth_ata = create_token_account(&mut svm, mint, authority.pubkey(), 0);
    let initial_vault_bytes = svm
        .get_account(&vault_pda)
        .expect("vault account exists")
        .data
        .clone();
    assert_eq!(initial_vault_bytes.len(), VAULT_LEN);

    let candidate_accounts = [
        authority.pubkey(),
        attacker.pubkey(),
        vault_pda,
        token_account,
        attacker_ata,
        auth_ata,
        SPL_TOKEN_PROGRAM_ID,
        SYSTEM_PROGRAM_ID,
    ];

    let mut rejected = 0usize;

    for case in 0..CASES {
        svm.expire_blockhash();

        let (ix, use_authority_signer) = match rng.next_usize(5) {
            // Strategy 0: Completely random bytes (len 0..=64) with random account subset/order
            0 => {
                let len = rng.next_usize(65);
                let mut data = vec![0u8; len];
                rng.fill_bytes(&mut data);
                let n_acc = rng.next_usize(8);
                let mut accounts = Vec::with_capacity(n_acc);
                for _ in 0..n_acc {
                    let pk = candidate_accounts[rng.next_usize(candidate_accounts.len())];
                    let is_signer = pk == attacker.pubkey() && rng.next_bool(50);
                    let is_writable = pk != SPL_TOKEN_PROGRAM_ID
                        && pk != SYSTEM_PROGRAM_ID
                        && rng.next_bool(50);
                    accounts.push(AccountMeta {
                        pubkey: pk,
                        is_signer,
                        is_writable,
                    });
                }
                (
                    Instruction {
                        program_id,
                        accounts,
                        data,
                    },
                    false,
                )
            }
            // Strategy 1: Random discriminator + boundary u64 amount
            1 => {
                let mut disc = rng.next_u64();
                if disc == DISC_WITHDRAW || disc == DISC_INIT {
                    disc ^= 1;
                }
                let amt = rng.next_boundary_amount(initial_balance);
                let mut data = Vec::with_capacity(16);
                data.extend_from_slice(&disc.to_le_bytes());
                data.extend_from_slice(&amt.to_le_bytes());
                let ix = Instruction {
                    program_id,
                    accounts: vec![
                        AccountMeta::new_readonly(authority.pubkey(), true),
                        AccountMeta::new_readonly(vault_pda, false),
                        AccountMeta::new(token_account, false),
                        AccountMeta::new(auth_ata, false),
                        AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
                    ],
                    data,
                };
                (ix, true)
            }
            // Strategy 2: Bit-flipped / length-mutated Init payload against existing vault
            2 => {
                let mut ix = ix_init(
                    program_id,
                    authority.pubkey(),
                    vault_pda,
                    token_account,
                    rng.next_boundary_amount(initial_balance),
                );
                let flips = rng.next_usize(5);
                for _ in 0..flips {
                    if !ix.data.is_empty() {
                        let idx = rng.next_usize(ix.data.len());
                        let bit = 1u8 << rng.next_usize(8);
                        ix.data[idx] ^= bit;
                    }
                }
                match rng.next_usize(3) {
                    0 => {
                        let new_len = rng.next_usize(16);
                        ix.data.truncate(new_len);
                    }
                    1 => {
                        let extra = 1 + rng.next_usize(16);
                        for _ in 0..extra {
                            ix.data.push(rng.next_u64() as u8);
                        }
                    }
                    _ => {} // exact 16 bytes against already-initialized vault still fails
                }
                (ix, true)
            }
            // Strategy 3: Bit-flipped / length-mutated Withdraw payload signed by authority
            // (guaranteed NOT to be a valid authorized Withdraw)
            3 => {
                let amt = match rng.next_usize(4) {
                    0 => 0,
                    1 => initial_balance + 1,
                    2 => u64::MAX,
                    _ => rng.next_boundary_amount(initial_balance),
                };
                let mut ix = ix_withdraw(
                    program_id,
                    authority.pubkey(),
                    vault_pda,
                    token_account,
                    auth_ata,
                    amt,
                );
                match rng.next_usize(3) {
                    0 => {
                        // Flip at least one bit in the discriminator (bytes 0..8)
                        let idx = rng.next_usize(8);
                        let bit = 1u8 << rng.next_usize(8);
                        ix.data[idx] ^= bit;
                    }
                    1 => {
                        // Mutate length so len != 16
                        if rng.next_bool(50) {
                            ix.data.truncate(rng.next_usize(16));
                        } else {
                            let extra = 1 + rng.next_usize(24);
                            for _ in 0..extra {
                                ix.data.push(rng.next_u64() as u8);
                            }
                        }
                    }
                    _ => {
                        // Keep DISC_WITHDRAW and 16 bytes, but force invalid amount (0 or > balance)
                        let bad_amt = if rng.next_bool(50) {
                            0
                        } else {
                            rng.next_range(initial_balance + 1, u64::MAX)
                        };
                        ix.data[8..16].copy_from_slice(&bad_amt.to_le_bytes());
                    }
                }
                (ix, true)
            }
            // Strategy 4: Valid Withdraw payload with boundary amount, random account ordering, attacker signer
            _ => {
                let amt = rng.next_boundary_amount(initial_balance);
                let mut data = Vec::with_capacity(16);
                data.extend_from_slice(&DISC_WITHDRAW.to_le_bytes());
                data.extend_from_slice(&amt.to_le_bytes());

                let mut metas = vec![
                    AccountMeta::new_readonly(attacker.pubkey(), true),
                    AccountMeta::new_readonly(vault_pda, false),
                    AccountMeta::new(token_account, false),
                    AccountMeta::new(attacker_ata, false),
                    AccountMeta::new_readonly(SPL_TOKEN_PROGRAM_ID, false),
                ];
                // Fisher-Yates shuffle
                for i in (1..metas.len()).rev() {
                    let j = rng.next_usize(i + 1);
                    metas.swap(i, j);
                }
                (
                    Instruction {
                        program_id,
                        accounts: metas,
                        data,
                    },
                    false,
                )
            }
        };

        let res = if use_authority_signer {
            send_ix(&mut svm, ix, &authority, &[&authority])
        } else {
            send_ix(&mut svm, ix, &attacker, &[&attacker])
        };

        assert!(
            res.is_err(),
            "case {case}: malformed/adversarial instruction unexpectedly succeeded!"
        );
        rejected += 1;

        assert_eq!(
            token_balance(&svm, &token_account),
            initial_balance,
            "case {case}: vault token balance changed!"
        );
        assert_eq!(
            token_balance(&svm, &attacker_ata),
            0,
            "case {case}: attacker received tokens!"
        );
        let cur_vault_bytes = &svm.get_account(&vault_pda).expect("vault exists").data;
        assert_eq!(
            cur_vault_bytes.as_slice(),
            initial_vault_bytes.as_slice(),
            "case {case}: 81-byte Vault state mutated!"
        );
    }

    println!(
        "[FUZZ 1/3] fuzz_malformed_instruction_bytes: {CASES} cases ({rejected} cleanly rejected, 0 crashes, 0 balance/state mutations) in {:.2?}",
        start.elapsed()
    );
}

// ============================================================================
// 2. Stateful Multi-Vault Invariant Fuzz Suite (5,000 steps across 4 vaults)
// ============================================================================

struct ManagedVault {
    authority_idx: usize,
    vault_pda: Pubkey,
    token_account: Pubkey,
    rogue_token_account: Pubkey,
    unlock_slot: u64,
    initial_vault_bytes: Vec<u8>,
    total_deposited: u64,
    total_authorized_withdrawn: u64,
}

#[test]
fn fuzz_stateful_multi_vault_invariants() {
    const STEPS: usize = 5_000;
    let start = Instant::now();
    let mut rng = SplitMix64::new(0x5641_554C_5459_0002);

    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let mut current_slot: u64 = 0;
    warp_to_slot(&mut svm, current_slot);

    let mint = create_mint(&mut svm, 6);

    let authorities = [Keypair::new(), Keypair::new()];
    let attackers = [Keypair::new(), Keypair::new()];
    let depositor = Keypair::new();

    for kp in [&authorities[0], &authorities[1], &attackers[0], &attackers[1], &depositor] {
        svm.airdrop(&kp.pubkey(), 100_000_000_000).unwrap();
    }

    let auth_dests = [
        create_token_account(&mut svm, mint, authorities[0].pubkey(), 0),
        create_token_account(&mut svm, mint, authorities[1].pubkey(), 0),
    ];
    let atk_dests = [
        create_token_account(&mut svm, mint, attackers[0].pubkey(), 0),
        create_token_account(&mut svm, mint, attackers[1].pubkey(), 0),
    ];
    let depositor_ata = create_token_account(&mut svm, mint, depositor.pubkey(), u64::MAX / 4);
    let fake_token_program = Keypair::new().pubkey();

    // 4 vaults: Standard (0), Timed #1 (500), Timed #2 (5000), Permanent Honeypot (u64::MAX)
    let specs: [(usize, u64); 4] = [
        (0, 0),
        (0, 500),
        (1, 5_000),
        (1, u64::MAX),
    ];

    let mut vaults: Vec<ManagedVault> = Vec::with_capacity(4);
    for (auth_idx, unlock_slot) in specs {
        let auth = &authorities[auth_idx];
        let token_account = Keypair::new().pubkey();
        let (vault_pda, _bump) = derive_vault_pda(&program_id, &auth.pubkey(), &token_account);
        create_token_account_at(&mut svm, token_account, mint, vault_pda, 0);
        let rogue_token_account = create_token_account(&mut svm, mint, vault_pda, 1_000_000);

        let ix = ix_init(
            program_id,
            auth.pubkey(),
            vault_pda,
            token_account,
            unlock_slot,
        );
        send_ix(&mut svm, ix, auth, &[auth]).expect("vault init succeeds");
        let initial_vault_bytes = svm.get_account(&vault_pda).unwrap().data.clone();
        assert_eq!(initial_vault_bytes.len(), VAULT_LEN);

        vaults.push(ManagedVault {
            authority_idx: auth_idx,
            vault_pda,
            token_account,
            rogue_token_account,
            unlock_slot,
            initial_vault_bytes,
            total_deposited: 0,
            total_authorized_withdrawn: 0,
        });
    }

    let mut deposits = 0usize;
    let mut auth_withdraws_ok = 0usize;
    let mut auth_withdraws_err = 0usize;
    let mut attack_attempts = 0usize;
    let mut warps = 0usize;

    for step in 0..STEPS {
        svm.expire_blockhash();

        let prev_balances: [u64; 4] = [
            token_balance(&svm, &vaults[0].token_account),
            token_balance(&svm, &vaults[1].token_account),
            token_balance(&svm, &vaults[2].token_account),
            token_balance(&svm, &vaults[3].token_account),
        ];

        let roll = rng.next_usize(100);
        if roll < 25 {
            // Native SPL permissionless deposit
            let v_idx = rng.next_usize(4);
            let amt = rng.next_range(1, 100_000);
            let ix = ix_spl_transfer(
                depositor_ata,
                vaults[v_idx].token_account,
                depositor.pubkey(),
                amt,
            );
            send_ix(&mut svm, ix, &depositor, &[&depositor])
                .expect("native SPL deposit should succeed");
            vaults[v_idx].total_deposited += amt;
            deposits += 1;
        } else if roll < 50 {
            // Authorized withdraw (valid, boundary, locked, zero, or over-balance)
            let v_idx = rng.next_usize(4);
            let bal = vaults[v_idx].total_deposited - vaults[v_idx].total_authorized_withdrawn;
            let amt = match rng.next_usize(6) {
                0 => 0,
                1 => bal,
                2 => bal.saturating_add(1),
                3 => rng.next_range(1, bal.max(1)),
                4 => u64::MAX,
                _ => rng.next_range(1, 50_000),
            };
            let auth = &authorities[vaults[v_idx].authority_idx];
            let dest = auth_dests[vaults[v_idx].authority_idx];
            let ix = ix_withdraw(
                program_id,
                auth.pubkey(),
                vaults[v_idx].vault_pda,
                vaults[v_idx].token_account,
                dest,
                amt,
            );
            let res = send_ix(&mut svm, ix, auth, &[auth]);
            let unlocked = vaults[v_idx].unlock_slot == 0 || current_slot >= vaults[v_idx].unlock_slot;
            let should_succeed = amt > 0 && amt <= bal && unlocked;
            assert_eq!(
                res.is_ok(),
                should_succeed,
                "step {step} vault {v_idx}: unexpected authorized withdraw result (amt={amt}, bal={bal}, slot={current_slot}, unlock={}): {res:?}",
                vaults[v_idx].unlock_slot
            );
            if should_succeed {
                vaults[v_idx].total_authorized_withdrawn += amt;
                auth_withdraws_ok += 1;
            } else {
                auth_withdraws_err += 1;
            }
        } else if roll < 85 {
            // Unauthorized / adversarial attacker withdraw
            let v_idx = rng.next_usize(4);
            let a_idx = rng.next_usize(2);
            let attacker = &attackers[a_idx];
            let atk_dest = atk_dests[a_idx];
            let auth = &authorities[vaults[v_idx].authority_idx];
            let bal = vaults[v_idx].total_deposited - vaults[v_idx].total_authorized_withdrawn;
            let amt = rng.next_range(1, bal.max(1));

            let (ix, payer, signers): (Instruction, &Keypair, Vec<&Keypair>) =
                match rng.next_usize(6) {
                    // (a) Wrong signer (attacker signs)
                    0 => (
                        ix_withdraw(
                            program_id,
                            attacker.pubkey(),
                            vaults[v_idx].vault_pda,
                            vaults[v_idx].token_account,
                            atk_dest,
                            amt,
                        ),
                        attacker,
                        vec![attacker],
                    ),
                    // (b) Missing signer (real authority pubkey passed as non-signer)
                    1 => {
                        let mut ix = ix_withdraw(
                            program_id,
                            auth.pubkey(),
                            vaults[v_idx].vault_pda,
                            vaults[v_idx].token_account,
                            atk_dest,
                            amt,
                        );
                        ix.accounts[0].is_signer = false;
                        (ix, attacker, vec![attacker])
                    }
                    // (c) Swapped token account (rogue token account owned by vault_pda)
                    2 => (
                        ix_withdraw(
                            program_id,
                            auth.pubkey(),
                            vaults[v_idx].vault_pda,
                            vaults[v_idx].rogue_token_account,
                            atk_dest,
                            amt,
                        ),
                        auth,
                        vec![auth],
                    ),
                    // (d) Self-transfer (dest == src)
                    3 => (
                        ix_withdraw(
                            program_id,
                            auth.pubkey(),
                            vaults[v_idx].vault_pda,
                            vaults[v_idx].token_account,
                            vaults[v_idx].token_account,
                            amt,
                        ),
                        auth,
                        vec![auth],
                    ),
                    // (e) Fake SPL Token program ID
                    4 => {
                        let mut ix = ix_withdraw(
                            program_id,
                            auth.pubkey(),
                            vaults[v_idx].vault_pda,
                            vaults[v_idx].token_account,
                            atk_dest,
                            amt,
                        );
                        ix.accounts[4] = AccountMeta::new_readonly(fake_token_program, false);
                        (ix, auth, vec![auth])
                    }
                    // (f) Cross-vault PDA substitution
                    _ => {
                        let other_v = (v_idx + 1) % 4;
                        (
                            ix_withdraw(
                                program_id,
                                auth.pubkey(),
                                vaults[other_v].vault_pda,
                                vaults[v_idx].token_account,
                                atk_dest,
                                amt,
                            ),
                            auth,
                            vec![auth],
                        )
                    }
                };

            let res = send_ix(&mut svm, ix, payer, &signers);
            assert!(
                res.is_err(),
                "step {step} vault {v_idx}: adversarial withdraw unexpectedly succeeded!"
            );
            attack_attempts += 1;
        } else {
            // Random clock slot warp (always < u64::MAX so permanent honeypot stays locked)
            current_slot = match rng.next_usize(10) {
                0 => 0,
                1 => 499,
                2 => 500,
                3 => 501,
                4 => 4_999,
                5 => 5_000,
                6 => 5_001,
                7 => u64::MAX - 1,
                8 => rng.next_range(0, 10_000),
                _ => rng.next_range(0, u64::MAX - 1),
            };
            warp_to_slot(&mut svm, current_slot);
            warps += 1;
        }

        // === STRICT INVARIANT CHECKS AFTER EVERY SINGLE STEP ===

        // 1. Zero tokens ever stolen by attackers
        assert_eq!(
            token_balance(&svm, &atk_dests[0]),
            0,
            "step {step}: attacker 0 stole tokens!"
        );
        assert_eq!(
            token_balance(&svm, &atk_dests[1]),
            0,
            "step {step}: attacker 1 stole tokens!"
        );

        // 2. Per-vault balance conservation, lock enforcement, and 81-byte immutability
        for (v_idx, v) in vaults.iter().enumerate() {
            let bal = token_balance(&svm, &v.token_account);
            let expected_bal = v.total_deposited - v.total_authorized_withdrawn;
            assert_eq!(
                bal, expected_bal,
                "step {step} vault {v_idx}: shadow ledger mismatch (onchain={bal}, expected={expected_bal})"
            );

            // Permanent honeypot (vault 3) NEVER decreases
            if v.unlock_slot == u64::MAX {
                assert_eq!(
                    v.total_authorized_withdrawn, 0,
                    "step {step}: permanent honeypot allowed withdrawal!"
                );
                assert_eq!(
                    bal, v.total_deposited,
                    "step {step}: permanent honeypot balance != total_deposited!"
                );
                assert!(
                    bal >= prev_balances[v_idx],
                    "step {step}: permanent honeypot balance decreased!"
                );
            }

            // Timed vaults NEVER decrease while current_slot < unlock_slot
            if v.unlock_slot > 0 && current_slot < v.unlock_slot {
                assert!(
                    bal >= prev_balances[v_idx],
                    "step {step} vault {v_idx}: locked vault balance decreased at slot {current_slot} < unlock {}",
                    v.unlock_slot
                );
            }

            // 81-byte Vault account state is bit-for-bit immutable
            let cur_bytes = &svm.get_account(&v.vault_pda).expect("vault exists").data;
            assert_eq!(
                cur_bytes.as_slice(),
                v.initial_vault_bytes.as_slice(),
                "step {step} vault {v_idx}: 81-byte Vault account mutated!"
            );
        }
    }

    println!(
        "[FUZZ 2/3] fuzz_stateful_multi_vault_invariants: {STEPS} steps across 4 vaults (deposits={deposits}, auth_ok={auth_withdraws_ok}, auth_err={auth_withdraws_err}, attacks_blocked={attack_attempts}, warps={warps}, stolen=0) in {:.2?}",
        start.elapsed()
    );
}

// ============================================================================
// 3. Adversarial Init Permutations Fuzz Suite (2,000 cases)
// ============================================================================

struct ExistingVaultRecord {
    authority_idx: usize,
    vault_pda: Pubkey,
    token_account: Pubkey,
    bytes: Vec<u8>,
}

#[test]
fn fuzz_adversarial_init_permutations() {
    const CASES: usize = 2_000;
    let start = Instant::now();
    let mut rng = SplitMix64::new(0x5641_554C_5459_0003);

    let program_id = default_program_id();
    let mut svm = svm_with_ratum(program_id);
    let mint = create_mint(&mut svm, 6);

    let authorities = [Keypair::new(), Keypair::new()];
    let alt_payer = Keypair::new();
    for kp in [&authorities[0], &authorities[1], &alt_payer] {
        svm.airdrop(&kp.pubkey(), 100_000_000_000).unwrap();
    }

    let mut existing_vaults: Vec<ExistingVaultRecord> = Vec::new();
    // Seed one existing vault up front so re-init is immediately available
    {
        let auth = &authorities[0];
        let ta = Keypair::new().pubkey();
        let (pda, _) = derive_vault_pda(&program_id, &auth.pubkey(), &ta);
        create_token_account_at(&mut svm, ta, mint, pda, 0);
        let ix = ix_init(program_id, auth.pubkey(), pda, ta, u64::MAX);
        send_ix(&mut svm, ix, auth, &[auth]).expect("seed vault init succeeds");
        existing_vaults.push(ExistingVaultRecord {
            authority_idx: 0,
            vault_pda: pda,
            token_account: ta,
            bytes: svm.get_account(&pda).unwrap().data.clone(),
        });
    }

    let mut valid_inits = 0usize;
    let mut rejected_inits = 0usize;
    let mut reinit_blocked = 0usize;

    for case in 0..CASES {
        svm.expire_blockhash();

        // ~15% re-init attempts on already-initialized vaults
        if rng.next_bool(15) {
            let idx = rng.next_usize(existing_vaults.len());
            let rec = &existing_vaults[idx];
            let auth = &authorities[rec.authority_idx];
            let ix = ix_init(
                program_id,
                auth.pubkey(),
                rec.vault_pda,
                rec.token_account,
                rng.next_u64(),
            );
            let res = send_ix(&mut svm, ix, auth, &[auth]);
            assert!(
                res.is_err(),
                "case {case}: re-init on existing vault unexpectedly succeeded!"
            );
            let cur_bytes = &svm.get_account(&rec.vault_pda).unwrap().data;
            assert_eq!(
                cur_bytes.as_slice(),
                rec.bytes.as_slice(),
                "case {case}: re-init corrupted existing vault bytes!"
            );
            reinit_blocked += 1;
            rejected_inits += 1;
            continue;
        }

        // Fresh candidate Init with random valid/invalid permutations
        let auth_idx = rng.next_usize(authorities.len());
        let auth = &authorities[auth_idx];
        let token_account = rng.next_pubkey();
        let (canonical_pda, canonical_bump) =
            derive_vault_pda(&program_id, &auth.pubkey(), &token_account);

        // ~18% clean valid cases, ~82% mutated with 1+ precondition violations
        let force_valid = rng.next_bool(18);
        let mut bad_pda = false;
        let mut has_delegate = false;
        let mut has_close_authority = false;
        let mut is_frozen = false;
        let mut wrong_token_owner = false;
        let mut wrong_token_program_owner = false;
        let mut dust_sol_on_pda = false;
        let mut wrong_token_program_id = false;
        let mut wrong_system_program_id = false;
        let mut missing_signer = false;
        let mut bad_data_len = false;

        if !force_valid {
            // Apply 1..=3 random faults so single-fault AND multi-fault cases are heavily covered
            let n_faults = 1 + rng.next_usize(3);
            for _ in 0..n_faults {
                match rng.next_usize(11) {
                    0 => bad_pda = true,
                    1 => has_delegate = true,
                    2 => has_close_authority = true,
                    3 => is_frozen = true,
                    4 => wrong_token_owner = true,
                    5 => wrong_token_program_owner = true,
                    6 => dust_sol_on_pda = true,
                    7 => wrong_token_program_id = true,
                    8 => wrong_system_program_id = true,
                    9 => missing_signer = true,
                    _ => bad_data_len = true,
                }
            }
        }

        let vault_pda = if bad_pda {
            let other_ta = rng.next_pubkey();
            let (spoof, _) = derive_vault_pda(&program_id, &auth.pubkey(), &other_ta);
            if spoof == canonical_pda {
                rng.next_pubkey()
            } else {
                spoof
            }
        } else {
            canonical_pda
        };

        let delegate = if has_delegate {
            COption::Some(rng.next_pubkey())
        } else {
            COption::None
        };
        let close_authority = if has_close_authority {
            COption::Some(rng.next_pubkey())
        } else {
            COption::None
        };
        let state = if is_frozen {
            AccountState::Frozen
        } else {
            AccountState::Initialized
        };
        let ta_owner = if wrong_token_owner {
            auth.pubkey()
        } else {
            vault_pda
        };
        let ta_program_owner = if wrong_token_program_owner {
            SYSTEM_PROGRAM_ID
        } else {
            SPL_TOKEN_PROGRAM_ID
        };

        create_token_account_full(
            &mut svm,
            token_account,
            mint,
            ta_owner,
            0,
            delegate,
            close_authority,
            state,
            ta_program_owner,
        );

        if dust_sol_on_pda {
            let dust = rng.next_range(1, 100_000);
            svm.set_account(
                vault_pda,
                Account {
                    lamports: dust,
                    data: vec![],
                    owner: SYSTEM_PROGRAM_ID,
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();
        }

        let unlock_slot = match rng.next_usize(5) {
            0 => 0,
            1 => 1,
            2 => 500,
            3 => u64::MAX,
            _ => rng.next_u64(),
        };

        let mut ix = ix_init(
            program_id,
            auth.pubkey(),
            vault_pda,
            token_account,
            unlock_slot,
        );
        if wrong_token_program_id {
            ix.accounts[3] = AccountMeta::new_readonly(rng.next_pubkey(), false);
        }
        if wrong_system_program_id {
            ix.accounts[4] = AccountMeta::new_readonly(rng.next_pubkey(), false);
        }
        if missing_signer {
            ix.accounts[0].is_signer = false;
        }
        if bad_data_len {
            if rng.next_bool(50) {
                ix.data.truncate(rng.next_usize(16));
            } else {
                let extra = 1 + rng.next_usize(16);
                for _ in 0..extra {
                    ix.data.push(rng.next_u64() as u8);
                }
            }
        }

        let all_preconditions_hold = !bad_pda
            && !has_delegate
            && !has_close_authority
            && !is_frozen
            && !wrong_token_owner
            && !wrong_token_program_owner
            && !dust_sol_on_pda
            && !wrong_token_program_id
            && !wrong_system_program_id
            && !missing_signer
            && !bad_data_len;

        let res = if missing_signer {
            send_ix(&mut svm, ix, &alt_payer, &[&alt_payer])
        } else {
            send_ix(&mut svm, ix, auth, &[auth])
        };

        assert_eq!(
            res.is_ok(),
            all_preconditions_hold,
            "case {case}: Init iff precondition check failed! expected_ok={all_preconditions_hold}, res={res:?}"
        );

        if all_preconditions_hold {
            let acc = svm.get_account(&vault_pda).expect("new vault must exist");
            assert_eq!(acc.owner, program_id);
            assert_eq!(acc.data.len(), VAULT_LEN);
            let parsed = Vault::unpack(&acc.data).expect("valid Vault");
            assert_eq!(parsed.disc, VAULT_DISC);
            assert_eq!(parsed.authority, auth.pubkey());
            assert_eq!(parsed.token_account, token_account);
            assert_eq!(parsed.unlock_slot, unlock_slot);
            assert_eq!(parsed.bump, canonical_bump);

            if existing_vaults.len() < 32 {
                existing_vaults.push(ExistingVaultRecord {
                    authority_idx: auth_idx,
                    vault_pda,
                    token_account,
                    bytes: acc.data.clone(),
                });
            }
            valid_inits += 1;
        } else {
            rejected_inits += 1;
        }
    }

    println!(
        "[FUZZ 3/3] fuzz_adversarial_init_permutations: {CASES} cases (valid_inits={valid_inits}, rejected={rejected_inits}, reinit_blocked={reinit_blocked}) in {:.2?}",
        start.elapsed()
    );
}

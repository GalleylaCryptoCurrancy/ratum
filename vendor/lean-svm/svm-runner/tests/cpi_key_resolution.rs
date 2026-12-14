use {
    litesvm::{types::TransactionResult, LiteSVM},
    solana_account::Account,
    solana_address::{address, Address},
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::{
        path::PathBuf,
        process::Command,
        sync::{Mutex, OnceLock},
    },
};

const SYSTEM_PROGRAM_ID: Address = address!("11111111111111111111111111111111");
const INITIAL_PAYEE_LAMPORTS: u64 = 2_000_000;
const TRANSFER_LAMPORTS: u64 = 1_000;

fn load_so() -> &'static [u8] {
    static SO: OnceLock<Vec<u8>> = OnceLock::new();
    static BUILD_LOCK: Mutex<()> = Mutex::new(());
    SO.get_or_init(|| {
        let _guard = BUILD_LOCK.lock().unwrap();
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let so_path = root.join("build/cpi_key_resolution.so");
        let lean_path = root.join("Examples/CpiKeyResolution.lean");

        let needs_build = match (std::fs::metadata(&so_path), std::fs::metadata(&lean_path)) {
            (Ok(so_m), Ok(lean_m)) => so_m.modified().ok() < lean_m.modified().ok(),
            _ => true,
        };

        if needs_build {
            let mut path_env = std::env::var("PATH").unwrap_or_default();
            if let Ok(home) = std::env::var("HOME") {
                path_env = format!("{home}/.elan/bin:{path_env}");
            }
            for args in [
                &["build", "Examples.CpiKeyResolution"][..],
                &[
                    "exe",
                    "lean-svm",
                    "build",
                    "Examples.CpiKeyResolution",
                    "Examples.CpiKeyResolution.entrypoint",
                    "-o",
                    "build/cpi_key_resolution.so",
                    "--certify",
                ][..],
            ] {
                let status = Command::new("lake")
                    .args(args)
                    .current_dir(&root)
                    .env("PATH", &path_env)
                    .status()
                    .expect("failed to invoke lake");
                assert!(status.success(), "lake {args:?} failed");
            }
        }

        std::fs::read(&so_path).expect("failed to read build/cpi_key_resolution.so")
    })
}

fn run_case(case_tag: u8) -> (LiteSVM, Address, TransactionResult) {
    let mut svm = LiteSVM::new();
    let program_id = Address::new_unique();
    svm.add_program(program_id, load_so()).unwrap();

    let payer = Keypair::new();
    let payee = Address::new_unique();
    let unused = Address::new_unique();

    svm.airdrop(&payer.pubkey(), 10_000_000).unwrap();
    for addr in [payee, unused] {
        svm.set_account(
            addr,
            Account {
                lamports: INITIAL_PAYEE_LAMPORTS,
                data: vec![],
                owner: SYSTEM_PROGRAM_ID,
                ..Default::default()
            },
        )
        .unwrap();
    }

    let ix = Instruction {
        program_id,
        accounts: vec![
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(payee, false),
            AccountMeta::new_readonly(unused, false),
        ],
        data: vec![case_tag],
    };
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], msg, svm.latest_blockhash());
    let res = svm.send_transaction(tx);
    (svm, payee, res)
}

#[test]
fn cpi_key_resolution_case0_ordinary_order() {
    let (svm, payee, res) = run_case(0);
    res.expect("case 0 (ordinary order) must succeed");
    assert_eq!(
        svm.get_account(&payee).unwrap().lamports,
        INITIAL_PAYEE_LAMPORTS + TRANSFER_LAMPORTS
    );
}

#[test]
fn cpi_key_resolution_case1_reordered_infos() {
    let (svm, payee, res) = run_case(1);
    res.expect("case 1 (reordered infos) must resolve by pubkey and succeed");
    assert_eq!(
        svm.get_account(&payee).unwrap().lamports,
        INITIAL_PAYEE_LAMPORTS + TRANSFER_LAMPORTS
    );
}

#[test]
fn cpi_key_resolution_case2_extra_unused_info() {
    let (svm, payee, res) = run_case(2);
    res.expect("case 2 (extra unused info) must succeed");
    assert_eq!(
        svm.get_account(&payee).unwrap().lamports,
        INITIAL_PAYEE_LAMPORTS + TRANSFER_LAMPORTS
    );
}

#[test]
fn cpi_key_resolution_case3_missing_account() {
    let (svm, payee, res) = run_case(3);
    let err = res.expect_err("case 3 (missing payee info) must fail");
    assert!(
        format!("{:?}", err.err).contains("MissingAccount"),
        "expected MissingAccount, got {:?}",
        err.err
    );
    assert_eq!(svm.get_account(&payee).unwrap().lamports, INITIAL_PAYEE_LAMPORTS);
}

#[test]
fn cpi_key_resolution_case4_duplicate_meta_reordered_infos() {
    let (svm, payee, res) = run_case(4);
    res.expect("case 4 (duplicate meta + reordered infos) must succeed");
    assert_eq!(
        svm.get_account(&payee).unwrap().lamports,
        INITIAL_PAYEE_LAMPORTS + TRANSFER_LAMPORTS
    );
}

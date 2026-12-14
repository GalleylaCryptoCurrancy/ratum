use {
    litesvm::LiteSVM,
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

const BLAKE3_FEATURE_ID: Address = address!("HTW2pSyErTj4BV6KBM9NZ9VBUJVxt7sacNWcf76wtzb3");

fn assert_sbpf_v3_elf(elf: &[u8]) {
    assert!(elf.len() >= 64, "ELF truncated");
    assert_eq!(&elf[0..4], b"\x7fELF", "bad ELF magic");
    assert_eq!(u16::from_le_bytes(elf[18..20].try_into().unwrap()), 247, "must be EM_BPF (247)");
    assert_eq!(u32::from_le_bytes(elf[48..52].try_into().unwrap()), 3, "must be sBPF v3");
}

fn load_so() -> &'static [u8] {
    static SO: OnceLock<Vec<u8>> = OnceLock::new();
    static BUILD_LOCK: Mutex<()> = Mutex::new(());
    SO.get_or_init(|| {
        let _guard = BUILD_LOCK.lock().unwrap();
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
        let so_path = root.join("build/blake3_secp256k1.so");
        let lean_path = root.join("Examples/Blake3Secp256k1.lean");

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
                &["build", "Examples.Blake3Secp256k1"][..],
                &[
                    "exe",
                    "lean-svm",
                    "build",
                    "Examples.Blake3Secp256k1",
                    "Examples.Blake3Secp256k1.entrypoint",
                    "-o",
                    "build/blake3_secp256k1.so",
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

        let bytes = std::fs::read(&so_path).expect("failed to read build/blake3_secp256k1.so");
        assert_sbpf_v3_elf(&bytes);
        bytes
    })
}

fn setup_svm() -> (LiteSVM, Keypair, Address, Address) {
    let mut fs = LiteSVM::mainnet_feature_set();
    fs.activate(&BLAKE3_FEATURE_ID, 0);
    let mut svm = LiteSVM::default()
        .with_feature_set(fs)
        .with_builtins()
        .with_lamports(1_000_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_default_programs()
        .with_sigverify(true)
        .with_blockhash_check(true);
    let program_id = Address::new_unique();
    svm.add_program(program_id, load_so())
        .expect("failed to load blake3_secp256k1.so");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let out_addr = Address::new_unique();
    (svm, payer, program_id, out_addr)
}

fn send_ix(
    svm: &mut LiteSVM,
    payer: &Keypair,
    program_id: Address,
    out_addr: Address,
    data: Vec<u8>,
) -> litesvm::types::TransactionResult {
    let ix = Instruction {
        program_id,
        accounts: vec![AccountMeta::new(out_addr, false)],
        data,
    };
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let tx = Transaction::new(&[payer], msg, svm.latest_blockhash());
    svm.send_transaction(tx)
}

fn paint_input(len: usize) -> Vec<u8> {
    (0..len).map(|i| (i % 251) as u8).collect()
}

#[test]
fn sol_blake3_official_vectors_single_and_multi_slice() {
    let (mut svm, payer, program_id, out_addr) = setup_svm();

    let kat_cases: &[(&[u8], [u8; 32])] = &[
        (
            b"",
            [
                0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6,
                0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc, 0xc9, 0x49,
                0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7,
                0xcc, 0x9a, 0x93, 0xca, 0xe4, 0x1f, 0x32, 0x62,
            ],
        ),
        (
            b"abc",
            [
                0x64, 0x37, 0xb3, 0xac, 0x38, 0x46, 0x51, 0x33,
                0xff, 0xb6, 0x3b, 0x75, 0x27, 0x3a, 0x8d, 0xb5,
                0x48, 0xc5, 0x58, 0x46, 0x5d, 0x79, 0xdb, 0x03,
                0xfd, 0x35, 0x9c, 0x6c, 0xd5, 0xbd, 0x9d, 0x85,
            ],
        ),
        (
            b"The quick brown fox jumps over the lazy dog",
            [
                0x2f, 0x15, 0x14, 0x18, 0x1a, 0xad, 0xcc, 0xd9,
                0x13, 0xab, 0xd9, 0x4c, 0xfa, 0x59, 0x27, 0x01,
                0xa5, 0x68, 0x6a, 0xb2, 0x3f, 0x8d, 0xf1, 0xdf,
                0xf1, 0xb7, 0x47, 0x10, 0xfe, 0xbc, 0x6d, 0x4a,
            ],
        ),
    ];

    for (msg, want) in kat_cases {
        svm.set_account(
            out_addr,
            Account {
                lamports: 1_000_000,
                data: vec![0xA5u8; 72],
                owner: program_id,
                ..Default::default()
            },
        )
        .unwrap();
        let mut ix_data = Vec::with_capacity(1 + msg.len());
        ix_data.push(0);
        ix_data.extend_from_slice(msg);
        send_ix(&mut svm, &payer, program_id, out_addr, ix_data)
            .expect("sol_blake3 single-slice KAT failed");
        let d = svm.get_account(&out_addr).unwrap().data;
        assert_eq!(&d[0..32], want, "sol_blake3 digest mismatch for len={}", msg.len());
        assert_eq!(&d[32..40], &0u64.to_le_bytes(), "sol_blake3 rc != 0");
        assert_eq!(&d[40..72], &[0xA5u8; 32], "trailing bytes modified");
    }

    let boundary_cases: &[(usize, [u8; 32])] = &[
        (
            63,
            [
                0xe9, 0xbc, 0x37, 0xa5, 0x94, 0xda, 0xad, 0x83,
                0xbe, 0x94, 0x70, 0xdf, 0x7f, 0x7b, 0x37, 0x98,
                0x29, 0x7c, 0x3d, 0x83, 0x4c, 0xe8, 0x0b, 0xa8,
                0x5d, 0x6e, 0x20, 0x76, 0x27, 0xb7, 0xdb, 0x7b,
            ],
        ),
        (
            64,
            [
                0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4,
                0xb7, 0x88, 0x60, 0x6b, 0xd2, 0x3f, 0x46, 0xe2,
                0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d,
                0x1f, 0x4c, 0x6d, 0xc7, 0xf2, 0x51, 0x1b, 0x98,
            ],
        ),
        (
            65,
            [
                0xde, 0x1e, 0x5f, 0xa0, 0xbe, 0x70, 0xdf, 0x6d,
                0x2b, 0xe8, 0xff, 0xfd, 0x0e, 0x99, 0xce, 0xaa,
                0x8e, 0xb6, 0xe8, 0xc9, 0x3a, 0x63, 0xf2, 0xd8,
                0xd1, 0xc3, 0x0e, 0xcb, 0x6b, 0x26, 0x3d, 0xee,
            ],
        ),
        (
            128,
            [
                0xf1, 0x7e, 0x57, 0x05, 0x64, 0xb2, 0x65, 0x78,
                0xc3, 0x3b, 0xb7, 0xf4, 0x46, 0x43, 0xf5, 0x39,
                0x62, 0x4b, 0x05, 0xdf, 0x1a, 0x76, 0xc8, 0x1f,
                0x30, 0xac, 0xd5, 0x48, 0xc4, 0x4b, 0x45, 0xef,
            ],
        ),
        (
            1024,
            [
                0x42, 0x21, 0x47, 0x39, 0xf0, 0x95, 0xa4, 0x06,
                0xf3, 0xfc, 0x83, 0xde, 0xb8, 0x89, 0x74, 0x4a,
                0xc0, 0x0d, 0xf8, 0x31, 0xc1, 0x0d, 0xaa, 0x55,
                0x18, 0x9b, 0x5d, 0x12, 0x1c, 0x85, 0x5a, 0xf7,
            ],
        ),
        (
            1025,
            [
                0xd0, 0x02, 0x78, 0xae, 0x47, 0xeb, 0x27, 0xb3,
                0x4f, 0xae, 0xcf, 0x67, 0xb4, 0xfe, 0x26, 0x3f,
                0x82, 0xd5, 0x41, 0x29, 0x16, 0xc1, 0xff, 0xd9,
                0x7c, 0x8c, 0xb7, 0xfb, 0x81, 0x4b, 0x84, 0x44,
            ],
        ),
    ];

    for &(len, ref want) in boundary_cases {
        let msg = paint_input(len);
        svm.set_account(
            out_addr,
            Account {
                lamports: 1_000_000,
                data: vec![0xA5u8; 72],
                owner: program_id,
                ..Default::default()
            },
        )
        .unwrap();
        let mut ix_data = Vec::with_capacity(1 + len);
        ix_data.push(0);
        ix_data.extend_from_slice(&msg);
        send_ix(&mut svm, &payer, program_id, out_addr, ix_data)
            .unwrap_or_else(|e| panic!("sol_blake3 boundary len={len} failed: {e:?}"));
        let d = svm.get_account(&out_addr).unwrap().data;
        assert_eq!(&d[0..32], want, "sol_blake3 boundary mismatch at len={len}");
        assert_eq!(&d[32..40], &0u64.to_le_bytes());

        // Multi-slice parity (Tag 1) splitting `msg` at `len / 2`
        if len >= 2 {
            svm.set_account(
                out_addr,
                Account {
                    lamports: 1_000_000,
                    data: vec![0x5Au8; 72],
                    owner: program_id,
                    ..Default::default()
                },
            )
            .unwrap();
            let split = (len / 2) as u64;
            let mut ix_multi = Vec::with_capacity(9 + len);
            ix_multi.push(1);
            ix_multi.extend_from_slice(&split.to_le_bytes());
            ix_multi.extend_from_slice(&msg);
            send_ix(&mut svm, &payer, program_id, out_addr, ix_multi)
                .unwrap_or_else(|e| panic!("sol_blake3 multi-slice len={len} failed: {e:?}"));
            let dm = svm.get_account(&out_addr).unwrap().data;
            assert_eq!(&dm[0..32], want, "sol_blake3 multi-slice mismatch at len={len}");
            assert_eq!(&dm[40..72], &[0x5Au8; 32], "multi-slice trailing bytes modified");
        }
    }
}

#[test]
fn sol_secp256k1_recover_valid_and_invalid_vectors() {
    let (mut svm, payer, program_id, out_addr) = setup_svm();

    let vec0_hash: [u8; 32] = [
        53, 236, 164, 82, 112, 123, 226, 210, 36, 112, 127, 122, 85, 30, 202, 58,
        108, 5, 167, 174, 2, 75, 81, 116, 186, 164, 86, 114, 73, 219, 169, 47,
    ];
    let vec0_sig: [u8; 64] = [
        102, 155, 138, 252, 236, 128, 58, 13, 50, 62, 154, 23, 243, 234, 142, 104,
        232, 171, 229, 162, 120, 2, 10, 146, 154, 219, 236, 82, 66, 26, 219, 208,
        88, 185, 7, 29, 217, 154, 151, 252, 163, 24, 46, 81, 169, 43, 180, 89,
        137, 44, 238, 221, 138, 242, 127, 88, 136, 112, 236, 34, 165, 146, 71, 84,
    ];
    let vec0_pk: [u8; 64] = [
        71, 94, 206, 101, 36, 174, 155, 255, 161, 206, 60, 135, 69, 111, 205, 219,
        27, 25, 37, 45, 50, 77, 189, 234, 2, 38, 86, 202, 14, 53, 212, 214,
        85, 47, 239, 139, 198, 32, 221, 76, 21, 231, 83, 159, 59, 70, 229, 45,
        110, 203, 233, 103, 111, 48, 109, 54, 159, 231, 17, 225, 19, 237, 192, 174,
    ];

    let vec1_hash: [u8; 32] = [
        229, 72, 30, 248, 11, 239, 237, 209, 245, 252, 239, 218, 109, 138, 148, 146,
        112, 165, 87, 110, 219, 101, 33, 64, 243, 73, 74, 130, 134, 120, 124, 27,
    ];
    let vec1_sig: [u8; 64] = [
        96, 178, 0, 60, 56, 101, 25, 252, 158, 173, 242, 181, 207, 18, 77, 216,
        238, 164, 196, 230, 141, 94, 21, 64, 80, 169, 52, 110, 169, 140, 230, 0,
        116, 119, 98, 161, 244, 223, 74, 77, 136, 55, 10, 218, 254, 211, 206, 55,
        75, 102, 111, 151, 228, 221, 74, 87, 6, 94, 128, 253, 24, 4, 229, 64,
    ];
    let vec1_pk: [u8; 64] = [
        46, 116, 227, 19, 89, 88, 141, 215, 9, 67, 160, 210, 143, 223, 223, 185,
        122, 166, 64, 68, 223, 132, 7, 0, 76, 137, 95, 19, 3, 191, 230, 114,
        45, 74, 78, 87, 138, 15, 194, 223, 38, 194, 105, 110, 236, 162, 238, 238,
        82, 5, 52, 16, 56, 224, 40, 40, 249, 169, 254, 154, 249, 117, 237, 65,
    ];

    let build_ix = |hash: &[u8; 32], rid: u64, sig: &[u8; 64]| -> Vec<u8> {
        let mut v = Vec::with_capacity(105);
        v.push(2);
        v.extend_from_slice(hash);
        v.extend_from_slice(&rid.to_le_bytes());
        v.extend_from_slice(sig);
        v
    };

    // 1. Valid recovery vectors (recovery_id = 0 and recovery_id = 1)
    for (rid, hash, sig, want_pk) in [
        (0u64, &vec0_hash, &vec0_sig, &vec0_pk),
        (1u64, &vec1_hash, &vec1_sig, &vec1_pk),
    ] {
        svm.set_account(
            out_addr,
            Account {
                lamports: 1_000_000,
                data: vec![0xAAu8; 72],
                owner: program_id,
                ..Default::default()
            },
        )
        .unwrap();
        send_ix(&mut svm, &payer, program_id, out_addr, build_ix(hash, rid, sig))
            .expect("valid secp256k1_recover must succeed");
        let d = svm.get_account(&out_addr).unwrap().data;
        assert_eq!(&d[64..72], &0u64.to_le_bytes(), "rc must be 0");
        assert_eq!(&d[0..64], want_pk, "recovered pubkey mismatch for rid={rid}");
    }

    // 2. Invalid recovery_id (4, 256, u64::MAX) -> rc = 2 (InvalidRecoveryId), sentinel preserved
    for bad_rid in [4u64, 256u64, u64::MAX] {
        svm.set_account(
            out_addr,
            Account {
                lamports: 1_000_000,
                data: vec![0xAAu8; 72],
                owner: program_id,
                ..Default::default()
            },
        )
        .unwrap();
        send_ix(
            &mut svm,
            &payer,
            program_id,
            out_addr,
            build_ix(&vec0_hash, bad_rid, &vec0_sig),
        )
        .expect("program handles InvalidRecoveryId cleanly");
        let d = svm.get_account(&out_addr).unwrap().data;
        assert_eq!(
            &d[64..72],
            &2u64.to_le_bytes(),
            "expected InvalidRecoveryId (2) for rid={bad_rid}"
        );
        assert_eq!(&d[0..64], &[0xAAu8; 64], "output buffer mutated on InvalidRecoveryId");
    }

    // 3. Invalid signatures (all-zero r=0,s=0 and overflowing r=0xFF*32) -> rc = 3 (InvalidSignature)
    for bad_sig in [[0u8; 64], [0xFFu8; 64]] {
        svm.set_account(
            out_addr,
            Account {
                lamports: 1_000_000,
                data: vec![0xAAu8; 72],
                owner: program_id,
                ..Default::default()
            },
        )
        .unwrap();
        send_ix(
            &mut svm,
            &payer,
            program_id,
            out_addr,
            build_ix(&vec0_hash, 0, &bad_sig),
        )
        .expect("program handles InvalidSignature cleanly");
        let d = svm.get_account(&out_addr).unwrap().data;
        assert_eq!(&d[64..72], &3u64.to_le_bytes(), "expected InvalidSignature (3)");
        assert_eq!(&d[0..64], &[0xAAu8; 64], "output buffer mutated on InvalidSignature");
    }
}

#!/usr/bin/env python3
"""
Ratum sBPF v3 Binary, ELF Section & Syscall Auditor (zero external dependencies).

Directly parses ELF64 `build/ratum.so` and verifies:
  1. ELF64 little-endian header, e_machine (247 EM_BPF or 263 EM_SBPF), e_flags == 0x3 (sBPF v3).
  2. Exact binary size (9,880 B) and SHA-256 digest.
  3. Zero writable load segments (PF_W) and zero writable ELF sections (.data / .bss / SHF_WRITE).
  4. Strict Solana syscall allowlist (from .dynsym/.dynstr if present AND sBPF v3 .text Murmur3_32
     static syscall immediates for opcode 0x85, src == 0).
  5. Exact .text instruction slot count (1,143).
"""

import hashlib
import os
import struct
import sys
from pathlib import Path

EXPECTED_SIZE = 9880
EXPECTED_SHA256 = "52063ab9e9f1ffcdba172453d20193ca8aa9329f1ac941c3a1529a2f75f08b81"
EXPECTED_INSN_SLOTS = 1143

SHF_WRITE = 0x1
SHF_ALLOC = 0x2
SHF_EXECINSTR = 0x4

PF_X = 0x1
PF_W = 0x2
PF_R = 0x4

SHT_NAMES = {
    0: "NULL",
    1: "PROGBITS",
    2: "SYMTAB",
    3: "STRTAB",
    4: "RELA",
    5: "HASH",
    6: "DYNAMIC",
    7: "NOTE",
    8: "NOBITS",
    9: "REL",
    11: "DYNSYM",
}

PT_NAMES = {
    0: "NULL",
    1: "LOAD",
    2: "DYNAMIC",
    3: "INTERP",
    4: "NOTE",
    6: "PHDR",
}

# Strict allowlist of permitted Solana syscalls for Ratum.
SYSCALL_ALLOWLIST = {
    "sol_log_",
    "sol_memcpy_",
    "sol_memcmp_",
    "sol_invoke_signed_c",
    "sol_create_program_address",
    "sol_try_find_program_address",
    "sol_get_clock_sysvar",
    "sol_get_rent_sysvar",
    "abort",
}

# Full dictionary of known Solana syscalls so we can identify unexpected ones by name if ever introduced.
KNOWN_SOLANA_SYSCALLS = [
    "abort",
    "sol_panic_",
    "sol_log_",
    "sol_log_64_",
    "sol_log_compute_units_",
    "sol_log_pubkey",
    "sol_log_data",
    "sol_create_program_address",
    "sol_try_find_program_address",
    "sol_sha256",
    "sol_keccak256",
    "sol_secp256k1_recover",
    "sol_blake3",
    "sol_get_clock_sysvar",
    "sol_get_epoch_schedule_sysvar",
    "sol_get_fees_sysvar",
    "sol_get_rent_sysvar",
    "sol_get_last_restart_slot",
    "sol_get_epoch_rewards_sysvar",
    "sol_get_sysvar",
    "sol_memcpy_",
    "sol_memmove_",
    "sol_memcmp_",
    "sol_memset_",
    "sol_invoke_signed_c",
    "sol_invoke_signed_rust",
    "sol_set_return_data",
    "sol_get_return_data",
    "sol_get_processed_sibling_instruction",
    "sol_get_stack_height",
    "sol_alloc_free_",
    "sol_curve_validate_point",
    "sol_curve_group_op",
    "sol_curve_multiscalar_mul",
    "sol_alt_bn128_group_op",
    "sol_alt_bn128_compression",
    "sol_big_mod_exp",
    "sol_poseidon",
    "sol_remaining_compute_units",
]


def murmur3_32(data: bytes, seed: int = 0) -> int:
    """Solana sBPF Murmur3_32 syscall hash (seed = 0)."""
    c1 = 0xCC9E2D51
    c2 = 0x1B873593
    length = len(data)
    h1 = seed & 0xFFFFFFFF
    nblocks = length // 4
    for i in range(nblocks):
        k1 = struct.unpack_from("<I", data, i * 4)[0]
        k1 = (k1 * c1) & 0xFFFFFFFF
        k1 = ((k1 << 15) | (k1 >> 17)) & 0xFFFFFFFF
        k1 = (k1 * c2) & 0xFFFFFFFF
        h1 ^= k1
        h1 = ((h1 << 13) | (h1 >> 19)) & 0xFFFFFFFF
        h1 = (h1 * 5 + 0xE6546B64) & 0xFFFFFFFF
    tail = data[nblocks * 4 :]
    k1 = 0
    if len(tail) >= 3:
        k1 ^= tail[2] << 16
    if len(tail) >= 2:
        k1 ^= tail[1] << 8
    if len(tail) >= 1:
        k1 ^= tail[0]
        k1 = (k1 * c1) & 0xFFFFFFFF
        k1 = ((k1 << 15) | (k1 >> 17)) & 0xFFFFFFFF
        k1 = (k1 * c2) & 0xFFFFFFFF
        h1 ^= k1
    h1 ^= length
    h1 ^= h1 >> 16
    h1 = (h1 * 0x85EBCA6B) & 0xFFFFFFFF
    h1 ^= h1 >> 13
    h1 = (h1 * 0xC2B2AE35) & 0xFFFFFFFF
    h1 ^= h1 >> 16
    return h1


def read_cstr(buf: bytes, offset: int) -> str:
    end = buf.find(b"\x00", offset)
    if end == -1:
        end = len(buf)
    return buf[offset:end].decode("utf-8", errors="replace")


def fmt_sh_flags(flags: int) -> str:
    chars = []
    if flags & SHF_WRITE:
        chars.append("W")
    if flags & SHF_ALLOC:
        chars.append("A")
    if flags & SHF_EXECINSTR:
        chars.append("X")
    return "".join(chars) or "-"


def fmt_p_flags(flags: int) -> str:
    return (
        ("R" if flags & PF_R else "-")
        + ("W" if flags & PF_W else "-")
        + ("X" if flags & PF_X else "-")
    )


def fail(msg: str) -> None:
    print(f"[FAIL] {msg}", file=sys.stderr)
    sys.exit(1)


def main() -> None:
    repo_root = Path(__file__).resolve().parent.parent
    so_path = Path(sys.argv[1]) if len(sys.argv) > 1 else repo_root / "build" / "ratum.so"

    if not so_path.is_file():
        fail(f"Binary not found: {so_path}")

    data = so_path.read_bytes()
    size = len(data)
    sha256 = hashlib.sha256(data).hexdigest()

    print("=== Ratum sBPF v3 Binary Audit ===")
    print(f"File   : {so_path}")
    print(f"Size   : {size:,} bytes (expected {EXPECTED_SIZE:,} bytes)")
    print(f"SHA-256: {sha256}")

    if size != EXPECTED_SIZE:
        fail(f"Size mismatch: got {size}, expected {EXPECTED_SIZE}")
    if sha256 != EXPECTED_SHA256:
        fail(f"SHA-256 mismatch: got {sha256}, expected {EXPECTED_SHA256}")

    # 1. ELF64 Header
    if len(data) < 64 or data[:4] != b"\x7fELF":
        fail("Invalid ELF magic")
    ei_class, ei_data, ei_version = data[4], data[5], data[6]
    if ei_class != 2:
        fail(f"Expected ELF64 (class=2), got class={ei_class}")
    if ei_data != 1:
        fail(f"Expected little-endian (data=1), got data={ei_data}")
    if ei_version != 1:
        fail(f"Expected EV_CURRENT (1), got {ei_version}")

    (
        e_type,
        e_machine,
        e_version,
        e_entry,
        e_phoff,
        e_shoff,
        e_flags,
        e_ehsize,
        e_phentsize,
        e_phnum,
        e_shentsize,
        e_shnum,
        e_shstrndx,
    ) = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)

    if e_machine not in (247, 263):
        fail(f"Unexpected e_machine={e_machine}; expected 247 (EM_BPF) or 263 (EM_SBPF)")
    if e_flags != 3:
        fail(f"Unexpected e_flags=0x{e_flags:x}; expected 0x3 (sBPF v3)")

    machine_name = "EM_BPF (247)" if e_machine == 247 else "EM_SBPF (263)"
    print(
        f"ELF    : ELF64 LE, e_type={e_type} (ET_DYN), e_machine={machine_name}, "
        f"e_flags=0x{e_flags:x} (sBPF v3), e_entry=0x{e_entry:x}"
    )

    # 2. Program Headers
    print("\nProgram Headers:")
    for i in range(e_phnum):
        off = e_phoff + i * e_phentsize
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = (
            struct.unpack_from("<IIQQQQQQ", data, off)
        )
        ptype_s = PT_NAMES.get(p_type, f"0x{p_type:x}")
        print(
            f"  [{i}] {ptype_s:8s} flags={fmt_p_flags(p_flags)} "
            f"off=0x{p_offset:04x} vaddr=0x{p_vaddr:09x} filesz={p_filesz:5d} memsz={p_memsz:5d}"
        )
        if p_type == 1 and (p_flags & PF_W):
            fail(f"Writable PT_LOAD segment [{i}] detected (flags={fmt_p_flags(p_flags)})")

    # 3. Section Headers
    raw_sections = []
    for i in range(e_shnum):
        off = e_shoff + i * e_shentsize
        raw_sections.append(struct.unpack_from("<IIQQQQIIQQ", data, off))

    if e_shstrndx >= len(raw_sections):
        fail(f"Invalid e_shstrndx={e_shstrndx}")
    shstr_off, shstr_sz = raw_sections[e_shstrndx][4], raw_sections[e_shstrndx][5]
    shstr = data[shstr_off : shstr_off + shstr_sz]

    print("\nELF Sections:")
    print(f"  {'Idx':>3s}  {'Name':<16s} {'Type':<10s} {'Flags':<6s} {'Addr':<12s} {'Offset':<8s} {'Size':>6s}")
    sections_by_name = {}
    writable_sections = []
    for i, sh in enumerate(raw_sections):
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign, sh_entsize = sh
        name = read_cstr(shstr, sh_name)
        stype = SHT_NAMES.get(sh_type, f"0x{sh_type:x}")
        print(
            f"  {i:3d}  {name:<16s} {stype:<10s} {fmt_sh_flags(sh_flags):<6s} "
            f"0x{sh_addr:09x}  0x{sh_offset:04x}   {sh_size:6d}"
        )
        sections_by_name[name] = sh
        if (sh_flags & SHF_WRITE) or name in (".data", ".bss", ".data.rel.ro", ".tdata", ".tbss"):
            writable_sections.append(name or f"section[{i}]")

    if writable_sections:
        fail(f"Writable or global data sections found: {writable_sections}")
    print("  -> Stateless check PASSED: 0 writable/.data/.bss global sections.")

    # 4. Syscall Extraction & Allowlist Verification
    discovered_syscalls: dict[str, int] = {}

    # 4a. Check .dynsym / .dynstr if present (sBPF v0-v2 compatibility)
    if ".dynsym" in sections_by_name and ".dynstr" in sections_by_name:
        ds = sections_by_name[".dynsym"]
        dt = sections_by_name[".dynstr"]
        dynstr = data[dt[4] : dt[4] + dt[5]]
        entsize = ds[9] or 24
        for off in range(ds[4], ds[4] + ds[5], entsize):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", data, off)
            if st_name != 0 and st_shndx == 0:
                sym = read_cstr(dynstr, st_name)
                discovered_syscalls[sym] = discovered_syscalls.get(sym, 0) + 1

    # 4b. Decode sBPF v3 .text instructions directly
    if ".text" not in sections_by_name:
        fail("Missing .text section")
    text_sh = sections_by_name[".text"]
    text_off, text_sz = text_sh[4], text_sh[5]
    if text_sz % 8 != 0:
        fail(f".text size {text_sz} is not a multiple of 8 bytes")
    text = data[text_off : text_off + text_sz]
    n_slots = text_sz // 8

    hash_to_name = {murmur3_32(s.encode("ascii")): s for s in KNOWN_SOLANA_SYSCALLS}

    i = 0
    internal_calls = 0
    lddw_count = 0
    unknown_hashes = []
    while i < n_slots:
        op, regs, off, imm = struct.unpack_from("<BBhI", text, i * 8)
        src = (regs >> 4) & 0x0F
        if op == 0x85:  # CALL
            if src == 0:  # sBPF static syscall (Murmur3_32 hash in imm)
                name = hash_to_name.get(imm)
                if name is None:
                    unknown_hashes.append((i, imm))
                else:
                    discovered_syscalls[name] = discovered_syscalls.get(name, 0) + 1
            else:
                internal_calls += 1
        if op == 0x18:  # LDDW (16-byte instruction)
            lddw_count += 1
            i += 2
        else:
            i += 1

    print(f"\n.text Instruction Audit:")
    print(f"  Instruction slots : {n_slots} ({text_sz:,} bytes)")
    print(f"  Internal calls    : {internal_calls}")
    print(f"  LDDW instructions : {lddw_count}")

    if n_slots != EXPECTED_INSN_SLOTS:
        fail(f"Instruction slot count mismatch: got {n_slots}, expected {EXPECTED_INSN_SLOTS}")

    if unknown_hashes:
        details = ", ".join(f"pc={pc}:0x{h:08x}" for pc, h in unknown_hashes)
        fail(f"Unrecognized syscall hash(es) in .text: {details}")

    print("\nImported Solana Syscalls (sBPF v3 static Murmur3_32):")
    if not discovered_syscalls:
        fail("No syscalls found in binary")
    disallowed = []
    for name in sorted(discovered_syscalls):
        count = discovered_syscalls[name]
        h = murmur3_32(name.encode("ascii"))
        status = "ALLOWED" if name in SYSCALL_ALLOWLIST else "DISALLOWED"
        print(f"  - {name:<32s} hash=0x{h:08x}  sites={count:2d}  [{status}]")
        if name not in SYSCALL_ALLOWLIST:
            disallowed.append(name)

    if disallowed:
        fail(f"Disallowed syscall(s) detected: {disallowed}")

    print(
        f"\n[PASS] Binary audit succeeded: {len(discovered_syscalls)} allowed syscalls "
        f"({sum(discovered_syscalls.values())} call sites), 0 writable sections, "
        f"{n_slots} sBPF v3 instruction slots, SHA-256 verified."
    )


if __name__ == "__main__":
    main()

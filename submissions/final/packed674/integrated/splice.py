"""Install the packed opening at the B call sites of the pinned #674 tiers."""
from hashlib import sha256
from pathlib import Path
import sys

# Hash, B commitment, transcript handoff, resume label, claims, batch, terms hook, terms offset
TIERS = {
    "v2": ("6bc6c67ea964ad50084323b5be06c16d431201468433d7ee4e8cf997378a0492",
           195712, 195817, ".LBB327_1046", 198149, 889312, 890366, 3088),
    "v4": ("f026327751749d708b7aaf55d866cbc4ca97ded3ffeeb8bcf12d7beec4434a53",
           172022, 172138, ".LBB324_1122", 174697, 693755, 697722, 1408),
    "v4p": ("9b0a48ae237effabd01f3c449741b83c4b63c877527846cc730fa9c25179df78",
            170005, 170121, ".LBB328_1122", 172680, 625297, 629264, 1488),
}

def patch(src, out, tier, engine, fixture=False):
    digest, commit, seed, resume, claims, batch, finish, terms = TIERS[tier]
    data = src.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"{src} is not the pinned #674 assembly")
    lines = data.decode().splitlines(True)
    # #674 and the packed prover have separate persistent service pools.
    # Allow 12 sockets to each, plus the single-socket signing clients.
    width, limit = {"v2": (89544,117717), "v4": (67534,94553),
                    "v4p": (65479,92569)}[tier]
    assert "wide_service_conns" in ''.join(lines[width-300:width])
    assert "ConnPool4take" in ''.join(lines[limit-55:limit])
    assert lines[width-1].strip() == "movq\t%rbx, (%r13)"
    assert lines[limit-1].strip() == "cmpq\t$29, %rax"
    lines[width-1] = "\tmovq\t$8, (%r13)\n"
    lines[limit-1] = "\tcmpq\t$12, %rax\n"
    def before(at, marker, code):
        assert marker in lines[at-1], (at, marker, lines[at-1])
        lines[at-1] = code + "\n" + lines[at-1]

    # The fixture build is separate from the entry.
    if fixture:
        assert tier == "v2"
        before(106899, "prove_leaf4", """
    movq %rsp,%rdi
    callq restore_children
    jmp .LBB221_864""")
        lines.append("""
.text
.globl read_signed
read_signed:
    jmp _RNvNtCs74BPvgit5TZ_11lvm6_prover6format9from_file_lvm_v2
""")
    small = tier == "v2"
    header, tr, old, frob, typed, shape, stack, cfg, dest = (
        (1792,1368,464,1208,2608,1824,1640,512,3632) if small
        else (1464,3848,440,928,5696,1728,1320,1856,6512)
    )
    load_pool = "3968(%rsp)" if small else "16(%rbp)"
    assert "12commit0_impl" in lines[commit-1]
    lines[commit-1] = f"""
    movq %r8,%rdi
    movq %r9,%rsi
    movq {header}(%rsp),%rdx
    callq packed_begin_lvm_{engine}
"""
    assert resume+":" in data.decode()
    before(seed, f'{dest+16}(%rsp)', f"""
    leaq 24(%rbx),%rdi
    callq packed_seed_lvm_{engine}
    movq {load_pool},%r15
    movq $0,{old}(%rsp)
    movq $8,{old+8}(%rsp)
    movq $0,{old+16}(%rsp)
    jmp {resume}""")
    # Keep the original aggregate claim construction, without the two WHIR claims.
    before(claims, "Timespec3now", f"""
    movq {tr}(%rsp),%rdi
    addq $24,%rdi
    movq %rdi,.Lpacked_tr(%rip)
    leaq {frob}(%rsp),%rsi
    leaq {typed}(%rsp),%rdx
    callq packed_claims_lvm_{engine}
    movq %rax,%r9
    leaq 272(%rsp),%rdi
    movq .Lpacked_tr(%rip),%rsi
    leaq {shape}(%rsp),%rdx
    leaq {stack}(%rsp),%rcx
    leaq {dest}(%rsp),%r8
    leaq {cfg}(%rsp),%rax
    movb $0,32(%rax)
    subq $8,%rsp
    pushq %rax
    pushq $0
    pushq $2
    callq _RNvNtCs8MChEor8UoR_6r3core5open69open_impl_lvm_{tier}
    ud2""")
    assert '$1458546076390982' in lines[batch-1]
    lines[batch-1] = lines[batch-1].replace('1458546076390982','1350901668993603')
    assert "terms6_where_for" in lines[finish-3]
    assert f"{terms+48}(%rsp), %rdi" in ''.join(lines[finish-12:finish-2])
    bits = "%r12" if small else "%rbx"
    before(finish, ".Lanon.", f"""
    cmpb $0,packed_active_lvm_{engine}(%rip)
    je .Lpacked_skip
    leaq {terms}(%rsp),%rdi
    movq .Lpacked_tr(%rip),%rsi
    movq {bits},%rdx
    callq packed_finish_lvm_{engine}
    ud2
.Lpacked_skip:""")
    lines.append("""
.bss
.p2align 3
.Lpacked_tr:
    .zero 8
""")
    out.write_text(''.join(lines))

if __name__ == '__main__':
    src, dst = map(Path, sys.argv[1:3])
    for tier in TIERS:
        file = f'prover-{tier}.s'
        # #674's v4 tier guarantees VPCLMULQDQ. v4p only guarantees PCLMULQDQ.
        engine = "pack" if tier == "v4" or "--single" in sys.argv else "portable"
        patch(src/file, dst/file, tier, engine, tier == 'v2' and '--fixture' in sys.argv)

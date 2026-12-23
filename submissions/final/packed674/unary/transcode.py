"""Generate a private-state Pure4 to packed terminal handoff for pinned #674."""
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integrated"))
from splice import TIERS, patch


def transcode(text, tier):
    # The source hash is checked by splice.patch. Frame offsets below refer
    # to the request handler before it pushes any stack arguments.
    result, root = (704, 480) if tier == "v2" else (608, 368)
    prover = "_RNvNtCs74BPvgit5TZ_11lvm6_prover"
    release = f"{prover}3mem9RELEASE_Q_lvm_{tier}"
    write = f"\tcallq\t{prover}12prove_inner419write_stream_inner4_lvm_{tier}\n"
    parts = text.split(write)
    if len(parts) != 5 or "11prove_pure4_lvm_" not in parts[0]:
        raise ValueError(f"{tier}: unexpected stream writers")
    if not all("movq\t%r14, %rdi" in x[-150:] for x in parts[:2]):
        raise ValueError(f"{tier}: unexpected Pure4 buffer")
    # At this boundary both signatures and the compact child transcripts
    # have been written. Snapshot before the sponge overwrites private cells.
    text = parts[0] + write + """
    cmpb $0,.Lconvert(%rip)
    je .Lleft_done
    movq %rax,.Lrows(%rip)
.Lleft_done:
""" + parts[1] + write + """
    cmpb $0,.Lconvert(%rip)
    je .Lright_done
    movq %rax,.Lrows+8(%rip)
    leaq 2621440(%r14),%rsi
    leaq .Lprivate(%rip),%rdi
    movl $65536,%ecx
    rep movsq
.Lright_done:
""" + parts[2] + """
    cmpq $2097152,%rsi
    jne .Lbad_merge
    addq $2621440,%rdi
    leaq .Lprivate(%rip),%rsi
    movl $65536,%ecx
    rep movsq
    movq .Lrows(%rip),%rax
""" + parts[3] + """
    movq .Lrows+8(%rip),%rax
""" + parts[4]
    # Run the ordinary mode-2 prover first. Preserve Q until both stages
    # finish. Earlier requests retain their original release policy.
    select = r"\tcmpq\t\$28, 112\(%rbx\)\n\tjne\t(\.LBB\d+_\d+)\n"
    match = re.search(select, text)
    if not match or len(re.findall(select, text)) != 1:
        raise ValueError(f"{tier}: unexpected terminal dispatch")
    inner = match[1]
    call = f"\tcallq\t{prover}12prove_inner411prove_pure4_lvm_{tier}\n"
    end = text.index(call, match.end()) + len(call)
    # SysV arguments to prove_b are the result, n, data root, previous
    # statement, vk, left, accumulator, leaf statement, right and flags.
    # Both child pointers are deliberately null. Only the snapshot supplies
    # their contents. The root is needed to open the leaf statement.
    return text[:match.end()] + f"""
    movb $1,.Lconvert(%rip)
    movb $0,{release}(%rip)
    jmp {inner}
""" + text[text.index(inner + ":", match.end()):end] + f"""
    cmpb $0,.Lconvert(%rip)
    je .Lordinary_return
    addq $32,%rsp
    .cfi_adjust_cfa_offset -32
    cmpq $95800,{result+16}(%rsp)
    jne .Lbad_merge
    cmpq $886,{result+40}(%rsp)
    jne .Lbad_merge
    movq {result+8}(%rsp),%rax
    movabsq $144115413250632787,%rdx
    cmpq %rdx,(%rax)
    jne .Lbad_merge
    cmpq $2,8(%rax)
    jne .Lbad_merge
    leaq 120(%rax),%rcx
    movq %rcx,.Lacc+8(%rip)
    movq $44,.Lacc+16(%rip)
    movups 824(%rax),%xmm0
    movups %xmm0,.Lacc+24(%rip)
    leaq {result}(%rsp),%rdi
    movl $131072,%esi
    leaq {root}(%rsp),%rdx
    leaq 56(%rax),%rcx
    leaq 88(%rax),%r8
    xorl %r9d,%r9d
    leaq 24(%rax),%r10
    leaq .Lacc(%rip),%r11
    pushq $0
    pushq $0
    pushq %r10
    pushq %r11
    .cfi_adjust_cfa_offset 32
    callq {prover}7prove_b7prove_b_lvm_{tier}
.Lbad_merge:
    ud2
.Lordinary_return:
""" + text[end:] + """
.bss
.p2align 6
.Lprivate:
    .zero 524288
.Lacc:
    .zero 40
.Lrows:
    .zero 16
.Lconvert:
    .zero 1
"""


if __name__ == "__main__":
    src, dst = map(Path, sys.argv[1:])
    dst.mkdir(parents=True, exist_ok=True)
    for tier in TIERS:
        file = f"prover-{tier}.s"
        patch(src/file, dst/file, tier, "pack" if tier == "v4" else "portable")
        (dst/file).write_text(transcode((dst/file).read_text(), tier))

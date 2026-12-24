"""Generate a diagnostic driver for the intermediate proof only."""
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integrated"))
from splice import TIERS


def install(data, tier, index):
    if sha256(data).hexdigest() != TIERS[tier][0]:
        raise ValueError(f"{tier}: unexpected upstream assembly")
    return inject(data.decode(), tier, index)


def inject(text, tier, index, engine=None):
    entry = re.search(r"cmpq\t\$28, 112\(%rbx\)\n\tjne\t\.LBB\d+_\d+\n", text)
    if entry is None or '7prove_b7prove_b' not in text[entry.end():entry.end()+900]:
        raise ValueError("terminal dispatch missing")
    # Insert before editing either selector so two-digit and one-digit
    # indices place the call at exactly the same instruction boundary.
    offset = entry.end()
    prefix, suffix = text[:offset], text[offset:]
    for operand in ["-4776(%rcx,%rax)", "112(%rbx)"]:
        marker = f"cmpq\t$28, {operand}"
        if text.count(marker) != 1 or prefix.count(marker) != 1:
            raise ValueError(operand)
        prefix = prefix.replace(marker, f"cmpq\t${index}, {operand}")
    # Reuse the archived serializer on both borrows before the terminal
    # dispatcher can consume them. Only pinned Vec descriptors are borrowed.
    signed = f"_RNvNtCs74BPvgit5TZ_11lvm6_prover6format7to_file_lvm_{tier}"
    right = 576 if tier == "v2" else 992
    code = f"""
    subq $48,%rsp
    .cfi_adjust_cfa_offset 48
    movq %rsp,%rdi
    leaq 16(%rbx),%rsi
    callq {signed}
    leaq 24(%rsp),%rdi
    leaq {right+48}(%rsp),%rsi
    callq {signed}
    movq %rsp,%rdi
    leaq 24(%rsp),%rsi
    callq joint_finish_lvm_joint
    ud2
    .cfi_adjust_cfa_offset -48
"""
    if engine is not None:
        # The dispatch recomputes all arguments after the branch.
        code = code.replace("callq joint_finish_lvm_joint\n    ud2",
                            f"callq joint_prepare_lvm_{engine}\n    addq $48,%rsp")
    return prefix + code + suffix


if __name__ == "__main__":
    src, dst = map(Path, sys.argv[1:3])
    steps = int(sys.argv[3])
    if not 3 <= steps <= 16:
        raise ValueError(steps)
    for tier in TIERS:
        file = f"prover-{tier}.s"
        (dst/file).write_text(install((src/file).read_bytes(), tier, 2 * (steps - 2)))

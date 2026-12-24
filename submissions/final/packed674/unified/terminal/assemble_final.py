"""Stage the pinned recursive CPU tiers with a single unary terminal dispatch."""
import argparse
from pathlib import Path
import re
import shutil
import runpy
import tomllib

HERE = Path(__file__).resolve().parent
checkpoint = runpy.run_path(str(HERE.parent / "assemble.py"))
stage, TIERS = checkpoint["stage"], checkpoint["TIERS"]

# build-final.sh builds both terminal engines for x86-64-v2. Only the
# accelerated one also requires legacy PCLMULQDQ (leaf 1 ECX bit 1).
# No AVX state is needed. The recursive dispatcher already established v2.
# Use a separate frame so CPUID's RBX clobber and unwind information stay
# local. The tail jump forwards the original return address and alignment
# to the zero-argument extern "C" hook, which may return on ordinary steps.
V2_DISPATCH = """
    .pushsection .text.unified_v2_step,"ax",@progbits
    .type .Lunified_v2_step,@function
.Lunified_v2_step:
    .cfi_startproc
    pushq %rbx
    .cfi_adjust_cfa_offset 8
    .cfi_offset %rbx, -16
    movl $1, %eax
    xorl %ecx, %ecx
    cpuid
    popq %rbx
    .cfi_adjust_cfa_offset -8
    .cfi_restore %rbx
    testl $2, %ecx
    jnz unified_step_lvm_unifiedaccelerated
    jmp unified_step_lvm_unifiedportable
    .cfi_endproc
    .size .Lunified_v2_step, .-.Lunified_v2_step
    .popsection
"""


def inject(text, tier):
    # The pinned stream::run accepts exactly the two bytes of "go" after
    # trimming the input line. Follow its success jump past the optional
    # String deallocation to the first zero-argument call. There are no
    # live caller-saved registers or flags across that call.
    marker = re.compile(r"\tcmpw\t\$28519, \(%r13,%rax\)\n\tjne\t\.LBB\d+_\d+\n\tjmp\t(\.LBB\d+_\d+)\n")
    go, = marker.finditer(text)
    label = go[1] + ":\n"
    if text.count(label) != 1:
        raise ValueError(f"{tier} ambiguous go destination")
    start = text.index(label, go.end())
    after = re.compile(
        r"\tmovq\t160\(%rsp\), %rsi\n\ttestq\t%rsi, %rsi\n\tje\t(\.LBB\d+_\d+)\n"
        r"\t\.cfi_escape 0x2e, 0x00\n\tmovl\t\$1, %edx\n\tmovq\t%r13, %rdi\n"
        rf"\tcallq\t\w+rust_dealloc_lvm_{tier}\n\1:\n\t\.cfi_escape 0x2e, 0x00\n"
        rf"(?=\tcallq\t\w+Timespec3now_lvm_{tier}\n)"
    ).match(text, start + len(label))
    if after is None:
        raise ValueError(f"{tier} unexpected post-go control flow")
    target = ".Lunified_v2_step" if tier == "v2" else "unified_step_lvm_unifiedaccelerated"
    text = text[:after.end()] + f"\tcallq\t{target}\n" + text[after.end():]
    return text + V2_DISPATCH if tier == "v2" else text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("handoff", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--step", type=int, default=15)
    parser.add_argument("--single-terminal", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if any(args.output.iterdir()):
        raise ValueError("use an empty prover source directory")
    stage(args.base, args.output, args.step)
    for tier in TIERS:
        file = args.output / f"prover-{tier}.s"
        if args.single_terminal and tier == "v4p":
            file.unlink()  # freshly staged optional weak symbol
            continue
        text = inject(file.read_text(), tier)
        if args.single_terminal and tier == "v2":
            assert text.endswith(V2_DISPATCH) and text.count("callq\t.Lunified_v2_step") == 1
            text = text.removesuffix(V2_DISPATCH).replace("callq\t.Lunified_v2_step",
                                                        "callq\tunified_step_lvm_unifiedaccelerated")
        file.write_text(text)
    for name in ("dispatch.s", "qblob.s", "qblob_leaf.s"):
        shutil.copyfile(args.base / name, args.output / name)
    shutil.copyfile(args.handoff, args.output / "handoff.s")
    for engine in (("accelerated",) if args.single_terminal else ("portable", "accelerated")):
        shutil.copyfile(args.build / f"asm-{engine}/final.s", args.output / f"unified-{engine}.s")
    sizes = [f.stat().st_size for f in args.output.iterdir()]
    limits = tomllib.loads(Path("harness/season.toml").read_text())["entry"]
    for key, used in (("prover_files", len(sizes)), ("prover_bytes", sum(sizes)), ("file_bytes", max(sizes))):
        print(f"{key} {used} of {limits[key]}")
        if used > limits[key]:
            raise ValueError(f"exceeded {key}")


if __name__ == "__main__":
    main()

"""Accelerate the pinned portable intermediate for local AVX2 + PCLMUL runs.

Recognize two-bit schoolbook carry-less multiplication loops by their register
dataflow. Fast-forward the first 31 iterations, then execute the original last
iteration to preserve scratch registers and flags. No release file is edited.
"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re

PIN = "48e4ce3af95dc02bb23472be00b1bbffa2c55deea7ad17918dab6e5686a24c5e"
LOOP = re.compile(r"^(\.LBB\d+_\d+):\n((?:\t[^\n]*\n){4,100})\tjne\t\1\n", re.M)
ALIASES = {}
for r in ["ax", "bx", "cx", "dx", "si", "di", "bp"]:
    ALIASES["%e" + r] = ALIASES["%" + (r[0] if r[1] == "x" else r) + "l"] = "%r" + r
for i in range(8, 16):
    ALIASES[f"%r{i}d"] = ALIASES[f"%r{i}b"] = f"%r{i}"


class Unsupported(Exception):
    pass


def require(cond):
    if not cond:
        raise Unsupported


def recognize(body):
    # Symbols are input locations, shift expressions, or XOR sums. Only a
    # proven pair of low/high XOR accumulators may change across iterations.
    ops = [line.strip().split("\t") for line in body.splitlines()]
    require(len(ops[-1]) == 2 and ops[-1][0] == "cmpq")
    idx = ops[-1][1].split(", ")[-1]
    require(idx.startswith("%r") and idx != "%rsp")
    require(ops[-2:] == [["addq", "$2, " + idx], ["cmpq", "$64, " + idx]])
    state, inputs, zeros = {}, set(), set()
    bit = flag = None
    equal = set()

    def read(x):
        if x not in state:
            inputs.add(x)
        return state.get(x, x)

    def half(k, value, shift):
        require(shift in (idx, "next"))
        return (k, value, shift)

    def term(value, mask):
        require(isinstance(value, tuple) and mask == ("bit", bit, value[2]))
        return frozenset([value])

    for op, args in ops[:-2]:
        operands = args.split(", ")
        a, d = [ALIASES.get(x, x) for x in (operands[0], operands[-1])]
        require(re.fullmatch(r"%r(?:[abcd]x|[sb]i|di|bp|[89]|1[0-5])", d))
        if op == "movq":
            require(a.startswith("%r") or re.fullmatch(r"-?\d*\(%rsp\)", a))
            state[d] = read(a)
        elif op == "xorl" and a == d or op == "movl" and a == "$0":
            state[d] = 0
            flag = None if op == "xorl" else flag
        elif op == "movl":
            require(read(a) == idx)
            state[d] = idx
        elif op == "leal":
            require(a == f"1({idx})" and read(idx) == idx)
            state[d] = "next"
        elif op == "shldq":
            require(a == "%rcx" and read(d) == 0)
            state[d] = half("hi", read(operands[1]), read(a))
            flag = None
        elif op == "shlq" and a == "%rcx":
            state[d] = half("lo", read(d), read(a))
            flag = None
        elif op == "testb":
            require(a == "$64" and read(d) in (idx, "next"))
            flag = "zero"
        elif op == "cmovneq":
            require(flag == "zero")
        elif op == "btq":
            require(read(a) == idx and bit is None)
            bit = read(d)
            flag = "carry"
        elif op == "cmovaeq":
            require(flag == "carry")
            if read(a) != 0:
                zeros.add(read(a))
            state[d] = term(read(d), ("bit", bit, idx))
        elif op == "shrq":
            require(a == "%rcx" and read(a) == idx)
            if read(d) != bit:
                equal.add((read(d), bit))
            state[d] = "shifted"
            flag = None
        elif op == "shlq" and a == "$62":
            require(read(d) == "shifted")
            state[d] = "top"
            flag = None
        elif op == "sarq" and a == "$63":
            require(read(d) == "top")
            state[d] = ("bit", bit, "next")
            flag = None
        elif op == "andq":
            x, y = read(a), read(d)
            if isinstance(x, tuple) and x[0] == "bit":
                x, y = y, x
            state[d] = term(x, y)
            flag = None
        elif op == "xorq":
            def terms(x):
                return x if isinstance(x, frozenset) else frozenset([x])
            state[d] = terms(read(a)) ^ terms(read(d))
            flag = None
        else:
            raise Unsupported

    require(read(idx) == idx)
    slots = {}
    for loc in inputs:
        val = state.get(loc, loc)
        if val == loc or val == 0 and loc in zeros:
            continue
        if isinstance(val, str) and val in inputs:
            equal.add((val, loc))
            continue
        require(isinstance(val, frozenset) and loc in val and len(val) == 3)
        pair = val - {loc}
        kind, other, _ = next(iter(pair))
        require(pair == {(kind, other, idx), (kind, other, "next")})
        require(kind not in slots)
        slots[kind] = loc, other
    require(set(slots) == {"lo", "hi"})
    (lo, other), (hi, same) = slots["lo"], slots["hi"]
    require(other == same and bit in inputs and other in inputs)
    require(not ({idx, lo, hi} & ({bit, other} | zeros)))
    require(all(isinstance(x, str) and x.startswith("%r") for x in zeros))
    for x, y in equal:
        require(x in inputs and y in inputs and not {x, y} & ({idx, lo, hi} | zeros))
        require(x.startswith("%") or y.startswith("%"))
    return idx, bit, other, lo, hi, sorted(zeros), sorted(equal)


def emit(label, spec):
    idx, bit, other, lo, hi, zeros, equal = spec

    def src(x):
        if x.endswith("(%rsp)"):
            return str(int(x[:-6] or 0) + 192) + "(%rsp)"
        return x

    # This is a leaf sequence. Preserve the red zone and both YMM registers.
    # Fall back to the original loop for nonzero initial indices or masks.
    ins = []
    for reg in [idx, *zeros]:
        ins.extend([f"testq {reg}, {reg}", f"jne {label}"])
    for x, y in equal:
        if not y.startswith("%"):
            x, y = y, x
        ins.extend([f"cmpq {x}, {y}", f"jne {label}"])
    ins += ["subq $192, %rsp", "vmovdqu %ymm0, (%rsp)", "vmovdqu %ymm1, 32(%rsp)",
            f"vmovq {src(bit)}, %xmm0", f"vmovq {src(other)}, %xmm1",
            "vpsllq $2, %xmm0, %xmm0", "vpsrlq $2, %xmm0, %xmm0",
            "vpclmulqdq $0, %xmm1, %xmm0, %xmm0",
            f"vmovq %xmm0, {idx}", f"xorq {idx}, {lo}",
            f"vpextrq $1, %xmm0, {idx}", f"xorq {idx}, {hi}",
            f"movq $62, {idx}", "vmovdqu (%rsp), %ymm0", "vmovdqu 32(%rsp), %ymm1",
            "addq $192, %rsp"]
    return "".join("\t" + line + "\n" for line in ins)


def fold_groups():
    # The pinned SysV function returns four 128-bit sums in the buffer
    # addressed by rdi. Its inputs are 32 u32 entries and two sets of
    # 16 u64 weights. Expand four entries at once with AVX2, then form
    # both products in each half with 128-bit PCLMULQDQ.
    code = [".cfi_startproc", "movq %rdi, %rax"]
    for half in range(2):
        for k in range(2):
            code.append(f"vpxor %xmm{k}, %xmm{k}, %xmm{k}")
        for q in range(0, 16, 4):
            code.append(f"vpmovzxdq {64*half+4*q}(%rsi), %ymm2")
            code.append("vextracti128 $1, %ymm2, %xmm3")
            for k in range(2):
                for part in range(2):
                    off = 128*k + 8*q + 16*part
                    code.append(f"vmovdqu {off}(%rdx), %xmm4")
                    for imm in (0, 17):
                        code.append(f"vpclmulqdq ${imm}, %xmm4, %xmm{2+part}, %xmm5")
                        code.append(f"vpxor %xmm5, %xmm{k}, %xmm{k}")
        for k in range(2):
            code.append(f"vmovdqu %xmm{k}, {32*half+16*k}(%rdi)")
    code.extend(["vzeroupper", "retq"])
    return "".join("\t" + line + "\n" for line in code)


def fold_body(text):
    start = text.index(".Lfunc_begin731:\n") + len(".Lfunc_begin731:\n")
    stop = text.index(".Lfunc_end731:", start)
    return text[start:stop]


def trace_inner4(text):
    """Report the v2 queue state and sponge path on stderr, for diagnostics only."""
    # Insert immediately before existing calls. Preserve the argument registers
    # and the Linux write syscall's clobbers, leaving the caller's frame intact.
    helpers = []
    for caller, callee, name, counters in [
        ("prove_leaf4", "spawn_tree_fill", "spawn", ("16(%rsi)", "24(%rsi)")),
        ("prove_leaf4", "TreeFill9claim_all", "claim", ("(%rdi)", "8(%rdi)")),
        ("prove_pure4", "prove_sponge_inner4", "sponge", None),
        ("prove_sponge_inner4", "prove_unpacked_core", "unpacked", None),
    ]:
        start = text.index(caller + "_lvm_v2:\n")
        end = text.index(".Lfunc_end", start)
        calls = list(re.finditer(r"^\tcallq\t\S*" + callee + r"_lvm_v2$", text[start:end], re.M))
        if len(calls) != 1:
            raise ValueError(f"expected one {caller} call to {callee}")
        pos = start + calls[0].start()
        label = ".Ltrace_inner4_" + name
        text = text[:pos] + f"\tcallq\t{label}\n" + text[pos:]
        code = [label + ":", "pushfq", "pushq %rax", "pushq %rcx", "pushq %r11",
                "pushq %rdi", "pushq %rsi", "pushq %rdx"]
        message = "inner4 " + name
        if counters:
            # At spawn the pointer includes the two Arc reference counts.
            # At claim_all it points directly at (written, next).
            code += [f"movq {counters[0]}, %rax", f"orq {counters[1]}, %rax",
                     f"leaq {label}_other(%rip), %rdx"]
            message += " empty"
        code += [f"leaq {label}_msg(%rip), %rsi"]
        if counters:
            code += ["cmovneq %rdx, %rsi"]
        code += ["movl $1, %eax", "movl $2, %edi", f"movl ${len(message)+1}, %edx", "syscall",
                 "popq %rdx", "popq %rsi", "popq %rdi", "popq %r11", "popq %rcx",
                 "popq %rax", "popfq", "retq", f'{label}_msg: .ascii "{message}\\n"']
        if counters:
            code += [f'{label}_other: .ascii "inner4 {name} work!\\n"']
        helpers.extend(code)
    return text + "\n.text\n" + "\n".join(helpers) + "\n"


def port(data, *, vector_fold=True):
    if hashlib.sha256(data).hexdigest() != PIN:
        raise ValueError("unexpected portable prover")
    counts = Counter()

    def change(m):
        label, body = m.groups()
        if "shldq\t%cl" not in body or "$64," not in body:
            return m[0]
        try:
            spec = recognize(body)
        except Unsupported:
            counts["unchanged"] += 1
            return m[0]
        counts["accelerated"] += 1
        return emit(label, spec) + m[0]

    text = LOOP.sub(change, data.decode())
    if vector_fold:
        text = text.replace(fold_body(text), fold_groups())
    print(dict(counts))
    return text


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--loops-only", action="store_true", help="retain the portable group fold")
    parser.add_argument("--trace-inner4", action="store_true", help="diagnose queue state and sponge calls on stderr")
    args = parser.parse_args()
    src = Path(__file__).resolve().parents[5] / "prover/prover-v2.s"
    with args.out.open("x") as f:
        text = port(src.read_bytes(), vector_fold=not args.loops_only)
        f.write(trace_inner4(text) if args.trace_inner4 else text)

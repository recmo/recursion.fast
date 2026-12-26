"""Differentially execute every edited loop with identical machine inputs."""
from pathlib import Path
import subprocess
import tempfile
import local_avx2 as port

REGS = ["%r" + s for s in ("ax", "bx", "cx", "dx", "si", "di", "bp", *map(str, range(8, 16)))]
SAVED = ["%rbx", "%rbp", "%r12", "%r13", "%r14", "%r15"]


def generate(f):
    def write(line):
        print(line, file=f)

    write(".text\n.globl compare\ncompare:")
    for r in SAVED:
        write("pushq " + r)
    write("subq $65536, %rsp")
    text = (Path(__file__).resolve().parents[5] / "prover/prover-v2.s").read_text()
    n = 0
    for m in port.LOOP.finditer(text):
        label, body = m.groups()
        if "shldq\t%cl" not in body or "$64," not in body:
            continue
        try:
            spec = port.recognize(body)
        except port.Unsupported:
            continue
        idx, bit, other, _, _, zeros, aliases = spec
        n += 1
        setup = []
        locations = REGS + sorted({x for x in (bit, other) if "(%rsp)" in x})
        for x, y in aliases:
            for loc in (x, y):
                if loc not in locations:
                    locations.append(loc)
        source = {reg: i for i, reg in enumerate(locations)}
        for x, y in aliases:
            a, b = source[x], source[y]
            source = {loc: (a if slot == b else slot) for loc, slot in source.items()}
        for loc in locations[len(REGS):]:
            assert -128 <= int(loc[:-6] or 0) <= 65528, loc
            setup.extend([f"movq seed+{8*source[loc]}(%rip), %rax", f"movq %rax, {loc}"])
        for r in REGS:
            setup.append(f"movq seed+{8*source[r]}(%rip), {r}")
        for r in [idx, *zeros]:
            setup.append(f"movq $0, {r}")
        write(f"movl ${int(label[4:].split('_')[0])}, function_id(%rip)")
        write(f"movl ${int(label.split('_')[1])}, block_id(%rip)")
        write("\n".join(setup))
        write(f"{label}_ref:\n{body}jne {label}_ref")
        for i, r in enumerate(REGS):
            write(f"movq {r}, ref+{8*i}(%rip)")
        write("\n".join(setup))
        write(port.emit(label, spec) + m[0])
        for i, r in enumerate(REGS):
            write(f"cmpq ref+{8*i}(%rip), {r}\njne .Lfail")
    write("xorl %eax, %eax\njmp .Lreturn\n.Lfail:\nmovl $1, %eax\n.Lreturn:\naddq $65536, %rsp")
    for r in reversed(SAVED):
        write("popq " + r)
    write('ret\n.section .note.GNU-stack,"",@progbits')
    for name, body in [("original", port.fold_body(text)), ("vector", port.fold_groups())]:
        write(f".text\n.globl {name}\n{name}:\n{body}.cfi_endproc")
    return n


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        with (d / "compare.s").open("w") as out:
            count = generate(out)
        (d / "main.c").write_text(r"""
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern void original(void *, const void *, const void *);
extern void vector(void *, const void *, const void *);
uint64_t seed[32], ref[16];
int function_id, block_id;
extern int compare(void);
int main(void) {
    uint64_t r = 972381;
    for (int i = 0; i < 32; ++i) {
        for (int j = 0; j < 32; ++j) {
            r ^= r << 13;
            r ^= r >> 7;
            r ^= r << 17;
            seed[j] = i == 0 ? 0 : i == 1 ? UINT64_MAX : r;
        }
        uint64_t a[8], b[8];
        original(a, seed, seed);
        vector(b, seed, seed);
        if (memcmp(a, b, sizeof a)) return 2;
        if (compare()) {
            fprintf(stderr, "mismatch at .LBB%d_%d, sample %d\n", function_id, block_id, i);
            return 1;
        }
    }
}
""")
        subprocess.run(["gcc", "main.c", "compare.s", "-o", "compare"], cwd=d, check=True)
        subprocess.run([d / "compare"], check=True)
        print(f"Compared all 15 general registers at {count} sites on 32 inputs each.")

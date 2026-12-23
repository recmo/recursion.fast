"""Small x86-64 ABI and routing checks for the post-go terminal hook."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from assemble_final import V2_DISPATCH, inject


# Each stub returns a distinct marker to a normal caller. Check the stack
# at the tail destination and RBX after the call, including its high bits.
STUBS = """
    .text
    .globl probe
probe:
    pushq %rbx
    movabsq $0x123456789abcdef0, %rbx
    callq .Lunified_v2_step
    movabsq $0x123456789abcdef0, %rdi
    cmpq %rdi, %rbx
    popq %rbx
    jne .Lbad
    retq
unified_step_lvm_unifiedportable:
    movl $1, %eax
    jmp .Lcheck
unified_step_lvm_unifiedaccelerated:
    movl $2, %eax
.Lcheck:
    movq %rsp, %rdx
    andl $15, %edx
    cmpl $8, %edx
    jne .Lbad
    retq
.Lbad:
    xorl %eax, %eax
    retq
    .section .note.GNU-stack,"",@progbits
"""

MAIN = """
#include <cpuid.h>
extern int probe(void);
int main(void) {
    unsigned a,b,c,d;
    __cpuid(1, a,b,c,d);
    int expected = EXPECTED;
    return probe() != expected;
}
"""


class Dispatch(unittest.TestCase):
    def test_native_and_masked(self):
        for ecx, expected in ((None, "(c & bit_PCLMUL) ? 2 : 1"),
                              (0xfffffffd, "1"), (2, "2")):
            with self.subTest(ecx=ecx), tempfile.TemporaryDirectory() as d:
                asm = Path(d) / "probe.s"
                exe = Path(d) / "probe"
                body = V2_DISPATCH
                if ecx is not None:
                    self.assertEqual(body.count("    cpuid\n"), 1)
                    body = body.replace("    cpuid\n",
                                        f"    xorl %ebx, %ebx\n    movl ${ecx}, %ecx\n")
                asm.write_text(STUBS + body)
                subprocess.run(["gcc", str(asm), "-x", "c", "-", "-o", str(exe)],
                               input=MAIN.replace("EXPECTED", expected), text=True, check=True)
                subprocess.run([exe], check=True)

    def test_insertion(self):
        for tier in ("v2", "v4p", "v4"):
            before = (
                "\tcmpw\t$28519, (%r13,%rax)\n\tjne\t.LBB1_0\n\tjmp\t.LBB1_1\n"
                ".LBB1_1:\n\tmovq\t160(%rsp), %rsi\n\ttestq\t%rsi, %rsi\n\tje\t.LBB1_2\n"
                "\t.cfi_escape 0x2e, 0x00\n\tmovl\t$1, %edx\n\tmovq\t%r13, %rdi\n"
                f"\tcallq\t_rust_dealloc_lvm_{tier}\n.LBB1_2:\n\t.cfi_escape 0x2e, 0x00\n")
            after = f"\tcallq\t_Timespec3now_lvm_{tier}\n"
            target = ".Lunified_v2_step" if tier == "v2" else "unified_step_lvm_unifiedaccelerated"
            self.assertEqual(inject(before+after, tier),
                             before + f"\tcallq\t{target}\n" + after +
                             (V2_DISPATCH if tier == "v2" else ""))


if __name__ == "__main__":
    unittest.main()

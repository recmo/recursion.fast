"""Check the terminal call site in each recursive tier."""
import unittest

from assemble_final import inject


class Dispatch(unittest.TestCase):
    def test_insertion(self):
        for tier in ("v2", "v4p", "v4"):
            before = (
                "\tcmpw\t$28519, (%r13,%rax)\n\tjne\t.LBB1_0\n\tjmp\t.LBB1_1\n"
                ".LBB1_1:\n\tmovq\t160(%rsp), %rsi\n\ttestq\t%rsi, %rsi\n\tje\t.LBB1_2\n"
                "\t.cfi_escape 0x2e, 0x00\n\tmovl\t$1, %edx\n\tmovq\t%r13, %rdi\n"
                f"\tcallq\t_rust_dealloc_lvm_{tier}\n.LBB1_2:\n\t.cfi_escape 0x2e, 0x00\n")
            after = f"\tcallq\t_Timespec3now_lvm_{tier}\n"
            self.assertEqual(inject(before+after, tier),
                             before + "\tcallq\tunified_step_lvm_unifiedaccelerated\n" + after)
            with self.assertRaises(ValueError):
                inject(before + "\tretq\n", tier)


if __name__ == "__main__":
    unittest.main()

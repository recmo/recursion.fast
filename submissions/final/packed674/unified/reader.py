"""Generate an aligned-width version of the pinned four-way row reader proof."""
from pathlib import Path
import sys


def reader(src):
    start = src.index("theorem read4IR_sem {")
    end = src.index("/-! ## 3. Compact Tape-to-Heap Copy", start)
    proof = src[start:end]
    # The original enumeration is used only for alignment and the word count.
    proof = proof.replace("theorem read4IR_sem", "theorem read_aligned")
    proof = proof.replace("lb = 768 ∨ lb = 784 ∨ lb = 512", "lb % 8 = 0 ∧ lb / 8 < 2 ^ 60")
    cases = "by rcases hlb with rfl | rfl | rfl <;> decide"
    if proof.count(cases) != 2:
        raise ValueError("unexpected row width obligations")
    proof = proof.replace(cases, "by unfold occ; omega", 1).replace(cases, "hlb.2")
    names = ("cr4_cap_sem", "cr4_leaf_sem", "cr4_nodeLoop", "word4Of_eq_wK")
    namespace = "Lvm6.Inner4Ary.XFront"
    opens = ""
    for name in names:
        qualified = f"{namespace}.{name}"
        opens += f"open private {qualified} from Lvm6Inner4XFront\n"
        proof = proof.replace(name, qualified)
    return f"""import Lvm6Inner4XFront

namespace Packed674.Unified.Machine
open {namespace}
{src[src.index('set_option autoImplicit'):src.index('namespace Lvm6.Inner4Ary.XFront')]}
{src[src.index('open RecursionFast'):src.index('/-! ## 1. Layout Constants')]}
{opens}
{proof}end Packed674.Unified.Machine
"""


if __name__ == "__main__":
    print(reader(Path(sys.argv[1]).read_text()), end="")

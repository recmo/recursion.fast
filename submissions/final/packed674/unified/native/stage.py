"""Generate the shared-opening example from the pinned arithmetic helpers."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from layout import UNIFIED, tree, node

def section(src, begin, end):
    start = src.index(begin)
    return src[start:src.index(end, start)]

def stage(r3core, out):
    out.mkdir(parents=True, exist_ok=True)
    src = (r3core / "src/open6.rs").read_text()
    claim = (r3core / "src/claim.rs").read_text()
    # The dense fold kernel is independent of the wire format. Keep the
    # staged implementation's NTT basis, ring tables and extension field.
    arithmetic = [
        section(claim, "pub(crate) fn phi_tables(", "// --------"),
        section(src, "fn ring_coefficients(", "/// Fill unused shape-B"),
        section(src, "fn times_x_strided(", "fn draw_positions("),
    ]
    (out / "arithmetic.rs").write_text("\n".join(arithmetic))
    (out / "shared.rs").write_text((here / "shared.rs").read_text() + "\n" + (here / "checks.rs").read_text())
    (out / "main.rs").write_text((here / "tests.rs").read_text())
    (out / "lengths.txt").write_text("\n".join(map(str, UNIFIED.wire()[1])))
    (out / "phases.rs").write_text(repr(tree() + node()).replace("[", "&["))

if __name__ == "__main__":
    stage(*(Path(x) for x in sys.argv[1:]))

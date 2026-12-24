"""Contract the aligned typed prefix and cache the other recurring page ranges.

Apply to an unbundled Lean stage. Works before or after carry_input.py.
"""
from pathlib import Path
import sys


def rewrite(name, text):
    if name != "SparseTables":
        return text
    memo, rectangle = Path(__file__).with_suffix(".lean.inc").read_text().split("-- Rectangle\n")
    start = text.index("def makeContext ")
    end = text.index("def context ", start)
    text = text[:start] + memo + text[end:]
    anchor = "/-- Materialize all three equality"
    for old, new in (
        ("Array.getElem_ofFn,m2B_mul]\n  rfl\n\nstructure State",
         "memo_eq,m2B_mul]\n  rfl\n\nstructure State"),
        (anchor, rectangle + "\n" + anchor),
        ("def typed (r lo : List FE2)", "def typed (basis : Periodic.Basis) (r lo : List FE2)"),
        ("  run 0 (24*page) (17*page) +", "  prefixRun r lo ctx basis v t +"),
        ("def scalar (o : Wire.FastResult)", "def scalar (b : Periodic.Basis) (o : Wire.FastResult)"),
        ("* typed o.ry", "* typed b o.ry"),
        ("    (h : ctx.low = eqAtFB lo.tail) :\n    scalar o ctx lo",
         "    (h : ctx.low = eqAtFB lo.tail) (b : Periodic.Basis) (hs : Rect ctx b) :\n    scalar b o ctx lo"),
        ("    h,cacheEq_eq,Stripes.reads_eq", "    h,cacheEq_eq,prefixRun_eq _ _ _ _ hs,Stripes.reads_eq"),
        ("  scalar o g.ctx lo +", "  scalar b o g.ctx lo +"),
        ("scalar_eq _ _ _ hl,byPages", "scalar_eq _ _ _ hl _ (rect lo.tail hi vs),byPages"),
    ):
        if text.count(old) != 1:
            raise ValueError(f"expected exactly one {old!r}")
        text = text.replace(old, new)
    return text


def tensor_context(stage):
    path = Path(stage) / "lean" / "SparseTables.lean"
    path.write_text(rewrite(path.stem, path.read_text()))


if __name__ == "__main__":
    tensor_context(sys.argv[1])

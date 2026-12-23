"""Preserve rank-one lane coefficients from the bank through contraction.

Apply after cached_factors and before bundling the sparse stage.
"""
from pathlib import Path
import sys


def rewrite(name, text):
    if name not in ("SparseBank", "SparseTables", "SparseCached", "SparseFront"):
        return text
    fragments = Path(__file__).with_suffix(".lean.inc").read_text()
    bank, lanes = fragments.split("-- Lane contraction\n")
    row, lookup = bank.split("-- Bank output\n")
    changes = []
    if name == "SparseBank":
        i = text.index("private def bankExpand ")
        j = text.index("/- The two fixed sigma", i)
        k = text.index("private def bankRead ", j)
        end = text.index("end Packed674.Unified.Terminal.Grid", k)
        text = text[:i] + row + text[j:k] + lookup + "\n" + text[end:]
        changes += [
            ("List (Array FE2 × Array FE2)", "List LaneRow"),
            ("(#[],#[]) = makeRow", "default = makeRow"),
            ("private def makeRow (w : Array FE2) (p : List FE2) :=",
             "private def makeRow (w : Array FE2) (p : List FE2) : LaneRow :="),
            ("(bankExpand seg (a.map Prod.fst),bankExpand seg (a.map Prod.snd))",
             "⟨seg,a.map Prod.fst,a.map Prod.snd⟩"),
            ("(bankExpand seg (bankLanes w 0), bankExpand seg (bankLanes w 1))",
             "⟨seg,bankLanes w 0,bankLanes w 1⟩"),
            ("Two endpoints, each with 32 conjugates and two columns of 150 entries.",
             "Store both endpoints and their 32 conjugates without expansion."),
        ]
    if name == "SparseTables":
        i = text.index("def lanes (col : ColFn)")
        j = text.index("def physical (col : ColFn)", i)
        text = "import SparseBank\n" + text[:i] + lanes + "\n" + text[j:]
        changes += [
            ("(col : ColFn)", "(col : LaneRow)"),
            ("cols : ColFn × ColFn", "cols : LaneRow × LaneRow"),
            ("physicalPages col top", "physicalPages col.read top"),
            ("partPages cols sp", "partPages (laneView cols) sp"),
            ("byPages sp o μ ds cols (", "byPages sp o μ ds (laneView cols) ("),
            ("dotFused x sp o μ ts ds cols", "dotFused x sp o μ ts ds (laneView cols)"),
        ]
    if name in ("SparseTables", "SparseCached"):
        changes += [
            ("(cols : Columns)", "(cols : LaneColumns)"),
            ("dotBasis x sp o μ ts ds cols", "dotBasis x sp o μ ts ds (laneView cols)"),
        ]
    if name == "SparseFront":
        changes.append(("bundleBank a.sp a.o a.μ a.ts cols",
                        "bundleBank a.sp a.o a.μ a.ts (laneView cols)"))
    for old, new in changes:
        if old not in text:
            raise ValueError(f"{name} expected {old!r}")
        text = text.replace(old, new)
    return text


def segmented_lanes(stage):
    lean = Path(stage) / "lean"
    out = {}
    for name in ("SparseBank", "SparseTables", "SparseCached", "SparseFront"):
        path = lean / (name + ".lean")
        out[path] = rewrite(name, path.read_text())
    for path, text in out.items():
        path.write_text(text)


if __name__ == "__main__":
    segmented_lanes(sys.argv[1])

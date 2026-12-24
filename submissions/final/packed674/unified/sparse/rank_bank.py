"""Factor the top Keccak endpoint after checking its complete weight matrix.

Run on the unbundled stage after segmented_lanes.py, if enabled. A standalone
test with the expanded bank and 19 synthetic dense-bottom / rank-one-top
claim pairs returned identical arrays. The median time for the bank fell
from 5.265 to 3.552 ms. These are isolated timings, not badge results.
"""
from pathlib import Path
import sys


def rewrite(source):
    segmented = "structure LaneRow where" in source
    start = source.index("/-- Store both endpoints" if segmented else "/-- Two endpoints")
    body = Path(__file__).with_suffix(".lean.inc").read_text()
    if segmented:
        expanded = "(bankExpand seg (rankLanes b s 0), bankExpand seg (rankLanes b s 1))"
        if body.count(expanded) != 1:
            raise ValueError("review rank-one row assembly")
        body = body.replace(expanded, "⟨seg,rankLanes b s 0,rankLanes b s 1⟩")
        body = body.replace("(#[],#[]) = makeRow", "default = makeRow")
    source = source[:start] + body + "\n" + source[start:]
    read = source[source.index("private theorem bankRead_eq"):source.index("theorem lookupBank_eq")]
    checked = read.replace("bankRead_eq", "checkedRead_eq").replace("bankRows claim", "checkedRows claim")
    checked = checked.replace("row_eq,", "checkedRow_eq,")
    for old, new in [
        ("(bankRows sp.1, bankRows sp.2)", "(bankRows sp.1, checkedRows sp.2)"),
        ("materializeBank,bankRead_eq]", "materializeBank,bankRead_eq,checkedRead_eq]"),
        (read, read + checked),
    ]:
        if source.count(old) != 1:
            raise ValueError(f"review changed SparseBank anchor {old}")
        source = source.replace(old, new)
    return source


if __name__ == "__main__":
    path = Path(sys.argv[1]) / "lean/SparseBank.lean"
    path.write_text(rewrite(path.read_text()))

"""Stage the factored signature and continuation rows before sparse bundling.

The proof below rewrites the accelerated constructor back to the full input
record on the context required by input_eq. No assumptions on low length or
on the correctness of a signed trace are added.
"""
import argparse
from pathlib import Path
import shutil
import sys
import tempfile


def once(text, anchor, replacement):
    if text.count(anchor) != 1:
        raise ValueError(f"expected exactly one {anchor!r}")
    return text.replace(anchor, replacement)


def rewrite(name, text):
    if name != "SparseTables":
        return text
    proof = Path(__file__).with_suffix(".lean.inc").read_text()
    anchor = "def Input.get (x : Input)"
    text = once(text, anchor, proof + "\n" + anchor)
    text = once(text, "(input r lo ctx (compact ctx).digits).get",
                "(Carry.build r lo ctx (compact ctx).digits).get")
    text = once(text, "  funext l\n  simp only [input,eqTable_eq,message_eq",
                "  rw [Carry.build_eq r lo ctx h]\n  funext l\n  simp only [input,eqTable_eq,message_eq")
    text = once(text, "(input r lo.tail g.ctx g.digits).get",
                "(Carry.build r lo.tail g.ctx g.digits).get")
    return once(text, "(input r lo.tail (compact ctx).ctx (compact ctx).digits).get",
                "(Carry.build r lo.tail (compact ctx).ctx (compact ctx).digits).get")


def carry_input(stage, out):
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "joint"))
    from release import graph, check_sizes

    out.mkdir(parents=True, exist_ok=True)
    if (out / "lean").exists() or (out / "claim.json").exists():
        raise ValueError("use a fresh directory or an entry containing only prover/")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        dest = Path(tmp) / "lean"
        shutil.copytree(stage / "lean", dest)
        tables = dest / "SparseTables.lean"
        tables.write_text(rewrite(tables.stem, tables.read_text()))
        graph(dest)
        claim = Path(tmp) / "claim.json"
        shutil.copyfile(stage / "claim.json", claim)
        check_sizes(dest, claim, out)
        dest.rename(out / "lean")
        claim.rename(out / "claim.json")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", type=Path)
    parser.add_argument("out", type=Path)
    carry_input(**vars(parser.parse_args()))

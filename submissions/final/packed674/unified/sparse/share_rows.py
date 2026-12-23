"""Share the matrix row stream between startup construction and validation.

Run on an unbundled sparse stage, before bundle.py. Only the staged
UnifiedInstance changes. Both projections are definitionally equal to the
original implementation, with the original verifier check proved in Lean.
"""
import argparse
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "joint"))
from release import graph, check_sizes


def once(text, anchor):
    if text.count(anchor) != 1:
        raise ValueError(f"expected exactly one {anchor!r}")
    return text.split(anchor)


def rewrite(lean):
    # Copy the two original predicates verbatim except for the source of
    # the row array. The equality proof fails if the checks drift apart.
    phi = (lean / "Lvm6VPhiChkG.lean").read_text()
    _, phi = once(phi, "def phiChkG (Q : Program) (lay : Lay) (P : PT) : Bool :=\n"
                       "  let ka := rowsKG Q lay\n")
    phi = phi.split("\n\n", 1)[0]
    matrix = (lean / "TerminalMatrix.lean").read_text()
    _, checks = once(matrix, "def Cache.checked (m : Cache) (q : Program) (lay : Lay) :=\n"
                             "  phiChkG q lay m.table")
    checks = checks.split("\n\n", 1)[0]
    path = lean / "UnifiedInstance.lean"
    pre, post = once(path.read_text(),
                     "def liveCache := Matrix.build (Lvm6.V.rowsKG program liveLay)\n\n"
                     "def liveOk : Bool :=\n"
                     "  Terminal.guard liveLay && aliases liveLay && liveCache.checked program liveLay")
    before, after = once(post, "simp only [liveOk, Bool.and_eq_true] at h")
    path.write_text(pre + f"""namespace Matrix
open Lvm6.V

private def checkEntries (ka : Array (FE2 × Nat)) (P : PT) : Bool :=
{phi}

private def validate (ka : Array (FE2 × Nat)) (m : Cache) : Bool :=
  checkEntries ka m.table{checks}

/-- The row array is local to this function. Only the compact matrix
    representation and its validation result survive initialization. -/
def buildChecked (q : Program) (ly : Lay) : Cache × Bool :=
  let entries := rowsKG q ly
  let m := build entries
  (m, validate entries m)

theorem buildChecked_eq (q : Program) (ly : Lay) :
    (buildChecked q ly).1 = build (rowsKG q ly) ∧
    (buildChecked q ly).2 = (buildChecked q ly).1.checked q ly := ⟨rfl, rfl⟩

end Matrix

private def initialized := Matrix.buildChecked program liveLay
def liveCache := initialized.1

def liveOk : Bool :=
  Terminal.guard liveLay && aliases liveLay && initialized.2

private theorem validated :
    initialized.2 = liveCache.checked program liveLay :=
  (Matrix.buildChecked_eq program liveLay).2""" + before +
                    "simp only [liveOk, validated, Bool.and_eq_true] at h" + after)


def share_rows(stage, out):
    out.mkdir(parents=True, exist_ok=True)
    if (out / "lean").exists() or (out / "claim.json").exists():
        raise ValueError("use a fresh directory or an entry containing only prover/")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        dest = Path(tmp) / "lean"
        shutil.copytree(stage / "lean", dest)
        rewrite(dest)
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
    share_rows(**vars(parser.parse_args()))

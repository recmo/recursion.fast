"""Factor aligned unit diagonals in the strided runs after locality.py.

On the candidate 13 fixture this forms 189 node and 190 leaf groups.
In an isolated alternating-order CPU diagnostic with the same localized
plans and 17 synthetic points, both paired outputs agreed every time.
Median paired evaluation fell from 11.441 ms to 10.820 ms, faster for
all 17 points. These are kernel timings, not full badge measurements.
"""
from pathlib import Path
import shutil
import sys


def diagonal(stage):
    lean = Path(stage) / "lean"
    module = lean / "SparseDiagonal.lean"
    if module.exists():
        raise FileExistsError(module)
    path = lean / "SparsePhi.lean"
    src = path.read_text()
    for old, new in (
        ("private theorem folded ", "attribute [local irreducible] Diagonal.plan Diagonal.evaluate Diagonal.tables foldPT\nprivate theorem folded "),
        ("(foldPT P) pg pp eg ep og [] fa ctx tabs lp le =",
         """(Diagonal.plan (foldPT P)).1 pg pp eg ep og [] fa ctx tabs lp le +
      Diagonal.evaluate (Diagonal.plan (foldPT P)).2 ctx.m ctx.b fa ctx.sm.hi ctx.sb.hi
        (Diagonal.fromTabs ctx.m ctx.b tabs) ="""),
        ("rw [ptSum _ (fold_ok P ok) ks fa _ _ hm hb,ptSum _ ok ks fa _ _ hm hb,fold_sum]",
         """rw [Diagonal.fromTabs_eq ks _ _ (by omega) (by omega),
    ptSum _ (Diagonal.plan_ok _ (fold_ok P ok)) ks fa _ _ hm hb,ptSum _ ok ks fa _ _ hm hb,
    ← fold_sum P,← Diagonal.evaluate_eq (foldPT P) _ _ _ (by omega) (by omega)]
  exact Diagonal.reorder _ _ _ _ _ _"""),
        ("def foldedNode := foldPT phiPlainNoGKPure4", "def foldedNode := Diagonal.plan (foldPT phiPlainNoGKPure4)"),
        ("def foldedLeaf := foldPT phiPlainNoGKLeaf4", "def foldedLeaf := Diagonal.plan (foldPT phiPlainNoGKLeaf4)"),
        ("    let loPlainPure :=", "    let ds := Diagonal.fromTabs ctx.m ctx.b tabs\n    let loPlainPure :="),
        ("foldedNode phiPlainGKPure4", "foldedNode.1 phiPlainGKPure4"),
        ("foldedLeaf phiPlainGKLeaf4", "foldedLeaf.1 phiPlainGKLeaf4"),
        ("loPlainPure loEvenPure,", "loPlainPure loEvenPure +\n       Diagonal.evaluate foldedNode.2 ctx.m ctx.b fa ctx.sm.hi ctx.sb.hi ds,"),
        ("loPlainLeaf loEvenLeaf)", "loPlainLeaf loEvenLeaf +\n       Diagonal.evaluate foldedLeaf.2 ctx.m ctx.b fa ctx.sm.hi ctx.sb.hi ds)"),
    ):
        if src.count(old) != 1:
            raise ValueError(f"expected exactly one occurrence of {old!r}")
        src = src.replace(old, new)
    shutil.copyfile(Path(__file__).with_name(module.name), module)
    path.write_text("import SparseDiagonal\n" + src)


if __name__ == "__main__":
    diagonal(sys.argv[1])

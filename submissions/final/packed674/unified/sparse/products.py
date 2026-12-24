"""Install checked common products after locality.py, before bundling.

On the candidate 13 fixture, 48 shared products avoid 11,420 repeated
packed multiplications. The 16-term cutoff keeps the materialized table
small. An isolated diagnostic on 23 synthetic mid/low tables with the
real terminal GK and localized plan measured median kernel CPU times of
1.344 ms before and 1.106 ms after. These are not end-to-end timings.
"""
from pathlib import Path
import shutil
import sys


def products(stage):
    lean = Path(stage) / "lean"
    module = lean / "SparseProducts.lean"
    if module.exists():
        raise FileExistsError(module)
    path = lean / "UnifiedDotDirect.lean"
    src = path.read_text()
    for old, new, n in (
        ("(plan : GK2L) (f : Nat → FE2)", "(plan : GK2L) (bank : Products.Bank plan.grpMid) (f : Nat → FE2)", 2),
        ("evalGK2LWithLoVals g plan f", "Products.evaluate g plan bank f", 1),
        ("directGK g plan f", "directGK g plan bank f", 1),
        ("[directGK,highTable", "[directGK,Products.evaluate_eq,highTable", 1),
        ("(m : Cache) (γ : FE2)", "(m : Cache) (bank : Products.Bank m.plan.grpMid) (γ : FE2)", 1),
        ("default) m.plan (fun i", "default) m.plan bank (fun i", 1),
        ("Cache.direct_eq (m : Cache)", "Cache.direct_eq (m : Cache) (bank : Products.Bank m.plan.grpMid)", 1),
        ("m.direct γ p =", "m.direct bank γ p =", 1),
        ("exact directGK_eq _ _ _ _ _", "exact directGK_eq _ _ bank _ _ _", 1),
        ("def wireDirect :", "def productBank := Products.prepare localCache.plan.grpMid\n\ndef wireDirect :", 1),
        ("localCache.direct w.1", "localCache.direct productBank w.1", 1),
        ("  simp only [wireDirect,localCache_eq,wireLookup,Matrix.Cache.direct_eq liveCache hc]",
         """  rw [← localCache_eq] at hc
  simp only [wireDirect,Matrix.Cache.direct_eq localCache productBank hc]
  simp only [wireLookup,localCache_eq]""", 1),
    ):
        if src.count(old) != n:
            raise ValueError(f"expected {n} occurrences of {old!r}")
        src = src.replace(old, new)
    shutil.copyfile(Path(__file__).with_name(module.name), module)
    path.write_text("import SparseProducts\n" + src)


if __name__ == "__main__":
    products(sys.argv[1])

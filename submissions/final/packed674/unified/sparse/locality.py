"""Reallocate constant 2-level evaluation plans in access order, after twinruns."""
from pathlib import Path
import shutil
import sys


def locality(stage):
    lean = Path(stage) / "lean"
    module = lean / "SparseLocality.lean"
    if module.exists():
        raise FileExistsError(module)
    phi = lean / "SparsePhi.lean"
    direct = lean / "UnifiedDotDirect.lean"

    prefix, paired = phi.read_text().split("def paired (pt :")
    body, proof = paired.split("theorem paired_eq :")
    names = []
    for kind in ("plain", "even"):
        for side in ("Pure4", "Leaf4"):
            plan = f"{kind}Plan2L{side}"
            name = f"local{kind.title()}{side}"
            if body.count(plan) != 2:
                raise ValueError(f"unexpected uses of {plan}")
            prefix += f"def {name} := Locality.arrange {plan}\n"
            body = body.replace(plan, name)
            names.append(name)
    old = "unfold paired phiFastInner4Pair"
    if proof.count(old) != 1:
        raise ValueError("unexpected paired proof")
    proof = proof.replace(old, old + "\n  simp only [" + ",".join(names + ["Locality.arrange_eq"]) + "]")
    source = (
        "import SparseLocality\n" + prefix + "def paired (pt :" + body
        + "theorem paired_eq :" + proof
    )

    text = direct.read_text()
    for old, new in (
        ("def wireDirect :", """def localCache : Matrix.Cache :=
  { liveCache with plan := Locality.arrange liveCache.plan }

theorem localCache_eq : localCache = liveCache := by
  simp [localCache,Locality.arrange_eq]

def wireDirect :"""),
        ("liveCache.direct w.1", "localCache.direct w.1"),
        ("[wireDirect,wireLookup,", "[wireDirect,localCache_eq,wireLookup,"),
    ):
        if text.count(old) != 1:
            raise ValueError(f"unexpected occurrences of {old!r}")
        text = text.replace(old, new)

    shutil.copyfile(Path(__file__).with_name(module.name), module)
    phi.write_text(source)
    direct.write_text(text)


if __name__ == "__main__":
    locality(sys.argv[1])

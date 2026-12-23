"""Retain endpoint tables across the four dot-product evaluations.

Apply after shared_windows on the unbundled stage.
"""
from pathlib import Path
import sys


def rewrite(name, text):
    if name == "SparseCached":
        changes = [
            ("(bottom.getD k.val #[]).toList.take 12", "endpoint false ((bottom.getD k.val #[]).toList.take 12)"),
            ("(top.getD k.val #[]).toList.take 12", "endpoint true ((top.getD k.val #[]).toList.take 12)"),
        ]
    elif name == "SparseTables":
        body = Path(__file__).with_suffix(".lean.inc").read_text()
        changes = [
            ("structure Part where", body + "\nstructure Part where"),
            ("  bottom : List FE2\n  top : List FE2", "  bottom : Endpoint\n  top : Endpoint"),
            ("⟨cols k, coeffRow sp.1 k, coeffRow sp.2 k,", "⟨cols k, endpoint false (coeffRow sp.1 k), endpoint true (coeffRow sp.2 k),"),
            ("physical t.cols.1 false t.bottom", "t.bottom.run t.cols.1"),
            ("physical t.cols.2 true t.top", "t.top.run t.cols.2"),
            ("[makePart,Part.get,Carry.planeDot_eq", "[makePart,Part.get,runEndpoint_eq,Carry.planeDot_eq"),
        ]
    else:
        return text
    for old, new in changes:
        if text.count(old) != 1:
            raise ValueError(f"{name} expected exactly one {old!r}")
        text = text.replace(old, new)
    return text


def endpoint_tables(stage):
    lean = Path(stage) / "lean"
    out = {}
    for name in ("SparseTables", "SparseCached"):
        path = lean / (name + ".lean")
        out[path] = rewrite(name, path.read_text())
    for path, text in out.items():
        path.write_text(text)


if __name__ == "__main__":
    endpoint_tables(sys.argv[1])

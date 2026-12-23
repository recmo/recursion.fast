"""Contract identity pairs and cache the thirteen active plane conjugates.

Run on the unbundled stage after tensor_context and carry_input.
"""
from pathlib import Path
import sys


def rewrite(name, text):
    if name not in ("SparseTables", "SparseCached"):
        return text
    digits, plane = Path(__file__).with_suffix(".lean.inc").read_text().split("-- Fixed plane\n")
    if name == "SparseTables":
        changes = (
            ("structure State where", digits + "structure State where"),
            ("(lowPair id 7 r lo) tail,b.high", "(digitPair 7 r lo) tail,b.high"),
            ("[makeState,State.get", "[makeState,digitPair_eq,State.get"),
            ("m2B (lowPair id 3 r p)", "m2B (digitPair 3 r p)"),
            ("[aligned,eqTable_eq", "[aligned,digitPair_eq,eqTable_eq"),
            ("m2B (lowPair id 8 t.planePoint lo)", "m2B (digitPair 8 t.planePoint lo)"),
            ("[makePart,Part.get,orbitPair", "[makePart,Part.get,digitPair_eq,orbitPair"),
            ("m2B (lowPair id 7 r lo) (m2B d h)", "m2B (digitPair 7 r lo) (m2B d h)"),
            ("hr,show (2 : Nat)^7 = 128 by rfl,m2B_mul", "hr,digitPair_eq,show (2 : Nat)^7 = 128 by rfl,m2B_mul"),
            ("let low := lowPair id 7 r lo", "let low := digitPair 7 r lo"),
            ("[scalar,eqTable_eq", "[scalar,digitPair_eq,eqTable_eq"),
        )
    else:
        changes = (
            ("namespace Tables\n", "namespace Tables\n\n" + plane),
            ("  let cache := Array.ofFn fun k : Fin 32 =>",
             "  let plane := powerRows (Array.ofFn fun i : Fin 13 => eqAtFB (o.ry.drop 14) (32+i.val))\n"
             "  let cache := Array.ofFn fun k : Fin 32 =>"),
            ("sumRangeFE2 128 (planePage k (o.ry.drop 14))", "planeWeight (plane.getD k.val #[])"),
            ("coeffRow,Array.map_ofFn,Function.comp_def", "coeffRow,Array.map_ofFn,Function.comp_def,planeWeight_eq"),
        )
    for old, new in changes:
        if text.count(old) != 1:
            raise ValueError(f"expected exactly one {old!r}")
        text = text.replace(old, new)
    return text


def cached_factors(stage):
    lean = Path(stage) / "lean"
    out = {}
    for name in ("SparseTables", "SparseCached"):
        path = lean / (name + ".lean")
        out[path] = rewrite(name, path.read_text())
    for path, text in out.items():
        path.write_text(text)


if __name__ == "__main__":
    cached_factors(sys.argv[1])

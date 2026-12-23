"""Gather two shared page windows once per evaluation point.

Apply to the unbundled output of segmented_lanes.
"""
from pathlib import Path
import sys


def rewrite(name, text):
    if name == "SparseCached":
        changes = [("      weights.getD k.val #[]⟩", "      Carry.planeWeights (weights.getD k.val #[])⟩")]
    elif name == "SparseTables":
        body = Path(__file__).with_suffix(".lean.inc").read_text()
        i = text.index("def fastMessage ")
        j = text.index("def buildRows ", i)
        text = text[:i] + body + "\n" + text[j:]
        changes = [
            ("def buildRows (r lo", "def buildRows (dShared : Shared) (r lo"),
            ("(fastMessage (r.take 7) lo v ctx).read", "(fastMessage (r.take 7) lo v ctx dShared).read"),
            ("def build (r lo", "def build (dShared : Shared) (r lo"),
            ("    buildRows r lo ctx", "    buildRows dShared r lo ctx"),
            ("    build r lo ctx (compact ctx).digits", "    build (shared ctx) r lo ctx (compact ctx).digits"),
            ("(Carry.build r lo ctx", "(Carry.build (Carry.shared ctx) r lo ctx"),
            ("(Carry.build r lo.tail (compact ctx).ctx", "(Carry.build (Carry.shared ctx) r lo.tail (compact ctx).ctx"),
            ("(b : Periodic.Basis) (pads : Nat → Nat → FE2) :=", "(b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :="),
            ("(Carry.build r lo.tail g.ctx", "(Carry.build d r lo.tail g.ctx"),
            ("(compact ctx) lo b (padRows ctx).read =", "(compact ctx) lo b (padRows ctx).read (Carry.shared ctx) ="),
            ("planePoint : List FE2\n  weights : Array FE2", "planePoint : List FE2\n  weights : Array GatherFactor"),
            ("Array.ofFn fun i : Fin 64 => f (eqAtFB ((o.ry.take 14).drop 8) i.val)⟩",
             "Carry.planeWeights (Array.ofFn fun i : Fin 64 => f (eqAtFB ((o.ry.take 14).drop 8) i.val))⟩"),
            ("(sumRangeFE2 64 (fun i => m2B (t.weights.getD i 0) (g.ctx.page (8128+i))))",
             "(dotGFArr t.weights d.plane 0 0 64)"),
            ("g lo b pads + t.", "g lo b pads d + t."),
            ("(padRows (compact ctx).ctx).read =\n      partPages", "(padRows (compact ctx).ctx).read (Carry.shared (compact ctx).ctx) =\n      partPages"),
            ("  rw [show (padRows (compact ctx).ctx).read", "  rw [show Carry.shared (compact ctx).ctx = Carry.shared ctx by rfl,\n      show (padRows (compact ctx).ctx).read"),
            ("[makePart,Part.get,digitPair_eq", "[makePart,Part.get,Carry.planeDot_eq,digitPair_eq"),
            ("let pads := (padRows g.ctx).read", "let pads := (padRows g.ctx).read\n  let d := Carry.shared g.ctx"),
            ("term.2.get g lo b pads)", "term.2.get g lo b pads d)"),
        ]
    else:
        return text
    for old, new in changes:
        if old not in text:
            raise ValueError(f"{name} expected {old!r}")
        text = text.replace(old, new)
    return text


def shared_windows(stage):
    lean = Path(stage) / "lean"
    out = {}
    for name in ("SparseTables", "SparseCached"):
        path = lean / (name + ".lean")
        out[path] = rewrite(name, path.read_text())
    for path, text in out.items():
        path.write_text(text)


if __name__ == "__main__":
    shared_windows(sys.argv[1])

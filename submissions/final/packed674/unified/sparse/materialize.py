"""Accelerate startup of the checked sparse tables after startup.py.

The plan builder and slot index remain untrusted. All generated entries
are checked against the original matrix before the verifier uses them.
"""
from pathlib import Path
import sys


RK_FOLD = """def RK.foldG {σ : Type} (f : σ → Q4 → σ) (k : RK) (s : σ) : σ :=
  k.runs.foldl (fun s r =>
    r.2.2.foldl (fun s l =>
      if l.p then f (f s (l.c,r.2.1,r.1,2*l.y)) (l.c*xF,r.2.1,r.1,2*l.y+1)
      else f s (l.c,r.2.1,r.1,l.y)) s) s

theorem RK.foldG_eq {σ : Type} (f : σ → Q4 → σ) (k : RK) (s : σ) :
    k.foldG f s = k.ents.foldl f s := by
  have line (o x : ℕ) (l : RL) (a : σ) :
      (l.ents o x).foldl f a =
        if l.p then f (f a (l.c,o,x,2*l.y)) (l.c*xF,o,x,2*l.y+1)
        else f a (l.c,o,x,l.y) := by
    cases l with | mk c y b => cases b <;> rfl
  simp only [RK.foldG,RK.ents,List.foldl_flatMap,← Array.foldl_toList,line]

"""


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"review changed initialization expression {old!r}")
    return text.replace(old, new)


def fold(text):
    marker = "/-- **`P.ents.foldl g` without the list.** -/"
    text = once(text, marker, RK_FOLD + marker)
    text = once(text, "P.rk.ents.foldl g s", "P.rk.foldG g s")
    text = once(text, "GK.foldG_eq, List.foldl_append", "GK.foldG_eq, RK.foldG_eq, List.foldl_append")
    return once(text, "  foldRange (fun s j => k.rows.foldl (fun s r => r.2.foldl (fun s t =>\n"
                "    g s (t.c, t.o, r.1 + j * 2 ^ k.a, k.wd t j)) s) s) 0 k.n s",
                "  let stride := 2 ^ k.a\n"
                "  foldRange (fun s j =>\n"
                "    let offset := j * stride\n"
                "    k.rows.foldl (fun s r => r.2.foldl (fun s t =>\n"
                "      g s (t.c, t.o, r.1 + offset, k.wd t j)) s) s) 0 k.n s")


def index(text):
    marker = "def mkIx (ka : Array (FE2 × ℕ)) : SlotIx := Id.run do\n"
    return once(text, marker, marker + "  if ka.isEmpty then return ⟨#[], #[]⟩\n")


def plans(text):
    i = text.index("private def loPatKey ")
    j = text.index("/-- Build a 2-level", i)
    key = text[i:j]
    key = key.replace("List UInt64", "Array ℕ").replace("Array UInt64", "Array ℕ")
    key = key.replace(".toUInt64", "").replace(".val\n", ".val.toNat\n").replace("return ks.toList", "return ks")
    text = text[:i] + key + text[j:]
    text = once(text, "patMap : Std.HashMap (List UInt64)", "patMap : Std.HashMap (Array ℕ)")
    text = once(text, "    let mut byMid : Std.HashMap ℕ (Array (FE2 × ℕ)) := {}",
                "    let mut byMid : Array (Array ℕ) := Array.replicate 512 #[]")
    i = text.index("        let coef := g.coef t", text.index("def buildGK2L "))
    j = text.index("    let sortedMids", i)
    text = text[:i] + """        if midIdx ≥ 512 then return default
        if (byMid.getD midIdx #[]).isEmpty then mids := mids.push midIdx
        byMid := byMid.modify midIdx fun xs => xs.push (8192 * g.lk.getD t 0 + loIdx)
""" + text[j:]
    i = text.index("      for item in items do", text.index("def buildGK2L "))
    j = text.index("      let sUnits", i)
    text = text[:i] + """      for item in items do
        let loIdx := item % 8192
        let cid := item / 8192
        if cid = 0 then units := units.push loIdx
        else
          let c := rdE g.cv (cid - 1)
          let ck := (c.re.val, c.im.val)
          if !byC.contains ck then ckeys := ckeys.push ck
          byC := byC.alter ck fun cur => some ((cur.getD #[]).push loIdx)
""" + text[j:]
    return text


def stage(root):
    lean = Path(root) / "lean"
    out = {}
    for name, patch in (("Lvm6VPhiChkG", fold), ("PackedBundle0240", index), ("Lvm6VPhi2L", plans)):
        path = lean / (name + ".lean")
        out[path] = patch(path.read_text())
    for path, text in out.items():
        path.write_text(text)


if __name__ == "__main__":
    stage(sys.argv[1])

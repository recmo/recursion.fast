"""Reduce transient allocation during certificate-backed verifier initialization.

Use on an unbundled stage before broad.py. The terminal table builder is
untrusted. As before, validation compares the actual table against all of
rowsKG and checks the plan against that table. The other rewrites preserve
the exact generic fold and bounds predicates, including malformed inputs.

On candidate 16's 2,104,722 rowsKG entries the localized one-core pilot
measured 862 ms for compact gather versus 1,483 ms for the old builder,
and 951 ms for streaming validation versus 1,130 ms for list validation.
Both validators and gk2lOk accepted the new table (720 rows, 2,230 groups).
These are CPU times for the two kernels. They exclude the additional
constant sharing in the guards and the hoisted slot bound.
"""
from pathlib import Path
import sys


GATHER = """def gather (entries : Array (FE2 × Nat)) : GK := Id.run do
  -- One index per entry instead of a five-element tuple. The quotient is
  -- the column, with the original entry index as the stable tie-breaker.
  let stride := entries.size + 1
  let mut buckets : Array (Array Nat) := Array.replicate 2048 #[]
  for j in [0:entries.size] do
    let k := (entries.getD j default).2
    let slot := ((k >>> 13) % 512) * 4 + k % 4
    buckets := buckets.modify slot fun xs => xs.push ((k >>> 22) * stride + j)
  let mut rows : Array (Nat × Nat × Nat × Nat) := #[]
  let mut gh : Array Nat := #[]
  let mut go : Array Nat := #[0]
  let mut cw : Array Nat := #[]
  let mut co : Array Nat := #[0]
  let mut lj : Array Nat := Array.mkEmpty entries.size
  let mut lk : Array Nat := Array.mkEmpty entries.size
  let mut cv := ByteArray.empty
  let mut dict : Std.HashMap (UInt64 × UInt64) Nat := {}
  for slot in [0:buckets.size] do
    let row := (buckets.getD slot #[]).qsort (fun x y => decide (x < y))
    if row.size != 0 then
      let g0 := gh.size
      let mut k := 0
      while k < row.size do
        let h := (row.getD k 0 / stride) / 2048
        gh := gh.push h
        while k < row.size && (row.getD k 0 / stride) / 2048 == h do
          let y := row.getD k 0 / stride
          cw := cw.push (y % 2048)
          while k < row.size && row.getD k 0 / stride == y do
            let e := entries.getD (row.getD k 0 % stride) default
            lj := lj.push ((e.2 >>> 2) % 2048)
            let c := e.1
            if c == 1 then lk := lk.push 0
            else
              match dict.get? (c.re.val,c.im.val) with
              | some id => lk := lk.push id
              | none =>
                let id := cv.size / 16 + 1
                for j in [0:8] do cv := cv.push (c.re.val >>> (8 * j).toUInt64).toUInt8
                for j in [0:8] do cv := cv.push (c.im.val >>> (8 * j).toUInt64).toUInt8
                dict := dict.insert (c.re.val,c.im.val) id
                lk := lk.push id
            k := k + 1
          co := co.push lj.size
        go := go.push cw.size
      rows := rows.push (2048*(slot/4),slot%4,g0,gh.size)
  return ⟨11,rows,gh,go,cw,co,lj,lk,cv⟩
"""

# Keep GK.foldG polymorphic. Explicit specialization in the nested
# loops can retain an extra reference to the cancellation state and
# force a copy of the full row array for each update.
FOLD = """/-- Stream checked gather entries in precisely the same order as GK.ents. -/
def GK.foldG {σ : Type} (f : σ → Q4 → σ) (g : GK) (s : σ) : σ :=
  g.rows.foldl (fun s r =>
    foldRange (fun s h =>
      let y := 2048 * g.gh.getD h 0
      let a := g.go.getD h 0
      foldRange (fun s c =>
        let w := g.cw.getD c 0 + y
        let b := g.co.getD c 0
        foldRange (fun s t => f s (g.coef t,r.2.1,r.1 + g.lj.getD t 0,w))
          b (g.co.getD (c+1) 0 - b) s)
        a (g.go.getD (h+1) 0 - a) s)
      r.2.2.1 (r.2.2.2-r.2.2.1) s) s

theorem GK.foldG_eq {σ : Type} (f : σ → Q4 → σ) (g : GK) (s : σ) :
    g.foldG f s = g.ents.foldl f s := by
  simp only [GK.foldG, GK.ents, rg, foldRange_eq, List.foldl_flatMap, List.foldl_map, ← Array.foldl_toList]
  rfl
"""


def once(src, old, new):
    if src.count(old) != 1:
        raise ValueError(f"expected exactly one occurrence of {old!r}")
    return src.replace(old, new)


def cache_guard(path, name, layout_vars):
    """Specialize only the deployed entry point. Keep the general theorem."""
    source = path.read_text()
    old = f"def {name} : Bool := {name}At layLeaf4 layPure4"
    _, body = source.split(f"def {name}At ({layout_vars} : Lay) : Bool :=")
    body = body.split("\n\n", 1)[0].replace(f"tiPure4Of {layout_vars}", "tiPure4")
    left, right = layout_vars.split()
    body = body.replace(left, "layLeaf4").replace(right, "layPure4")
    return once(source, old, f"def {name} : Bool :=" + body)


def startup(stage):
    lean = Path(stage) / "lean"
    matrix = lean / "TerminalMatrix.lean"
    checks = lean / "Lvm6VPhiChkG.lean"
    groups = lean / "PackedBundle0231Part1.lean"
    before, rest = matrix.read_text().split("def gather (entries :")
    _, after = rest.split("structure Cache where")
    built = before + GATHER + "\nstructure Cache where" + after

    src = checks.read_text()
    marker = "/-- **`P.ents.foldl g` without the list.** -/"
    src = once(src, marker, FOLD + "\n" + marker)
    src = once(src, "P.gk.foldl (fun s k => k.ents.foldl g s)", "P.gk.foldl (fun s k => k.foldG g s)")
    src = once(src, "CTpl.foldG_eq, AK.foldG_eq,", "CTpl.foldG_eq, AK.foldG_eq, GK.foldG_eq,")

    # The per-entry power used to be recomputed at every column and slot.
    # Keep it inside the short-circuiting guard for arbitrarily large l.
    start, body = groups.read_text().split("def GK.okB (g : GK) : Bool :=")
    bounds, tail = body.split("/-- **Its value** with its weights")
    bounds = once(bounds.replace("2 ^ g.l", "limit"), "&& g.rows.toList.all",
                  "&&\n  let limit := 2 ^ g.l\n  g.rows.toList.all")
    grouped = start + "def GK.okB (g : GK) : Bool :=" + bounds + "/-- **Its value** with its weights" + tail

    # All three call sites inspect the same concrete typed instance.
    # Avoid reconstructing its program for each guard. The original
    # implication proofs still apply by definitional equality.
    assembly = lean / "PackedBundle0252Part1.lean"
    node = lean / "Lvm6Inner4Node.lean"
    first = cache_guard(assembly, "guardPure4", "layL layP")
    second = cache_guard(node, "ksRegAffInner4B", "lyL lyP")
    assembly.write_text(first)
    node.write_text(second)
    matrix.write_text(built)
    checks.write_text(src)
    groups.write_text(grouped)


if __name__ == "__main__":
    startup(sys.argv[1])

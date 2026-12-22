import PackedRow

namespace Packed674
open Lvm

structure Sample where
  z : FE2
  weights : List FE2
  target : FE2
  deriving Inhabited

def twist32 (a : FE2) : FE2 := Nat.repeat FE2.sq 32 a

def initialTarget (t : FE2) (a : Array FE2) (r : FE2) : FE2 :=
  t + twist32 (a[0]! + twist32 (a[1]! + twist32 a[2]!)) +
  r * (a[0]! + r * (a[1]! + r * a[2]!))

def updateTarget (t a b : FE2) (v : Array FE2) : FE2 :=
  v[0]! + a * (t + v[0]!) + a.sq * v[1]! + b * (v[2]! + a * (v[2]! + v[3]!))

def Sample.step (s : Sample) (a b advice : FE2) : Sample :=
  { s with weights := s.weights.tail,
           target := s.target + (s.weights.head! + a + s.z * b) * advice }

-- A point evaluation carried through the next four or eight lane folds.
-- A previous layer is truncated to a power of two before zero extension,
-- so its contribution to each later four-coefficient overflow is zero.
structure Term where
  z : FE2
  scale : FE2
  skip : Nat

def factors (z : FE2) : Array FE2 := Id.run do
  let mut w := z
  let mut fs := #[]
  for r in roots16 do
    fs := fs.push (w.mulK r⁻¹)
    w := w.sq + w.mulK r
  return fs

def evaluate7 (fs : Array FE2) (skip : Nat) (poly : Array FE2) : FE2 := Id.run do
  let mut xs := #[ (1 : FE2) ]
  for j in [:7] do
    let f := fs[skip+j]!
    for k in [:xs.size] do xs := xs.push (xs[k]! * f)
  let mut acc : FE2 := 0
  for x in xs, c in poly do acc := acc + x*c
  return acc

def overflow (fs : Array FE2) (i : Nat) (v : Array FE2) : FE2 :=
  fs[i]! * (v[0]! + fs[0]!*v[1]! + fs[1]!*(v[2]! + fs[0]!*v[3]!))

def Term.final (t : Term) (alphas poly : Array FE2) : FE2 := Id.run do
  let fs := factors t.z
  let mut scale := t.scale
  for i in [:t.skip] do
    let a := alphas[12-t.skip+i]!
    scale := scale * (1 + a + a*fs[i]!)
  return scale * evaluate7 fs t.skip poly

def terminalCheck (s : Sample) (poly : Array FE2) : Bool :=
  let fs := factors s.z
  s.weights.isEmpty && s.target == evaluate7 fs 0 poly + overflow fs 7 (poly.extract 128 132)

structure Equation where
  lambda : FE2
  alphas : Array FE2
  poly : Array FE2
  required : FE2

end Packed674

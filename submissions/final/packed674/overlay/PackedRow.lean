import PackedDraw
import LvmFieldE2Fast
import Subfield32Domain

namespace Packed674
open Lvm

def readE (b : ByteArray) (i : Nat) : FE2 :=
  ⟨⟨(Layer.little b i 8).toUInt64⟩, ⟨(Layer.little b (i+8) 8).toUInt64⟩⟩

def bytesE (x : FE2) : ByteArray :=
  ByteArray.mk (FK.toBytes x.re).toArray ++ ByteArray.mk (FK.toBytes x.im).toArray

-- Normalized additive basis at an arbitrary K point. The basis vectors
-- are the same as #674, even though the evaluation points are random.
def roots16 : Array FK := Id.run do
  let mut rs := #[]
  for i in [:16] do
    let mut x : FK := ⟨(Lvm6.Subfield32.encode (2^i)).toUInt64⟩
    for r in rs do x := x * x + r * x
    rs := rs.push x
  return rs

def eval132 (x : FK) (poly : Array FE2) : FE2 := Id.run do
  let mut basis : Array FK := #[1]
  let mut w := x
  for r in roots16.extract 0 8 do
    let f := w * r⁻¹
    for j in [:min basis.size (132 - basis.size)] do
      basis := basis.push (basis[j]! * f)
    w := w*w + r*w
  let mut y : FE2 := 0
  for a in poly, v in basis do y := y + a.mulK v
  return y

def foldRow (x : FK) (cs : Array (FE2 × FE2)) (row : Array FE2) : FE2 := Id.run do
  let mut vs := row
  for (a,b) in cs do
    let t := a + b.mulK x
    vs := Array.ofFn fun i : Fin (vs.size/2) => vs[2*i.val+1]! + t * vs[2*i.val]!
  return vs[0]!

def restore (x : FK) (cs : Array (FE2 × FE2)) (poly : Array FE2)
    (wire : ByteArray) : Option ByteArray := do
  guard (wire.size = 240 ∧ cs.size = 4 ∧ poly.size = 132)
  let row := (Array.ofFn fun i : Fin 15 => readE wire (16*i.val)).push 0
  let missing := eval132 x poly + foldRow x cs row
  return wire ++ bytesE missing
end Packed674

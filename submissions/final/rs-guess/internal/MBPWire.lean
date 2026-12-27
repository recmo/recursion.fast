import SpeedProjection

namespace Packed674.Columns14.Internal.MBP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
set_option autoImplicit false

@[inline] private def accumulate (buf : Array FE2) (i : Nat) (x : FE2) : Array FE2 :=
  if h : i < buf.size then buf.set i (buf[i] + x) else buf

-- β = X/(1+X). Given the first limb coefficient, the second is just a shift.
@[inline] private def addWord (buf : Array FE2) (j : Nat) (x : FE2) : Array FE2 :=
  accumulate (accumulate buf (2*j) x) (2*j+1) (RowSpeed.shift x)

private def addExtra (buf : Array FE2) (e : Extra) : Array FE2 := Id.run do
  let mut out := buf
  for (a,c) in e.terms do
    out := addWord out (393216+a) c
    out := addWord out (393217+a) (m2B c yUnit)
  for (a,c) in e.raw do
    out := accumulate out a c
  return out

-- A 14-bit tile is shared by the two moved regions, the transcript,
-- the signature and the Keccak inputs and outputs.
private def words (buf : Array FE2) (low high : Array GatherFactor)
    (src dst len : Nat) : Array FE2 := Id.run do
  let mut out := buf
  for i in [:len] do
    let j := src+i
    let x := multiplyGatherFactors (low.getD (j%page) gf0) (high.getD (j/page) gf0)
    out := addWord out (dst+i) x.fin
  return out

private def addScalar (buf : Array FE2) (o : Wire.FastResult) : Array FE2 := Id.run do
  if o.coeff = 0 then return buf
  let a := (eqTable (o.ry.take 7)).read
  let b := (eqTable ((o.ry.drop 7).take 7)).read
  let d := (eqTable (o.ry.drop 14)).read
  let low := prepareGather page fun i => m2B (a i) (b (i/128))
  let high := prepareGather 128 fun j => m2B invOnePlusGFE2 (d j)
  let mut out := words buf low high trY streamBase 34875
  out := words out low high sigY sigBase 597
  for l in [:17] do
    out := words out low high (xsY+512*l+60) (xAddr 0 l) 449
  for l in [:4] do
    out := words out low high (ysY+512*l+60) (yAddr 2052 l) 449
    out := words out low high (mdY+l) (yAddr 2051 l) 1
  return out

-- Separate the low fourteen bits into two seven-bit equality tables.
-- Each output cell contracts 32 conjugates with only one field reduction.
private def addPlanes (buf : Array FE2) (r : Packed674.Compact.Result) : Array FE2 := Id.run do
  let ry := r.wire.ry
  let points := powerRows (ry.take 14).toArray
  let high := (eqTable (ry.drop 14)).read
  let planes := powerRows (Array.ofFn fun i : Fin 13 => high (32+i.val))
  let powers := powerRows #[m2B r.μ r.μ]
  let rows := Array.ofFn fun k : Fin 32 =>
    let point := (points.getD k.val #[]).toList
    let coeff := m2B (r.state.weights k)
      (m2B ((powers.getD k.val #[]).getD 0 0) (planeWeight (planes.getD k.val #[])))
    (coeff, (eqTable (point.take 7)).read, (eqTable (point.drop 7)).read)
  let left := prepareGather 4096 fun i =>
    let row := rows.getD (i%32) (0, fun _ => 0, fun _ => 0)
    row.2.1 (i/32)
  let right := prepareGather 4096 fun i =>
    let row := rows.getD (i%32) (0, fun _ => 0, fun _ => 0)
    m2B row.1 (row.2.2 (i/32))
  let mut out := buf
  for z in [:page] do
    let x := dotGFArr left right (32*(z%128)) (32*(z/128)) 32
    out := accumulate out (2*bitBase+z) x
  return out

-- Within the two moved runs, each tile uses the same low nine bits.
-- Express all 704 tiles with a single outer product before conjugation.
structure Moved where
  low : Array GatherFactor
  high : Array FE2

private def movedFactors (o : Wire.FastResult) : Moved :=
  let lo := eqKernelAFB (o.ry.take 9)
  let a := (eqTable ((o.ry.drop 9).take 6)).read
  let b := (eqTable (o.ry.drop 15)).read
  let low := prepareGather 1024 fun j =>
    let x := m2B invOnePlusGFE2 (lo.getD (j/2) 0)
    if j%2 == 0 then x else RowSpeed.shift x
  let high := Array.ofFn fun i : Fin 704 =>
    let j := if i.val < 544 then i.val else i.val+992
    if o.coeff = 0 then 0 else m2B (a j) (b (j/64))
  ⟨low,high⟩

-- The irregular residual occupies the final state, transcript, signature,
-- message and bit-plane tiles, plus any tile touched by the link.
def residual (r : Packed674.Compact.Result) (e : Extra) (buf : Array FE2) :
    Moved × Array (Array GatherFactor) := Id.run do
  let w := addExtra (addPlanes (addScalar buf r.wire) r) e
  let mut used := Array.replicate 2048 false
  for (a,_) in e.terms do
    used := used.setIfInBounds ((393216+a)/512) true
    used := used.setIfInBounds ((393217+a)/512) true
  for (i,_) in e.raw do
    used := used.setIfInBounds (i/1024) true
  let tiles := Array.ofFn fun i : Fin 2048 =>
    let j := i.val
    if (625 ≤ j && j < 750) || j ≥ 1856 || used.getD j false then
      prepareGather 1024 fun u => w.getD (1024*j+u) 0
    else #[]
  return (movedFactors r.wire,tiles)

end Packed674.Columns14.Internal.MBP

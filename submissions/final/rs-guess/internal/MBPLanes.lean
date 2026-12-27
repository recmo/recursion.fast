import SpeedProjection

namespace Packed674.Columns14.Internal.MBP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid Tables Placement
set_option autoImplicit false

@[inline] private def deposit (buf : Array FE2) (i : Nat) (a b : FE2) : Array FE2 :=
  let buf := buf.modify (2*i) (· + a)
  buf.modify (2*i+1) (· + b)

private def scatter (buf : Array FE2) (a b : FE2) : Placement.Read → Array FE2
  | .tap i => deposit buf i a b
  | .const _ => buf
  | .add l r => scatter (scatter buf a b l) a b r

-- Each non-state read uses a 32-way inner product. Scatter once after
-- contraction, sharing the endpoint rows across all 25 input lanes.
def addInputs (t : Ready) (buf : Array FE2) : Array FE2 := Id.run do
  let row := fun j => t.rows[j%32]'(by rw [t.size]; omega)
  let lows := prepareGather (2501*32) fun j =>
    let e := (row j).2.bottom
    m2B (e.digit (j/32)) (e.page (j/4096))
  let cols := prepareGather (50*32) fun j =>
    let (w,x) := row j
    m2B w (x.cols.1.read (j/32%2) (j/64))
  let mut out := buf
  for l in [:25] do
    for i in [:2501] do
      out := scatter out (dotGFArr lows cols (32*i) (64*l) 32)
        (dotGFArr lows cols (32*i) (64*l+32) 32) (readAt false (4096*l+i))
  return out

-- A state lane has five tiles. Within each tile the low nine word bits
-- are shared by every lane. The last word also receives the endpoint tail.
def stateFactors (t : Ready) (right : Array FE2) :
    Array GatherFactor × Array GatherFactor := Id.run do
  let row := fun j => t.rows[j%32]'(by rw [t.size]; omega)
  let ep := fun j => if j < 32 then (row j).2.bottom else (row j).2.top
  let lows := prepareGather (64*512) fun i =>
    let e := ep (i/512)
    m2B (e.digit (i%128)) (e.chunk (i/128%4))
  let a := prepareGather (150*128) fun i =>
    let (w,x) := row i
    let l := i/128
    let u := i/64%2
    if i%64 < 32 then
      if l < 125 then m2B w (x.cols.1.read u (l+25)) else 0
    else m2B (m2B w x.a) (x.cols.2.read u l)
  let mut b := Array.mkEmpty 2560
  for k in [:4] do
    for u in [:2] do
      let col := prepareGather 512 fun i => right.getD (1024*k+2*i+u) 0
      let low := Array.ofFn fun j : Fin 64 => dotGFArr lows col (512*j.val) 0 512
      for p in [:5] do
        for j in [:64] do
          let e := ep j
          let x := m2B (low.getD j 0) (e.block p)
          let y := if p == 4 then x + m2B e.tail (right.getD (1024*k+1022+u) 0) else x
          b := b.push (prepareGatherFactor y)
  return (a,b)

end Packed674.Columns14.Internal.MBP

import DynamicMatrix76Build

namespace Trial.Entry.DynamicMatrix.Child.Shape
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192

def path (p : List PE6) (o : Open4Q) (n : Nat) (word : Nat → Nat → Coeff)
    (link : Nat → Nat → Nat → Offset) : Asm Unit := do
  let base := eLane6 p o.i0
  let cap := eLane6 p o.ce + 5
  let _ ← repeatT n fun j => do
    let a := ansLane6 p (o.pd0+j)
    repeatT 4 fun l => digest (kc (a+l)) gateC (word j l)
  let _ ← repeatT o.t fun i => do
    let leaf := base+i*posStride4 o
    let first := leaf+5+o.row/8
    lift (assertEqK (kc leaf) (kOf o.row) gateC)
    let _ ← repeatT o.path4 fun j => do
      let k := first+j*21
      lift (assertEqK (kc k) (kOf 128) gateC)
      repeatT 4 fun l => route (kc (k-4+l)) gateC (k+1+l) (link i j l)
    repeatT 4 fun l => route (kc (first+21*o.path4-4+l)) gateC (cap+l) (link i o.path4 l)
  pure ()

theorem forN_eq {α : Type} {n : Nat} {f g : Nat → BM α} (h : ∀ i < n,f i = g i) :
    forN n f = forN n g := by
  unfold forN
  rw [List.map_congr_left (g := g) (fun i hi => h i (List.mem_range.mp hi))]

theorem bindEq {α β : Type} {x y : BM α} {f g : α → BM β} (hx : x = y) (hf : ∀ a, f a = g a) :
    (x >>= f) = (y >>= g) := by rw [hx,funext hf]

theorem path_ok (s : Pins) (p : List PE6) (o : Open4Q) (ds : Array Nat)
    (n : Nat) (word : Nat → Nat → Coeff) (link : Nat → Nat → Nat → Offset)
    (hn : ds.size = n)
    (hw : ∀ i < n,∀ l < 4,s.word (word i l) = kOf (ds[i]! >>> (64*l)))
    (hl : ∀ i < o.t,∀ j ≤ o.path4,∀ l < 4,
      s.addr (link i j l) = if j < o.path4 then 4*(((positions o ds)[i]! >>> (2*j))%4)
        else capChunkOffset4 ((positions o ds)[i]! >>> (2*o.path4))) :
    run s (path p o n word link) = Trial.route p o ds := by
  simp only [path,Trial.route,hn,run_bind,run_repeatT,run_lift,run_pure,run_digest,run_route]
  refine bindEq ?_ (fun _ => bindEq ?_ (fun _ => rfl))
  · apply forN_eq
    intro i hi
    apply forN_eq
    intro l hl'
    rw [hw i hi l hl']
  apply forN_eq
  intro i hi
  refine bindEq rfl (fun _ => bindEq ?_ ?_)
  · apply forN_eq
    intro j hj
    refine bindEq rfl (fun _ => ?_)
    apply forN_eq
    intro l hl'
    rw [hl i hi j hj.le l hl',ite_eq_left hj]
    rw [Nat.add_right_comm _ l]
  · intro _
    apply forN_eq
    intro l hl'
    rw [hl i hi o.path4 le_rfl l hl',ite_eq_right (Nat.lt_irrefl _)]
    rw [Nat.add_right_comm _ l]

end Trial.Entry.DynamicMatrix.Child.Shape

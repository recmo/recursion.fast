import ParentEvaluation

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Inner4Ary.Ty2
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] blocks TwinRuns.paired Packed674.Columns14.Internal.parentTerms

abbrev Terms := Array (Nat × FE2)
abbrev DigestState := FE2 × FE2 × Terms
abbrev GroupState := FE2 × FE2 × Terms × Nat × FE2

def digestStep (stmt : Digest) (ρ : FE2) (t : DigestState) (i : Nat) : DigestState :=
  let scale := t.2.1 * ρ
  let addr := 2*cell i 2501
  (t.1 + scale * FE2.ofK (digWordK stmt i),scale,
    (t.2.2.push (addr,scale)).push (addr+1,scale*FE2.ofK FK.x))

def coordStep (l : Link) (t : FE2 × Array FE2) (j : Nat) :=
  let u := l.point.getD j 0
  let w := if j < 15 then some (l.weights.getD j 0)
           else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
  let c := (1+u)*w.getD 1
  let d := match w with | some v => v+u | none => (1:FE2)
  (t.1*c,t.2.map (· * c) ++ t.2.map (· * d))

def groupStep (l : Link) (ρ : FE2) (t : GroupState) (b : Block) : GroupState :=
  let scale := t.2.1 * ρ
  let v := (List.range' b.offset b.width).foldl (coordStep l) (t.2.2.2.2,#[1])
  let terms := (List.range' 1 (b.addr.size-1)).foldl (fun (ts : Terms) m =>
    ts.push (b.addr[m]!,scale*v.2[m]!)) t.2.2.1
  (t.1 + scale * (l.groups.getD t.2.2.2.1 0 + v.2[0]!),scale,terms,t.2.2.2.1+1,v.1)

def groupStart (l : Link) (ρ : FE2) : GroupState :=
  let q := TwinRuns.paired l.point.tail
  let phi := q.1 + l.point.headD 0 * (q.1 + q.2)
  (ρ * (l.last + l.groups.foldl (· * ·) phi),ρ,#[],0,1)

def finishGroups (r : Packed674.Compact.Result) (stmt : Digest) (ρ : FE2) (t : GroupState) : Extra :=
  let d := (List.range 4).foldl (digestStep stmt ρ)
    (t.1,t.2.1,Packed674.Columns14.Internal.parentTerms r)
  ⟨d.1,t.2.2.1.push (accStart+88,ρ*t.2.2.2.2),d.2.2⟩

theorem reduce_eq (r : Packed674.Compact.Result) (stmt : Digest) (l : Link) (ρ : FE2) :
    Packed674.Columns14.Internal.reduce r stmt l ρ =
      finishGroups r stmt ρ (blocks.toList.foldl (groupStep l ρ) (groupStart l ρ)) := by
  simp only [Packed674.Columns14.Internal.reduce,Id.run,← Array.forIn_toList,
    Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind,
    Std.Legacy.Range.size,Nat.div_one,Nat.add_sub_cancel,Nat.add_sub_cancel_left,
    Nat.sub_zero,List.range_eq_range',finishGroups]
  rfl

end Packed674.Shared.PrivateGrid

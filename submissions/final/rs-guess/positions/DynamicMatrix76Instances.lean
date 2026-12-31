import DynamicMatrix76Shape

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

namespace Shape

structure Step where
  blk : Nat
  jf : Nat
  j : List Nat
  t : Nat
  tag : Tag
  ck : Nat
  ce : Nat

def Step.inst (s : Pins) (i : Step) : Inst :=
  ⟨i.blk,i.jf,i.j,i.t,read s i.tag,i.ck,i.ce⟩

def template (b jf : Nat) (j : List Nat) : Nat → Nat → Nat → List Tag → List Step
  | _,_,_,[] => []
  | t,k,e,r::rs => ⟨b,jf,j,t,r,k,e⟩ ::
      template b jf j (t+1) (k+(read blank r).w .K) (e+(read blank r).w .E) rs

def steps (nK nE : Nat) (bs : List Batch) : List Step :=
  let q := program blank nK nE bs
  (List.range bs.length).flatMap fun b =>
    let B := bs.getD b ([],[])
    (List.range (block blank B).size).flatMap fun jf =>
      template b jf (unflat B.1 jf) 0 (q.start .K b + (block blank B).tw .K * jf)
        (q.start .E b + (block blank B).tw .E * jf) B.2

variable (s : Pins)

theorem template_ok (b jf : Nat) (j : List Nat) (t k e : Nat) (rs : List Tag) :
    (template b jf j t k e rs).map (Step.inst s) =
      tplInsts b jf j t k e (rs.map (read s)) := by
  induction rs generalizing t k e with
  | nil => rfl
  | cons r rs ih =>
    simp only [template,List.map_cons,tplInsts,Step.inst,weight s,ih]

theorem start (nK nE : Nat) (bs : List Batch) (t : Ty) (b : Nat) :
    (program s nK nE bs).start t b = (program blank nK nE bs).start t b := by
  have size (B : Batch) : (block s B).size = (block blank B).size := rfl
  simp only [Program.start,program,← List.map_take,List.map_map,Function.comp_def,tw s,size]
  cases t <;> rfl

theorem batch (nK nE : Nat) (bs : List Batch) (b : Nat) :
    (program s nK nE bs).blk b = block s (bs.getD b ([],[])) := by
  simp only [program,Program.blk,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases bs[b]? <;> rfl

theorem steps_ok (nK nE : Nat) (bs : List Batch) :
    (steps nK nE bs).map (Step.inst s) = (program s nK nE bs).insts := by
  have len : (program s nK nE bs).blocks.length = bs.length := List.length_map (block s)
  have size (B : Batch) : (block s B).size = (block blank B).size := rfl
  simp only [steps,List.map_flatMap,template_ok,Program.insts,len,Program.blockInsts,
    batch s,start s,tw s,size]
  rfl

end Shape
end Trial.Entry.DynamicMatrix.Child

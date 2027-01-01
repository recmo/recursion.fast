import DynamicMatrix76View

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

namespace Shape
namespace Cached

def templateRev (b jf : Nat) (j : List Nat) : Nat → Nat → Nat → List Tag → List Step → List Step
  | _,_,_,[],acc => acc.reverse
  | t,k,e,r::rs,acc =>
      templateRev b jf j (t+1) (k+(read blank r).w .K) (e+(read blank r).w .E) rs
        (⟨b,jf,j,t,r,k,e⟩ :: acc)

theorem templateRev_eq (b jf : Nat) (j : List Nat) (t k e : Nat) (rs : List Tag) (acc : List Step) :
    templateRev b jf j t k e rs acc = acc.reverse ++ template b jf j t k e rs := by
  induction rs generalizing t k e acc with
  | nil => simp only [templateRev,template,List.append_nil]
  | cons r rs ih =>
    simp only [templateRev,ih,List.reverse_cons,List.append_assoc,List.singleton_append,template]

@[noinline] def many (B : Batch) (b k e ck ce : Nat) :=
  (List.range (block blank B).size).flatMap fun jf =>
    templateRev b jf (unflat B.1 jf) 0 (k+ck*jf) (e+ce*jf) B.2 []

@[noinline] def assembleSteps (f : K.FL) (bs : List Batch) : List Step :=
  (List.range bs.length).flatMap fun b =>
    let B := bs.getD b ([],[])
    many B b (f.stK.getD b 0) (f.stE.getD b 0) ((block blank B).tw .K) ((block blank B).tw .E)

theorem steps_eq (nK nE : Nat) (bs : List Batch) (ly : Lay) :
    assembleSteps (flOfLayG (program blank nK nE bs) ly) bs = steps nK nE bs := by
  rw [flOfLayG_eq,assembleSteps,steps]
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro b hb
  have fit : b ≤ (program blank nK nE bs).blocks.length := by
    simpa [program] using (List.mem_range.mp hb).le
  simp only [K.fl_stK _ _ _ fit,K.fl_stE _ _ _ fit,many,templateRev_eq,List.reverse_nil,List.nil_append]

def aux (f : K.FL) (ly : Lay) : List Ent :=
  (List.range ly.aux.length).flatMap fun k =>
    (List.range (2 ^ (ly.aux.getD k default).l)).flatMap fun j =>
      (List.range (ly.aux.getD k default).rows.length).flatMap fun r =>
        f.srcEnts (.aux k r) j

@[noinline] def auxLoop (f : K.FL) (k : Nat) (a : ABlk) : List Ent :=
  (List.range (2 ^ a.l)).flatMap fun j =>
    (List.range a.rows.length).flatMap fun r =>
      let x := f.slotR (f.bl.size+k) r j
      (a.rows.getD r default).ops.flatMap fun e =>
        tagE e.1 x (match e.2.1 with
          | .word base stride => [(base + stride*j,e.2.2)]
          | .cell addr => f.cellEnts addr.ty (addr.at [j]) e.2.2
          | .one => [(f.lay.one,e.2.2)])

def fastAux (f : K.FL) : List Ent :=
  (List.range f.lay.aux.length).flatMap fun k => auxLoop f k (f.lay.aux.getD k default)

theorem fastAux_eq (q : Program) (ly : Lay) :
    fastAux (flOfLayG q ly) = aux (flOfLayG q ly) ly := by
  rw [flOfLayG_eq]
  rfl

theorem aux_ok (q : Program) (ly : Lay) (ok : ly.Ok q) :
    aux (flOfLayG q ly) ly = auxEnts ly := by
  simp only [aux,flOfLayG_eq,rowEnts_eq q ly ok,srcEnts,auxEnts]

end Cached
end Shape
end Trial.Entry.DynamicMatrix.Child

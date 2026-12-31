import DynamicMatrix76KeyIndex

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

namespace Shape
namespace Cached

open Child76.Refine.PublicSlot

@[noinline] def terms (ly : View) (table : Table) (small : Bool) (ms : List Mark) :
    Option (List Symbolic.Raw) :=
  let get := fun y => table[y]?
  if ms.all (allowed get (move small)) then
    some (((ms.flatMap (substitute ly get (move small))).map Mark.normalize).map Mark.encode)
  else none

@[noinline] def extract (f : K.FL) (_ly : Lay) (small : Bool) (xs : List Step) :
    Option (List Symbolic.Raw) := do
  let v := cache f
  guard (xs.all (supported v))
  guard (slotCheck v)
  let ms := (xs.map (chunk v)).flatten ++ constants (fastAux f)
  terms v (index v allKeys) small ms

def compare (s : Symbolic.Inputs) (t : Template) (small : Bool)
    (nK nE : Nat) (bs : List Batch) (ly : Lay) : Bool :=
  let q := program blank nK nE bs
  Gsp.okBX ly q &&
    let f := flOfLayG q ly
    match extract f ly small (assembleSteps f bs) with
    | none => false
    | some es => Symbolic.cached t {s with terms := es}

theorem compare_ok (s : Symbolic.Inputs) (t : Template) (small : Bool)
    (nK nE : Nat) (bs : List Batch) (ly : Lay)
    (h : compare s t small nK nE bs ly = true) :
    checkedChunks s t small nK nE bs ly = true := by
  simp only [compare,Bool.and_eq_true] at h
  have ok : ly.Ok (program blank nK nE bs) := by
    have hh := h.1
    rw [Gsp.okBX_eq,Bool.and_eq_true] at hh
    exact hh.1
  have res := h.2
  simp only [steps_eq,extract,terms,cache_ok _ _ ok,slotCheck_eq,supported_ok,chunk_ok,
    constants_eq,fastAux_eq,aux_ok _ _ ok] at res
  simp only [checkedChunks,h.1,Bool.true_and,Child.valid,Child.plan,Child.sourceRows]
  rw [← allowed_eq,← substitute_eq]
  unfold find
  simp [guard] at res
  split_ifs at res <;> simp_all; tauto

end Cached
end Shape
end Trial.Entry.DynamicMatrix.Child

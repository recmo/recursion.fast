import DynamicMatrix76Child
import DynamicMatrix76Program
import DynamicMatrix76Raw

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.Node Lvm6.Node.Dep
open LeanVM.Parameters Packed674.Shared
open Packed674.Unified Packed674.Unified.Terminal
open Packed674.Unified.Cost
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- The two public linear-form families. The temporary slots do not have
-- to occupy private stack words. They are restored by evaluating the forms.
abbrev Forms := Nat → List (Nat × FK)
abbrev Slots := Std.HashMap Nat (Nat × Array FK)

def slots (ly : Lay) (pa pb : Array Nat) : Slots := Id.run do
  let cfg := Replay.cfg
  let mut forms : Slots := {}
  for (ps,slot,start,d,n) in [(pa,200,iopen+21,15,7),(pb,400,iopen+21+8+3*cfg.r,cfg.low,cfg.nf)] do
    for i in [0:ps.size] do
      let coeff := (coefficients ps[i]! d n).toArray
      for l in [0:2] do forms := forms.insert (ly.wordK (pbC+slot+2*i+l)) (geometry.laneAt start+l,coeff)
  return forms

def columns (ly : Lay) (a b : Array Nat) (move : Nat → Nat) : Forms :=
  let map := slots ly (positions Auth.first a) (positions Auth.second b)
  fun y =>
    match map[y]? with
    | none => [(move y,1)]
    | some (start,cs) =>
      (List.range cs.size).map fun i => (move (ly.wordK (start+2*i)),cs[i]!)

def distribute (f : Forms) (es : List EntT) : List EntT :=
  es.flatMap fun e => (f e.y).map fun u => {e with y := u.1,c := Symbolic.scale e.c u.2}

noncomputable def inverse (f : Forms) : Sparse.Inverse :=
  fun i => (f i).map fun u => (u.1,u.2.toBF64)

theorem distribute_ok (f : Forms) (es : List EntT) :
    formRows (distribute f es) = Sparse.pass (inverse f) (formRows es) := by
  funext i k
  induction es with
  | nil => simp [formRows,distribute,Sparse.pass,Sparse.expand]
  | cons e es ih =>
    simp only [formRows,distribute,Sparse.pass,Sparse.expand,List.flatMap_cons,
      List.filter_append,List.map_append,List.filter_map] at ih ⊢
    rw [ih]
    by_cases h : inOE k.val e.o ∧ e.x = i
    · simp [Function.comp_def,h,List.map_map,inverse,cE,Symbolic.scale_eq]
      intro _ _ _; exact Or.inl rfl
    · by_cases hx : e.x = i
      · have ho : ¬inOE k.val e.o := fun ho => h ⟨ho,hx⟩
        simp [Function.comp_def,ho]
      · simp [Function.comp_def,hx]

theorem distributed_wiring (q : Program) (ly : Lay) (ok : ly.Ok q)
    (f : Forms) (z : Sparse.Memory)
    (sat : ∀ i, Sparse.row (formRows (distribute f (generated q ly))) i z = 0) :
    WiringRelE q ly (words (Sparse.lift (inverse f) z)) := by
  apply wiring q ly ok
  simpa only [distribute_ok,Sparse.row_pass] using sat

end Trial.Entry.DynamicMatrix.Child

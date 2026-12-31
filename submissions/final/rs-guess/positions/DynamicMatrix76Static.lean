import DynamicMatrix76Decode
import DynamicMatrix76Cache

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def Labeled (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) : Prop :=
  Equivalent ((s.terms.map markOf).map (Mark.eval a b))
    (distribute (columns ly a b (move small)) (denseRows (child a b) ly))

theorem Labeled.dense {s : Inputs} {small : Bool} {ly : Lay} {a b : Array Nat}
    (h : Labeled s small a b ly) (ha : a.size = 7) (hb : b.size = 4)
    {t : Template} (ok : s.accepts t = true) : RepresentsDense s small a b ly := by
  unfold RepresentsDense
  rw [← from_raw _ ok]
  simp only [Mark.correct a b ha hb]
  exact h

theorem recover_archive (s : Inputs) (t : Template) (ok : cached t s = true)
    (small : Bool) (a b : Array Nat) (ly : {l : Lay // l.Ok (child a b)})
    (ha : a.size = 7) (hb : b.size = 4)
    (rep : Labeled s small a b ly.val) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  rw [cached_eq] at ok
  exact recover_dense s t ok small a b ly (rep.dense ha hb ok) z sat

end Trial.Entry.DynamicMatrix.Child

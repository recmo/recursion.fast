import DynamicMatrix76Compile
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

abbrev Ready (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat) :=
  {_ly : Shape.LayoutFor s t small // a.size = 7 ∧ b.size = 4}

def ready (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat) :
    Option (Ready s t small a b) :=
  if h : a.size = 7 ∧ b.size = 4 then
    (Shape.compile s t small).map fun ly => ⟨ly,h⟩
  else none

attribute [local irreducible] Shape.accepted Shape.compile

theorem Shape.Setup.ready_eq (u : Shape.Setup) (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4) :
    ready u.s u.t u.small a b = some ⟨u.ly,ha,hb⟩ := by
  rw [ready,dite_eq_left ⟨ha,hb⟩,u.compiled]
  rfl

theorem ready_wiring (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat)
    (ly : Ready s t small a b)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val.val
      (words (Sparse.lift (inverse (columns ly.val.val a b (move small)))
        (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  (Shape.verified s t small ly.val.val ly.val.property a b ly.property.1 ly.property.2 z sat).2

theorem Shape.Setup.checked_slots (u : Shape.Setup) :
    checked u.t = true ∧ Child76.Refine.SlotsOk u.ly.val := by
  have h := u.ly.property
  simp only [Shape.accepted,Shape.checkedChunks,Child.valid,cached,Bool.and_eq_true] at h
  exact ⟨h.2.2.1.1,Child76.Refine.slotCheck_ok _ h.2.1.1⟩

def Shape.Setup.template (u : Shape.Setup) : {t : Template // checked t = true} :=
  ⟨u.t,u.checked_slots.1⟩

end Trial.Entry.DynamicMatrix.Child

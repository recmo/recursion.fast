import DynamicMatrix76Chunk
import DynamicMatrix76Build

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192


namespace Shape

def checkedChunks (s : Inputs) (t : Template) (small : Bool)
    (nK nE : Nat) (bs : List Batch) (ly : Lay) :=
  Gsp.okBX ly (program blank nK nE bs) &&
  (steps nK nE bs).all (supported ly) &&
  Child.valid s t ly small ((steps nK nE bs).map (chunk ly))

theorem specialize (s : Inputs) (t : Template) (small : Bool)
    (nK nE : Nat) (m : Asm Unit) (ly : Lay)
    (ok : checkedChunks s t small nK nE (assemble nK nE m) ly = true)
    (a b : Array Nat) (ha : a.size = 7) (hb : b.size = 4)
    (code_eq : Lvm.VF.toProgramF nK nE (run (pins a b) m) = child a b)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    ly.Ok (child a b) ∧
    WiringRelE (child a b) ly (words (Sparse.lift (inverse (columns ly a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  rw [run_assemble] at code_eq
  simp only [checkedChunks,Gsp.okBX_eq,Bool.and_eq_true] at ok
  have good := layout (pins a b) ly nK nE (assemble nK nE m) ok.1.1.1
  have h := source nK nE (assemble nK nE m) ly ok.1.2 a b
  rw [code_eq] at good h
  exact ⟨good,recover_plan s t small a b ⟨ly,good⟩ _ ok.2 ha hb h z sat⟩

end Shape
end Trial.Entry.DynamicMatrix.Child

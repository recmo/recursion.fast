import DynamicMatrix76Expand
import DynamicMatrix76Input

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- The equality below is the remaining circuit-specific specialization
-- obligation. It concerns only the raw rows, before any sparse reduction.
def Represents (s : Inputs) (q : Program) (ly : Lay) (v : Values) (f : Forms) : Prop :=
  s.terms.map (Raw.apply v) = distribute f (generated q ly)

noncomputable def restored (s : Inputs) (v : Values) (z : Sparse.Memory) : Sparse.Memory :=
  Sparse.lift (inv v s.release) (Sparse.lift (inv v s.first)
    (Sparse.lift (inv v s.second) (z ∘ relocate)))

theorem recover (s : Inputs) (t : Template) (ok : s.accepts t = true)
    (a b : Array Nat) (q : Program) (ly : Lay) (valid : ly.Ok q)
    (f : Forms) (rep : Represents s q ly (values a b) f) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE q ly (words (Sparse.lift (inverse f) (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  simp only [Inputs.accepts,Bool.and_eq_true] at ok
  have res := recover_compared t ok.1.1 (raw s.terms) s.release s.first s.second ok.2 a b z sat
  obtain ⟨eq,products⟩ := res
  unfold Represents at rep
  rw [raw_ok (values a b) s.terms ok.1.2,rep] at eq
  exact ⟨distributed_wiring q ly valid f _ eq,products⟩

-- The move corresponds to the optional small-layout permutation of bit
-- and loop pages in the release generator.
def move (small : Bool) (y : Nat) :=
  if small = true ∧ 262144 ≤ y ∧ y < 786432 then y + 262144 else y

def RepresentsChild (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) :=
  Represents s (child a b) ly (values a b) (columns ly a b (move small))

theorem recover_child (s : Inputs) (t : Template) (ok : s.accepts t = true)
    (small : Bool) (a b : Array Nat) (ly : {l : Lay // l.Ok (child a b)})
    (rep : RepresentsChild s small a b ly.val) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  recover s t ok a b (child a b) ly.val ly.property (columns ly.val a b (move small)) rep z sat

end Trial.Entry.DynamicMatrix.Child

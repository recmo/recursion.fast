import Projection76

namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def linkValue (z : Idx → E2) (r : Result) :=
  ((linkTerms r.link r.rho).toList.map fun t =>
    t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum

def physicalValue (z : Idx → E2) (r : Result) :=
  (spans.map (spanValue z r.core.wire.ry)).sum +
    (∑ i ∈ range 16384, (∑ k : Fin 32, (planeFactor r k i).toE2) *
        ofK2 (Bridge.unpack z (planeStart+i))) + linkValue z r

theorem stack_append (z : Idx → E2) (xs ys : List Bridge.Term) :
    stackValue z (Bridge.placed (xs ++ ys)) =
      stackValue z (Bridge.placed xs) + stackValue z (Bridge.placed ys) := by
  rw [Bridge.stack_eq,Bridge.stack_eq,Bridge.stack_eq,List.map_append,List.sum_append]

theorem stack_physical (z : Idx → E2) (r : Result) :
    stackValue z (Bridge.placed (physicalTerms r)) = physicalValue z r := by
  rw [physicalTerms,stack_append,stack_append,stack_typed,stack_planes,Bridge.stack_eq]
  rfl

-- The old degree-three loss bound applies to the single combined weight.
-- No separate batching losses are introduced for the component lists.
theorem batch (T : Tup E2 4) (r : Result) (target : E2) (v : ByteArray) (lambda : E2)
    (safe : (fun _ => lambda) ∉ mixLoss T (Bridge.placed (physicalTerms r)) target v)
    (h : firstBatch target v lambda =
      frontWeight (Bridge.placed (physicalTerms r)) lambda T) :
    target = physicalValue (Packed674.Machine.stackPacked T) r := by
  rw [← stack_physical,Bridge.stack_eq]
  exact Bridge.batch_sound T (physicalTerms r) target v lambda safe h

end
end Trial.Entry.Capture

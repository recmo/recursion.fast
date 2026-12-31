import ReaderLog76
import Decoded76
import Sponge76Decode

namespace Trial.Entry.Public
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Capture
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def decoded (z : Idx → E2) (r : Result) :=
  (∑ k : Fin 32, Sponge.partDecoded z r k) +
  (invOnePlusG * (spans.map (unscaled z r.core.wire.ry)).sum +
    (∑ i ∈ range 16384, (∑ k : Fin 32, (planeFactor r k i).toE2) *
        ofK2 (Bridge.unpack z (planeStart+i))) + linkValue z r)

theorem stack_decoded (z : Idx → E2) (r : Result) (sizes : shape r) :
    stackValue z (Bridge.placed (allTerms r)) = decoded z r := by
  rw [decoded,stack_all,Sponge.stack_sponge,physicalValue,← stack_typed,scalar_eq]
  rw [← Fin.sum_univ_eq_sum_range (fun k => Sponge.partValue z ((Sponge.endpoints r).read k)) 32]
  exact congrArg (· + _) (sum_congr rfl fun k _ => Sponge.partDecoded_eq z r k sizes.1 sizes.2.1)

-- All four components share the same initial batch and loss event.
theorem settle (T : Tup E2 4) (r : Result) (target : E2) (v : ByteArray) (lambda : E2)
    (sizes : shape r)
    (safe : (fun _ => lambda) ∉ mixLoss T (Bridge.placed (allTerms r)) target v)
    (h : firstBatch target v lambda = frontWeight (Bridge.placed (allTerms r)) lambda T) :
    target = decoded (Packed674.Machine.stackPacked T) r := by
  rw [← stack_decoded _ _ sizes,Bridge.stack_eq]
  exact Bridge.batch_sound T (allTerms r) target v lambda safe h

end
end Trial.Entry.Public

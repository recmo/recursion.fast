import PackedBEEPFrontWeight

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Wire

theorem extract_high (p : Array FE2) (hp : 128 ≤ p.size) (j : Nat) (hj : j < 128) :
    highE (p.extract 0 128) j = highE p j := by
  rw [highE,highE,getElem!_pos _ _ (by rw [Array.size_extract]; omega),
    Array.getElem_extract,getElem!_pos p j (by omega)]
  simp only [Nat.zero_add]

namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution}

theorem Run.front (run : e.Run L c target initial eq) {dot : Dot7} {cl : FClaim}
    (ok : DotAgrees dot cl) (mle : Ring.Claim.Mle 21 cl.dec)
    (test : (projectWith dot eq == eq.required) = true) :
    projected e.first.block (frontWeight (frontWord cl) eq.lambda.toE2)
      (baseView e.middle.block e.last e.poly) = eq.required.toE2 := by
  have hp : 128 ≤ e.poly.size := by unfold poly; rw [run.last.size]; decide
  have size : 128 ≤ eq.poly.size := by rw [run.low,Array.size_extract]; omega
  have len : eq.alphas.toList.length = 12 := by rw [run.all_alphas]; simp [Block.alphas]
  have result := project_spec dot cl ok mle eq len size
  rw [eq_of_beq test,run.all_alphas,run.low] at result
  rw [result,projected_expand]
  rw [frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [lane_view,extract_high _ hp _ hi]

end Execution
end
end Packed674.BEEP

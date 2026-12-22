import PackedBEEPFrontDot

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine

def sumFour (f : Nat → FE2) (r scale : FE2) : FE2 := Id.run do
  let mut total : FE2 := 0
  let mut power : FE2 := 1
  for k in [:4] do
    total := total + power * f k
    power := power * r
  return total * scale

theorem sumFour_eq (f : Nat → FE2) (r scale : FE2) :
    (sumFour f r scale).toE2 = ∑ k : Fin 4, r.toE2 ^ k.val * (scale.toE2 * (f k.val).toE2) := by
  simp only [sumFour,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Fin.sum_univ_four]
  change ((0+1*f 0+1*r*f 1+1*r*r*f 2+1*r*r*r*f 3)*scale).toE2 =
    r.toE2^0*(scale.toE2*(f 0).toE2)+r.toE2^1*(scale.toE2*(f 1).toE2)+
    r.toE2^2*(scale.toE2*(f 2).toE2)+r.toE2^3*(scale.toE2*(f 3).toE2)
  simp only [FE2.toE2_add,FE2.fe2_mul_eq,FE2.toE2_zero,FE2.toE2_one]
  ring

theorem project_spec (dot : Dot7) (cl : FClaim) (ok : DotAgrees dot cl)
    (h : Ring.Claim.Mle 21 cl.dec) (eq : Equation)
    (len : eq.alphas.toList.length = 12) (size : 128 ≤ eq.poly.size) :
    (projectWith dot eq).toE2 =
      ∑ i : Idx, (∑ k : Fin 4, eq.lambda.toE2 ^ k.val * column (frontWord cl) i k) *
        (kernel eq.alphas.toList i.val * highE eq.poly (i.val/4096)) := by
  have formula : projectWith dot eq =
      sumFour (frontComponent dot eq.alphas.toList eq.poly) eq.lambda dualCoordinates.2.2 := rfl
  rw [formula,sumFour_eq]
  simp_rw [component_at dot cl ok h _ len _ size,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  simp only [mul_assoc]

end
end Packed674.BEEP

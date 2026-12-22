import PackedBEEPGrid

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open Lvm6.Subfield32.Whir
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem atom_gap (z : E2) (k i r : Nat) (hr : r < 2^k) :
    atom z (2^k*i+r) = atom z r * atom z (2^k*i) := by
  have split : novel (2^k*i+r) = novel r * novel (2^k*i) := by
    unfold novel
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have h := Nat.testBit_two_pow_mul_add i (by positivity : 0 < 2^k) j
    rw [Nat.add_zero] at h
    rw [Nat.testBit_two_pow_mul_add _ hr,h]
    by_cases hj : j < k
    · simp [hj]
    · have hlt : r < 2^j := hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [hj,Nat.testBit_lt_two_pow hlt]
  rw [atom,split,Polynomial.map_mul,eval_mul]
  rfl

def laneScale (z : E2) (p : Nat) (ws : List FE2) :=
  ∏ i ∈ range ws.length, (1 + (ws.getD i 0).toE2 + (ws.getD i 0).toE2 * factorVal z (p+i))

theorem laneScale_cons (z : E2) (p : Nat) (u : FE2) (ws : List FE2) :
    laneScale z p (u::ws) = (1 + u.toE2 + u.toE2 * factorVal z p) * laneScale z (p+1) ws := by
  rw [laneScale,List.length_cons,prod_range_succ',laneScale,mul_comm]
  simp only [List.getD_cons_zero,List.getD_cons_succ,Nat.add_zero]
  refine congrArg (fun t => _ * t) (prod_congr rfl fun i _ => ?_)
  rw [show p+(i+1) = p+1+i by omega]

theorem lane_pair (z : E2) (p : Nat) (hp : p < 64) (u : FE2) (ws : List FE2) (m i : Nat) :
    atom z (2^p*(2*i)) * laneProduct (u::ws) (laneBits (m+1) (2*i)) +
    atom z (2^p*(2*i+1)) * laneProduct (u::ws) (laneBits (m+1) (2*i+1)) =
    (1+u.toE2+u.toE2*factorVal z p) * (atom z (2^(p+1)*i) * laneProduct ws (laneBits m i)) := by
  have f : atom z (2^p) = factorVal z p := by
    simpa only [Nat.add_zero,atom_zero,one_mul] using atom_add z hp (by positivity : 0 < 2^p)
  have bits (a : Nat) : laneBits (m+1) a =
      Fin.cons (decide (a%2 = 1)) (laneBits m (a/2)) := rfl
  have hp2 : 2^p < 2^(p+1) := by
    rw [pow_succ]
    have : 0 < 2^p := by positivity
    omega
  rw [show 2^p*(2*i+1) = 2^(p+1)*i+2^p by rw [pow_succ]; ring,
    show 2^p*(2*i) = 2^(p+1)*i by rw [pow_succ]; ring,
    atom_gap _ _ _ _ hp2,f,
    lane_product_cons,lane_product_cons,bits (2*i),bits (2*i+1),
    show 2*i%2 = 0 by omega,show (2*i+1)%2 = 1 by omega,
    show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega]
  simp [CharTwo.sub_eq_add]
  ring

theorem lane_dot (z : E2) (p m : Nat) (hp : p+m ≤ 64) (ws : List FE2) (len : ws.length = m) :
    (∑ i ∈ range (2^m), atom z (2^p*i) * laneProduct ws (laneBits m i)) = laneScale z p ws := by
  induction m generalizing p ws with
  | zero => simp [laneScale,atom_zero,laneProduct,List.length_eq_zero_iff.mp len]
  | succ m ih =>
    cases ws with
    | nil => simp at len
    | cons u ws =>
      rw [pow_succ,E2V.sum_range_mulK,laneScale_cons,← ih (p+1) (by omega) ws (by simpa using len),mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
      exact lane_pair z p (by omega) u ws m i

end
end Packed674.BEEP

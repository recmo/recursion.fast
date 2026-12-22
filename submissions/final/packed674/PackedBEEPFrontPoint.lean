import PackedBEEPFrontAddress

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem project_point (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec)
    (ws : List FE2) (len : ws.length = 12) (j : Nat) (hj : j < 128) (k : Fin 4) :
    dualCoordinates.2.2.toE2 * (twists k).symm
      (cl.f ((projectedPoint ws j).map (twist k.val))).toE2 =
    ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val * (if i.val/4096 = j then 1 else 0) := by
  rw [front_mle cl h _ (by rw [List.length_map,point_length ws len]),map_sum,mul_sum,address_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [column,sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul,kernel_twist,RingEquiv.symm_apply_apply,mul_left_comm,
    address_kernel ws len j hj i u,← mul_assoc,← mul_assoc]

def frontArgs (ws : List FE2) := dualCoordinates.1 :: dualCoordinates.2.1 :: ws.drop 6

theorem point_map (ws : List FE2) (j : Nat) (k : Fin 4) :
    (frontArgs ws).map (twist k.val) ++ cubePtF 7 j ++ (ws.take 6).map (twist k.val) =
      (projectedPoint ws j).map (twist k.val) := by
  rw [projectedPoint,List.map_append,List.map_append,cube_twist]
  rfl

end
end Packed674.BEEP

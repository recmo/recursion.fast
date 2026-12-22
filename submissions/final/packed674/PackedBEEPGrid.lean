import PackedBEEPWeights

-- Grid interpolation and vanishing high coefficients, adapted from #901.
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem high_message_split {k n : Nat} (hk : k < 64) (hn : n ≤ 2^k)
    (a : Nat → E2) :
    Basis.message (2^k+n) a =
      Basis.message (2^k) a + Basis.message n (fun j => a (2^k+j)) *
        (normVanishing k).map (algebraMap K E2) := by
  unfold Basis.message
  rw [sum_range_add,sum_mul]
  refine congrArg₂ (· + ·) rfl ?_
  refine sum_congr rfl fun i hi => ?_
  rw [Lvm6.Subfield32.X.novel_two_pow_add hk ((mem_range.mp hi).trans_le hn),
    Polynomial.map_mul,mul_assoc]
theorem message_grid_value (n : Nat) (hn : n ≤ 64) (v : Nat → E2) (i : Nat) :
    Lvm.Nb.encN Lvm6.Subfield32.point (fun j : Fin (2^n) => v j.val) i =
      (message (2^n) v).eval (algebraMap K E2 (Lvm6.Subfield32.point i)) := by
  rw [Lvm.Nb.encN,message,← Fin.sum_univ_eq_sum_range
    (fun j => C (v j) * (novel j).map (algebraMap K E2)) (2^n),eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val < 2^64 := j.isLt.trans_le (Nat.pow_le_pow_right (by decide) hn)
  rw [Lvm6.Subfield32.X.novelX_ptK hj,eval_mul,eval_C,eval_map,eval₂_at_apply]

theorem inverse_message_tail (n : Nat) (hn : n ≤ 16) (v : Nat → E2) (T : E2[X])
    (zero : ∀ i < 2^n, (T - message (2^n) v).eval
      (algebraMap K E2 (Lvm6.Subfield32.point i)) = 0)
    (j : Nat) (hj : j < 2^n) :
    coeffsAt Lvm6.Subfield32.point 16 n 0
      (fun i => T.eval (algebraMap K E2 (Lvm6.Subfield32.point i))) j = v j := by
  let c : Fin (2^n) → E2 := fun j => v j.val
  let y := fun i => T.eval (algebraMap K E2 (Lvm6.Subfield32.point i))
  have hc : ∀ i < 2^n, Lvm.Nb.encN Lvm6.Subfield32.point c i = y i := by
    intro i hi
    have e := zero i hi
    rw [eval_sub,sub_eq_zero] at e
    exact (message_grid_value n (by omega) v i).trans e.symm
  exact congrFun (Lvm.Nb.coeffs_unique Lvm6.Subfield32.point_xor
    (Lvm6.Subfield32.point_injOn_N (by decide : 16 ≤ 64)) hn y c hc) ⟨j,hj⟩

theorem high_zero (n : Nat) (hn : n ≤ 16) (hs : 4 ≤ 2^n) (v : Nat → E2)
    (i : Nat) (hi : i < 2^n) :
    (message (2^n+4) v - message (2^n) v).eval (algebraMap K E2 (Lvm6.Subfield32.point i)) = 0 := by
  have vanish : vanishingAt n (Lvm6.Subfield32.point i) = 0 :=
    (vanishingAt_eq_zero_iff _ _).mpr (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  rw [high_message_split (by omega) hs,add_sub_cancel_left,eval_mul,eval_map,eval₂_at_apply,
    eval_normVanishing,normVanishingAt,vanish,zero_mul,map_zero,mul_zero]

theorem lane_inverse (n : Nat) (hn : n ≤ 16) (hs : 4 ≤ 2^n)
    (v : Nat → E2) (w : (Fin 4 → Bool) → E2) (r j : Nat) (hj : j < 2^n) :
    laneCoefficient 4 n r j (fun x => w x • message (2^n+4) v) =
      w (laneBits 4 r) * v j := by
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,eval_mul,eval_C]
  rw [inverse_scale,inverse_message_tail n hn _ _ (high_zero n hn hs v) j hj]

theorem recode_lane (n : Nat) (hn : n ≤ 16) (hs : 4 ≤ 2^n) (v : Nat → E2)
    (w : (Fin 4 → Bool) → E2) :
    lowRecode 4 n (2^(4+n)) (fun x => w x • message (2^n+4) v) =
      message (2^(4+n)) (fun i => w (laneBits 4 (i%16)) * v (i/16)) := by
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [pow_add,show (2:Nat)^4=16 by decide] at h
  exact congrArg (fun t => C t * (novel i).map (algebraMap K E2))
    (lane_inverse n hn hs v w (i%16) (i/16) (by omega))

theorem lane_exact (n : Nat) (hn : n ≤ 16) (v : Nat → E2)
    (w : (Fin 4 → Bool) → E2) (r j : Nat) (hj : j < 2^n) :
    laneCoefficient 4 n r j (fun x => w x • message (2^n) v) =
      w (laneBits 4 r) * v j := by
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,smul_eq_C_mul,eval_mul,eval_C]
  rw [inverse_scale,inverse_message_tail n hn v (message (2^n) v) (by simp) j hj]

theorem recode_exact (n : Nat) (hn : n ≤ 16) (v : Nat → E2) (w : (Fin 4 → Bool) → E2) :
    lowRecode 4 n (2^(4+n)) (fun x => w x • message (2^n) v) =
      message (2^(4+n)) (fun i => w (laneBits 4 (i%16)) * v (i/16)) := by
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [pow_add,show (2:Nat)^4=16 by decide] at h
  exact congrArg (fun t => C t * (novel i).map (algebraMap K E2))
    (lane_exact n hn v w (i%16) (i/16) (by omega))

end
end Packed674.BEEP

import PackedBEEPMix
import PackedExtStack

-- Normalized coefficient linearity and low recoding, adapted from #901 BalancedProof4.
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis
open Lvm.Nb (coeffsAt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def laneBits : (m : Nat) → Nat → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m+1, r => Fin.cons (decide (r%2 = 1)) (laneBits m (r/2))

theorem lane_number (m r : Nat) (hr : r < 2^m) : bitsToNat (laneBits m r) = r := by
  induction m generalizing r with
  | zero => simp [bitsToNat]; omega
  | succ m ih =>
    rw [pow_succ] at hr
    rw [laneBits,Sound.bitsToNat_cons,ih _ (by omega)]
    by_cases h : r%2 = 1 <;> simp [h] <;> omega

theorem lane_eq (r : Fin 16) : PackedTable.laneIndex.symm r = laneBits 4 r.val := by
  apply PackedTable.laneIndex.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [PackedTable.laneIndex,bitsEquiv_val,lane_number _ _ r.isLt]

theorem inverse_add (n s : Nat) (u v : Nat → E2) (j : Nat) :
    coeffsAt Lvm6.Subfield32.point 16 n s (fun i => u i + v i) j =
      coeffsAt Lvm6.Subfield32.point 16 n s u j +
      coeffsAt Lvm6.Subfield32.point 16 n s v j := by
  induction n generalizing s u v j with
  | zero => rfl
  | succ n ih =>
    simp only [coeffsAt]
    split <;> simp only [ih] <;> ring

theorem inverse_scale (n s : Nat) (a : E2) (u : Nat → E2) (j : Nat) :
    coeffsAt Lvm6.Subfield32.point 16 n s (fun i => a * u i) j =
      a * coeffsAt Lvm6.Subfield32.point 16 n s u j := by
  induction n generalizing s u j with
  | zero => rfl
  | succ n ih =>
    simp only [coeffsAt]
    split <;> simp only [ih] <;> ring

theorem inverse_component (l : Fin 3) (k n s : Nat) (u : Nat → E2) (j : Nat) :
    Samples.project l k (coeffsAt Lvm6.Subfield32.point 16 n s u j) =
      coeffsAt Lvm6.Subfield32.point 16 n s (fun i => Samples.project l k (u i)) j := by
  induction n generalizing s u j with
  | zero => rfl
  | succ n ih =>
    have scale (x : K) (y : E2) :
        Samples.project l k (algebraMap K E2 x * y) = x * Samples.project l k y := by
      rw [mul_comm,Samples.project_linear,mul_comm]
    simp only [coeffsAt]
    split <;> simp only [map_sub,scale,ih]; rfl

def laneCoefficient (m n r j : Nat) : Tup E2 m →ₗ[E2] E2 where
  toFun P := coeffsAt Lvm6.Subfield32.point 16 n 0
    (fun i => (P (laneBits m r)).eval (algebraMap K E2 (Lvm6.Subfield32.point i))) j
  map_add' P Q := by
    simp only [Pi.add_apply,eval_add]
    exact inverse_add n 0 _ _ j
  map_smul' a P := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_C_mul,eval_mul,eval_C,smul_eq_mul]
    exact inverse_scale n 0 a _ j

def lowRecode (m n count : Nat) : Tup E2 m →ₗ[E2] E2[X] where
  toFun P := message count (fun j => laneCoefficient m n (j%16) (j/16) P)
  map_add' P Q := by
    simp only [message,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a P := by
    simp only [message,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_C_mul,
      map_mul,Finset.mul_sum,mul_assoc]

theorem grid_lane (l : Fin 3) (T : Tup E2 4) (k j : Nat) :
    gridValue l (decoded l T) k j =
      Samples.project l k (laneCoefficient 4 (bits l) (Recovery.slot k).val j T) := by
  simp only [gridValue,decoded,Recovery.component,Layer.lanesPoly,lane_eq,
    Solver.component_eval (algebraMap K E2) (Samples.project l k) (Samples.project_linear l k),
    laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,inverse_component]

theorem interleaved_eq (l : Fin 3) (T : Tup E2 4) (i : Nat) :
    interleaved l T i = laneCoefficient 4 (bits l) (i%16) (i/16) T := by
  unfold interleaved
  rw [grid_lane,grid_lane]
  simp only [Recovery.slot,Samples.project,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  simp [show (2*(i%16)+1)/2%16 = i%16 by omega]

theorem recode_eq (l : Fin 3) (T : Tup E2 4) (count : Nat) :
    lowRecode 4 (bits l) count T = message count (interleaved l T) := by
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,funext (interleaved_eq l T)]

end
end Packed674.BEEP

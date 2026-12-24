import PackedBEEPCascade
import PackedTensor
import PackedDot

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def kernel (ws : List FE2) (i : Nat) := laneProduct ws (laneBits ws.length i)

theorem kernel_empty (i : Nat) : kernel [] i = 1 := by simp [kernel,laneProduct]

theorem kernel_cons (x : FE2) (xs : List FE2) (i : Nat) :
    kernel (x::xs) i = (if i%2 = 1 then x.toE2 else 1 - x.toE2) * kernel xs (i/2) := by
  simp only [kernel,List.length_cons,lane_product_cons,laneBits,Fin.cons_zero,Fin.tail_cons,
    decide_eq_true_eq]

theorem kernel_append (xs ys : List FE2) (i : Nat) :
    kernel (xs++ys) i = kernel xs i * kernel ys (i/2^xs.length) := by
  induction xs generalizing i with
  | nil => simp [kernel_empty]
  | cons x xs ih =>
    rw [List.cons_append,kernel_cons,kernel_cons,ih,List.length_cons,pow_succ',
      Nat.div_div_eq_div_mul,mul_assoc]

theorem kernel_mod (xs : List FE2) (i : Nat) : kernel xs (i%2^xs.length) = kernel xs i := by
  induction xs generalizing i with
  | nil => simp [kernel_empty]
  | cons x xs ih =>
    rw [kernel_cons,kernel_cons,List.length_cons,pow_succ',Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_mod,ih]

theorem kernel_congr (xs : List FE2) {i j : Nat} (h : i%2^xs.length = j%2^xs.length) :
    kernel xs i = kernel xs j := by
  rw [← kernel_mod xs i,h,kernel_mod]

theorem lane_bit_test (n i : Nat) (j : Fin n) : laneBits n i j = i.testBit j.val := by
  induction n generalizing i with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp [laneBits,Nat.testBit_zero]
    | succ j => rw [laneBits,Fin.cons_succ,ih,Fin.val_succ,Nat.testBit_succ]

end
end Packed674.BEEP

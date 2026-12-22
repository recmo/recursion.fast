import PackedBEEPOverflow

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters Polynomial Lvm6.Balanced
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

theorem split_at (z : FE2) (bits : Nat) (lo : Nat → E2) (tail : Array FE2)
    (small : 4 ≤ 2^bits) (large : bits < 16) (a : Nat → E2)
    (low : ∀ i < 2^bits, a i = lo i)
    (high : ∀ i < 4, a (2^bits+i) = tail[i]!.toE2) :
    (Basis.message (2^bits+4) a).eval z.toE2 =
      (Basis.message (2^bits) lo).eval z.toE2 + (overflow (factors z) bits tail).toE2 := by
  rw [overflow_spec _ _ large,message_at,message_at,message_at,Finset.sum_range_add,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
  · rw [low i (Finset.mem_range.mp hi)]
  · have h := Finset.mem_range.mp hi
    rw [high i h,atom_add _ (by omega) (by omega)]
    ring

end Packed674.BEEP

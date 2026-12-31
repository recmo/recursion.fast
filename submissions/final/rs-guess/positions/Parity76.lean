import SpeedLanes4

namespace Trial.Parity
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Finset
open Packed674.Unified.Terminal.Grid
set_option autoImplicit false
set_option maxHeartbeats 900000

-- A 25-lane segment has 13 rows of the starting parity and 12 of
-- the other parity, including when off is odd.
theorem split25 (f : Nat → FE2) :
    ∑ i ∈ range 25, f i =
      (∑ i ∈ range 13, f (2*i)) + ∑ i ∈ range 12, f (2*i+1) := by
  have pair (n : Nat) : ∑ i ∈ range (2*n), f i =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
      ac_rfl
  rw [show 25 = 2*12+1 by decide, sum_range_succ, pair, show 13 = 12+1 by decide,
      sum_range_succ (fun i => f (2*i)) 12]
  ac_rfl

-- The two prepared weight arrays can be shared across all six segments.
def columns (w : Nat → FE2) (tile : Nat → Nat → FE2)
    (coef : Nat → FE2) (off p n : Nat) : FE2 :=
  let weights := prepareGather n (fun i => w (2*i+p))
  ∑ j ∈ range 3, coef j * dotGFArr weights
    (prepareGather n (fun i => tile (off+(2*i+p)) j)) 0 0 n

theorem columns_eq (w : Nat → FE2) (tile : Nat → Nat → FE2)
    (coef : Nat → FE2) (off p n : Nat) :
    columns w tile coef off p n =
    ∑ i ∈ range n, w (2*i+p) * ∑ j ∈ range 3, coef j * tile (off+(2*i+p)) j := by
  unfold columns
  simp only [gather_sum n n _ _ 0 0 n (by omega) (by omega),zero_add,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem segment_eq (w : Nat → FE2) (tile coef : Nat → Nat → FE2) (off : Nat) :
    columns w tile (coef (off%2)) off 0 13 +
    columns w tile (coef ((off+1)%2)) off 1 12 =
    ∑ i ∈ range 25, w i * ∑ j ∈ range 3, coef ((off+i)%2) j * tile (off+i) j := by
  rw [columns_eq,columns_eq,split25]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    rw [Nat.add_zero,show (off+2*i)%2 = off%2 by omega]
  · apply sum_congr rfl
    intro i _
    rw [show (off+(2*i+1))%2 = (off+1)%2 by omega]

end Trial.Parity

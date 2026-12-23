import PackedDrawMass

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Layer Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 370000
set_option exponentiation.threshold 2048

def allowance : Layer → Nat | .first => 139937+658+20 | .middle => 11748+49+20 | .last => 1089+21+20

def total (l : Layer) (m : Nat) :=
  (m*l.bucket)^4 * l.threshold * 256^4 * capacity l m l.extra 4

theorem total_limit (l : Layer) :
    total l (allowance l) * 2^139 ≤ 512 * 2^256 * (2^256)^l.extra := by cases l <;> decide

theorem total_mono (l : Layer) {m n : Nat} (h : m ≤ n) : total l m ≤ total l n := by
  have cap (j k : Nat) : capacity l m j k ≤ capacity l n j k := by
    induction j generalizing k with
    | zero => exact le_rfl
    | succ j ih =>
      rw [capacity,capacity]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _)) (ih _)
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) 4))) (cap _ _)

theorem draw_mass (l : Layer) (S : Finset Nat) :
    (∑ a : Digest, (draw l (inside S) a).risk) * (2^256)^l.extra ≤ (total l S.card : ℝ≥0) := by
  rw [sum_mul]
  let C : ℝ≥0 := capacity l S.card l.extra 4
  apply le_trans (b := ((l.firstBlock S).card : ℝ≥0)*C)
  · apply supported_sum
    intro a
    unfold draw
    dsimp only
    split
    next paid =>
      apply (more_mass l S l.extra a (l.positions (firstBytes a) 4)).trans
      split
      next h =>
        have r : min 4 l.draws = 4 := by cases l <;> decide
        have h₄ := position_mem h
        rw [r] at h₄
        have ha : a ∈ l.firstBlock S := mem_filter.mpr ⟨mem_univ _,paid,h₄⟩
        rw [ite_eq_left ha]
        simp [positions,C]
      next => exact zero_le
    next => simp [risk]
  · rw [total,Nat.cast_mul]
    exact mul_le_mul_left (by exact_mod_cast first_card l S :
      ((l.firstBlock S).card : ℝ≥0) ≤ ((S.card*l.bucket)^4*l.threshold*256^4 : Nat)) C

theorem draw_price (l : Layer) (S : Finset Nat) (size : S.card ≤ allowance l) :
    ∑ a : Digest, (draw l (inside S) a).risk ≤ (512 : ℝ≥0) / 2^139 * 2^256 := by
  have bd := (Nat.mul_le_mul_right (2^139) (total_mono l size)).trans (total_limit l)
  have lim : (total l S.card : ℝ≥0) * 2^139 ≤ 512 * 2^256 * (2^256)^l.extra := by exact_mod_cast bd
  have mass := draw_mass l S
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256)^l.extra by positivity)
  apply mass.trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact lim

theorem draw_cost {L : Log} {q : ByteArray} (hq : Quiet L q) (l : Layer) (S : Finset Nat)
    (size : S.card ≤ allowance l) : Issued L q (fun a => (draw l (inside S) a).risk) := by
  apply Issued.bounded hq
  apply (draw_price l S size).trans
  apply mul_le_mul_left
  unfold ε4_nn
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [epsIBNum4_120]

end
end Packed674.Machine.Future

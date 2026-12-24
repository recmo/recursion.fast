import RSGuess

namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Pair score in natural logarithms. -/
def pairs (v : ℝ) (i : Nat) :=
  if 3 ≤ i then v + bonus i else if 2 ≤ i then v else 0

theorem pairs_mono {v : ℝ} (hv : 0 ≤ v) : Monotone (pairs v) := by
  apply monotone_nat_of_le_succ
  intro i
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold pairs bonus
  split_ifs <;> first | omega | linarith

/-- The grid's constant tail overcounts exactly one bit at occupancy three. -/
theorem correct_three {t : Nat} (ht : 3 ≤ t) (p v : ℝ) :
    binMean t p (numericScore 0 (v + 5/2*Real.log 2) v True) =
    binMean t p (pairs v) + binMass t p 3 * Real.log 2 := by
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have he (i : Nat) : numericScore 0 (v + 5/2*Real.log 2) v True i =
      pairs v i + (if i = 3 then Real.log 2 else 0) := by
    have le : v ≤ v + 5/2*Real.log 2 := by linarith
    simp only [numericScore,pairs,bonus,mul_zero,zero_add,le,and_true,true_and]
    split_ifs <;> first | omega | ring
  rw [binMean_sum,binMean_sum]
  simp only [he,mul_add,sum_add_distrib,mul_ite,mul_zero]
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le ht))]

def triples (t : Nat) := (t * (t-1) / 2) * (t-2) / 3

theorem triples_eq (t : Nat) : triples t = t.choose 3 := by
  unfold triples
  rw [← Nat.choose_two_right, ← Nat.choose_succ_right_eq t 2, Nat.mul_div_cancel _ (by decide)]

def headroom (G P j t : Nat) :=
  downPow P ((G-j)*(P/G)) P (t-3) + 2*(t-1)

def penalty (j t : Nat) (w : ℤ) : ℤ :=
  w * scale * triples t * (j:ℤ)^3 * headroom grid precision j t /
    ((grid:ℤ)^3*precision) + 1

theorem penalty_le {j t : Nat} (hj : j ≤ grid) (w : ℤ) (hw : 0 ≤ w) :
    (w:ℝ) * (binMass t ((j:ℝ)/grid) 3 * Real.log 2) ≤ (penalty j t w : ℝ)*unitLog := by
  have h := (grid_power (by decide : 0 < grid) (by decide : 0 < precision)
    (by decide) hj (t-1)).2
  change (1-(j:ℝ)/grid)^(t-3) ≤ (headroom grid precision j t : ℝ)/precision at h
  have hp : (0:ℝ) < precision := by exact_mod_cast (show 0 < precision by decide)
  have hg : (0:ℝ) < grid := by exact_mod_cast (show 0 < grid by decide)
  have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hi : w * scale * triples t * (j:ℤ)^3 * headroom grid precision j t ≤
      penalty j t w * ((grid:ℤ)^3*precision) := by
    unfold penalty
    apply le_of_lt
    rw [add_mul,one_mul]
    have hd : (0:ℤ) < (grid:ℤ)^3*precision := by decide
    have hm := Int.emod_lt_of_pos (w * scale * triples t * (j:ℤ)^3 * headroom grid precision j t) hd
    rw [Int.emod_def] at hm
    linarith
  have hr := Int.cast_le (R := ℝ) |>.mpr hi
  rw [triples_eq] at hr
  push_cast at hr
  unfold binMass
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity))
    hlog) hw') ?_
  have eq : unitLog = Real.log 2 / (scale:ℝ) := by norm_num [unitLog,scale]
  rw [eq]
  have hs := scale_pos
  field_simp
  linarith only [hr]

theorem pair_grid {l t : Nat} {u : ℝ} (hl : l ≤ grid) (low : (l:ℝ)/grid ≤ u)
    (high : u ≤ 1) (ht : 3 ≤ t) (v w : ℤ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ((gridWeighted grid precision l t 0 (v + 5*2^47) v w true - penalty l t w : ℤ) : ℝ) *
      unitLog ≤ (w:ℝ) * binMean t u (pairs (v*unitLog)) := by
  let p := (l:ℝ)/grid
  have up := unitLog_pos
  have hp : 0 ≤ p := by unfold p; positivity
  have h := gridWeighted_le (P := precision) (by decide : 0 < grid) (by decide)
    (by decide) hl (show 2 ≤ t by omega) (le_refl p) (low.trans high) up.le
    0 (v + 5*2^47) v w le_rfl hv hw true
  have eq : ((↑(v + 5*2^47 : ℤ) : ℝ)*unitLog) =
      v*unitLog + 5/2*Real.log 2 := by unfold unitLog; push_cast; ring
  rw [eq,Int.cast_zero,zero_mul,show (true = true) = True from propext (by simp),
      correct_three ht] at h
  have hw' : (0:ℝ) ≤ w := by exact_mod_cast hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (binMean_mono t hp low high (pairs_mono (v := v*unitLog) (by positivity))) hw')
  rw [Int.cast_sub]
  have hpen := penalty_le (t := t) hl w hw
  unfold p at h ⊢
  linarith only [h,hpen]

end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess

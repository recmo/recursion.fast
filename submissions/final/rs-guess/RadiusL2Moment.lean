import RadiusL2Cov

namespace RadiusL2
open Finset RadiusHistory
noncomputable section

variable {ι β : Type} [Fintype β]

theorem avg_sum (w : β → ℝ) (S : Finset ι) (f : ι → β → ℝ) :
    avg w (fun u => ∑ j ∈ S, f j u) = ∑ j ∈ S, avg w (f j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_div (w f : β → ℝ) (r : ℝ) :
    avg w (fun i => f i/r) = avg w f/r := by
  simp only [avg,← mul_div_assoc,Selection.sum_div]

theorem avg_center {w : β → ℝ} (mass : ∑ i, w i = 1) (f : β → ℝ) :
    avg w (fun i => (f i-avg w f)^2) = avg w (fun i => f i^2) - (avg w f)^2 := by
  have h := center mass f 0
  simp only [sub_zero] at h
  exact eq_sub_of_add_eq h.symm

theorem second {w : β → ℝ} (mass : ∑ i, w i = 1)
    (S : Finset ι) (f : ι → β → ℝ) (v y : ι → ℝ) (q : ι → ι → ℝ)
    (sym : ∀ i j, q i j = q j i)
    (first : ∀ i, avg w (f i) = v i)
    (pair : ∀ i ∈ S, ∀ j ∈ S,
      2*avg w (fun u => f i u*f j u) ≤ budget (y i) (y j) (q i j) (v i) (v j)) :
    let F := fun u => (∑ i ∈ S, f i u) / 590
    avg w (fun u => (F u-avg w F)^2) ≤
      (∑ i ∈ S, (∑ j ∈ S, q i j)/y i*spread (v i))/590^2 := by
  intro F
  have e : avg w F = (∑ i ∈ S, v i)/590 := by
    unfold F
    rw [avg_div,avg_sum]
    simp only [first]
  have sq : avg w (fun u => F u ^ 2) =
      (∑ i ∈ S, ∑ j ∈ S, avg w (fun u => f i u*f j u))/590^2 := by
    unfold F
    simp only [div_pow,avg_div]
    simp only [sq,sum_mul]
    simp only [mul_sum]
    rw [avg_sum w S (fun i u => ∑ j ∈ S, f i u*f j u)]
    exact congrArg (· / ((590:ℝ)*590)) (sum_congr rfl fun i _ =>
      avg_sum w S (fun j u => f i u*f j u))
  rw [avg_center mass,e,sq,div_pow,← sub_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let R (i j : ι) := q i j / y i * spread (v i)
  have h : (∑ i ∈ S, ∑ j ∈ S, 2*avg w (fun u => f i u*f j u)) ≤
      ∑ i ∈ S, ∑ j ∈ S, (2*(v i*v j) + R i j + R j i) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold R
    rw [sym j i]
    exact pair i hi j hj
  have rev : (∑ i ∈ S, ∑ j ∈ S, R j i) = ∑ i ∈ S, ∑ j ∈ S, R i j := sum_comm
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at h
  rw [rev] at h
  have row : (∑ i ∈ S, (∑ j ∈ S, q i j)/y i*spread (v i)) =
      ∑ i ∈ S, ∑ j ∈ S, R i j := by simp only [R,Selection.sum_div,sum_mul]
  rw [row]
  linarith only [h]

end
end RadiusL2
#print axioms RadiusL2.second

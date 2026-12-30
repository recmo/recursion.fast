import RadiusL2Moment

namespace RadiusL2.Selection
open Finset RadiusHistory
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

def q (i j : ι) := P.labels (fun a => flag s i a * flag s j a)

theorem symm (i j : ι) : P.q i j = P.q j i := by
  simp only [q,mul_comm]

theorem present (u : α) (hu : u ∈ P.A) (i : ι) (hi : i ∈ s u) : 0 < P.y i := by
  apply div_pos _ P.positive
  apply sum_pos'
  · intro a _
    split <;> norm_num
  exact ⟨u,hu,by simp [hi]⟩

theorem row (size : ∀ a, (s a).card = 590)
    (overlap : ∀ a b, a ≠ b → (s a ∩ s b).card ≤ 101)
    (u : α) (hu : u ∈ P.A) (i : ι) :
    (∑ j ∈ s u, P.q i j) ≤ 101*P.y i + 590/P.A.card := by
  have one (a : α) : (∑ j ∈ s u, flag s i a * flag s j a) ≤
      101*flag s i a + if a = u then (590:ℝ) else 0 := by
    have e : (∑ j ∈ s u, flag s j a) = ((s u ∩ s a).card:ℝ) := by
      simp [flag]
    rw [← mul_sum,e]
    by_cases h : a = u
    · subst a
      by_cases hi : i ∈ s u <;> simp [size,flag,hi]
    rw [ite_eq_right h,add_zero,mul_comm 101]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast overlap u a (Ne.symm h))
      (by unfold flag; split <;> norm_num)
  unfold q labels y
  rw [← sum_div,sum_comm,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ P.positive.le
  apply le_trans (sum_le_sum (fun a (_ : a ∈ P.A) => one a))
  rw [sum_add_distrib,← mul_sum]
  simp [hu,flag,hits]

variable [Fintype α]

def weights (a : α) : ℝ := if a ∈ P.A then 1/P.A.card else 0

omit [Fintype α] in
theorem weights_nn (a : α) : 0 ≤ P.weights a := by
  unfold weights
  split <;> positivity

theorem uniform (f : α → ℝ) : avg P.weights f = P.labels f := by
  simp only [avg,weights,ite_mul,zero_mul,labels,div_eq_mul_inv,one_mul]
  simp [mul_comm,← sum_mul]

theorem weights_mass : ∑ a, P.weights a = 1 := by
  have hn := P.positive.ne'
  simpa [avg,labels,hn] using P.uniform (fun _ => 1)

theorem freq_eq (i : ι) : avg P.weights (flag s i) = P.y i := P.uniform _

end
end RadiusL2.Selection

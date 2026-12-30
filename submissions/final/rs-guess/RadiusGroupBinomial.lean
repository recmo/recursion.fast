import RadiusGroupCurvature

namespace RadiusCollect
open Finset
noncomputable section

variable {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1)
include p q

theorem single_mass (n j : ℕ) :
    x^j * (1-x)^(n-j) * n.choose j ≤ 1 := by
  by_cases le : j ≤ n
  · have a := sub_nonneg.mpr q
    have h := single_le_sum
      (f := fun i => x^i * (1-x)^(n-i) * n.choose i)
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_iff.mpr le))
    rw [← add_pow,add_sub_cancel,one_pow] at h
    exact h
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < j)]

omit p q in
theorem choose_pair (n : ℕ) :
    (n.choose 2:ℝ)*2 = n*(n-1:ℕ) := by
  exact_mod_cast (show n.choose 2 * 2 = n*(n-1) by
    simpa using Nat.choose_succ_right_eq n 1)

theorem second_cap (n : ℕ) : x^2 * secondMass n x ≤ 2 := by
  unfold secondMass
  rw [← choose_pair]
  linarith only [single_mass p q n 2]

theorem third_cap (n : ℕ) : x^2 * thirdMass n x ≤ 6 := by
  have e : (n.choose 3:ℝ)*3 = n.choose 2*(n-2:ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n 2
  have f : (n.choose 3:ℝ)*6 = (n:ℝ)*(n-1:ℕ)*(n-2:ℕ) := by
    rw [← choose_pair]
    linarith only [e]
  unfold thirdMass
  rw [← f]
  linarith only [single_mass p q n 3]

theorem third_pair (n : ℕ) : thirdMass n x ≤ (n:ℝ)*(n-1:ℕ) := by
  have s := single_mass p q (n-2) 1
  simp [Nat.sub_sub] at s
  have a := mul_le_mul_of_nonneg_left s
    (by positivity : 0 ≤ (n:ℝ)*(n-1:ℕ))
  unfold thirdMass
  linarith only [a]

end
end RadiusCollect
#print axioms RadiusCollect.third_cap

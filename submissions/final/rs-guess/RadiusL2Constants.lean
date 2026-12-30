import RadiusL2Numeric

namespace RadiusL2.Numeric
open RadiusShorten

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bonus_le : scaledLog 1443457336 ≤ bonus := by
  have e : total 488 = 1443457336 := by decide +kernel
  rw [← e]
  exact total_le 488

set_option maxRecDepth 4096 in
theorem choose_le : 2^385 ≤ Nat.choose 590 101 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos (590-101))
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos 101)
  rw [Nat.mul_right_comm (Nat.choose 590 101),Nat.choose_mul_factorial_mul_factorial
    (by decide : 101 ≤ 590)]
  decide +kernel

theorem credit : Plain.Credit 101 590 13186891 := by
  have e : (2:ℝ)^385 ≤ Nat.choose 590 101 := by exact_mod_cast choose_le
  have l := (bits_le (by positivity) (lt_of_lt_of_le (by positivity) e)).mpr e
  rw [bits_pow,bits_two] at l
  refine ⟨by decide,?_⟩
  apply le_trans _ l
  norm_num [U]

end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.bonus_le
#print axioms RadiusL2.Numeric.credit

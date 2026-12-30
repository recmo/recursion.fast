import RadiusL2Plain

namespace RadiusL2.Plain
open Finset RadiusShorten
noncomputable section

theorem cap_chord {k c m h : ℝ} (kc : k ≤ c) (cm : c ≤ m) (kh : k ≤ h) :
    (c-k)*(m-k-max 0 (m-h)) ≤ (m-k)*(c-k-max 0 (c-h)) := by
  rcases le_total c h with ch|ch
  · rw [max_eq_left (sub_nonpos.mpr ch)]
    linarith only [mul_nonneg (sub_nonneg.mpr kc) (le_max_left 0 (m-h))]
  rw [max_eq_right (sub_nonneg.mpr ch),max_eq_right (sub_nonneg.mpr (ch.trans cm))]
  linarith only [mul_nonneg (sub_nonneg.mpr kh) (sub_nonneg.mpr cm)]

theorem log_chord {k c m : ℕ} (kc : k ≤ c) (cm : c ≤ m) (km : k < m) :
    ((c:ℝ)-k)*bits (m.choose k) ≤ ((m:ℝ)-k)*bits (c.choose k) := by
  rw [← basis_eq km km.le le_rfl,← basis_eq km kc cm,basis,basis,mul_add,mul_add]
  apply add_le_add
  · exact le_of_eq (by ring)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro h hh
  rw [mul_left_comm,mul_left_comm ((m:ℝ)-k)]
  exact mul_le_mul_of_nonneg_left (cap_chord (by exact_mod_cast kc) (by exact_mod_cast cm)
    (by exact_mod_cast (show k ≤ h from Nat.le_of_succ_le (mem_Ico.mp hh).1)))
    (drop_nonneg (mem_Ico.mp hh).1)

def Credit (k m beta : ℕ) :=
  k < m ∧ ((beta:ℝ)/U)*((m:ℝ)-k) ≤ bits (m.choose k)

theorem Credit.price {k m beta L : ℕ} (h : Credit k m beta) (le : L ≤ m) :
    (2:ℝ)^(beta*(L-min k L)) ≤ (L.choose (min k L):ℝ)^U := by
  by_cases low : L ≤ k
  · simp [min_eq_right low]
  have lt := lt_of_not_ge low
  have pos : (0:ℝ) < L.choose k := by exact_mod_cast Nat.choose_pos lt.le
  rw [min_eq_left lt.le,← bits_le (by positivity) (pow_pos pos _),bits_pow,bits_two,
    bits_pow,Nat.cast_mul,Nat.cast_sub lt.le,mul_one]
  have hp : (0:ℝ) < U := by norm_num [U]
  have hm : (0:ℝ) < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast h.1)
  have hl : (0:ℝ) < (L:ℝ)-k := sub_pos.mpr (by exact_mod_cast lt)
  have e := (mul_le_mul_of_nonneg_left h.2 hl.le).trans (log_chord lt.le le h.1)
  field_simp at e
  linarith only [e]

end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.Credit.price

import RadiusAuxFloor

namespace RadiusHistory.AuxDebit.Floor
open Real
noncomputable section

def quick (z n : ℕ) :=
  bif Nat.ble 3300000000000000 (Nat.mul n z) then 0 else lower 100000000000000 z n

theorem small {x : ℝ} (hx : x ≤ 1) {n : ℕ} (h : 33 ≤ n*x) :
    (100000000000000:ℝ) * power n x < 1 := by
  have large : (100000000000000:ℝ) < exp 33 := by
    have e : (8:ℝ)/3 ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
    have p := pow_le_pow_left₀ (by norm_num) e 33
    rw [← Real.exp_nat_mul] at p
    norm_num at p
    linarith only [p]
  have e : power n x ≤ exp (-(n*x)) := by
    rw [← mul_neg,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx) (by linarith only [Real.add_one_le_exp (-x)]) n
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (by norm_num))
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul]
  exact large.trans_le (Real.exp_le_exp.mpr h)

theorem quick_eq {z n : ℕ} (hz : z ≤ 100000000000000) (size : n < 32768) :
    quick z n = lower 100000000000000 z n := by
  unfold quick
  cases h : Nat.ble 3300000000000000 (Nat.mul n z) with
  | false => rfl
  | true =>
    have H : 3300000000000000 ≤ n*z := Nat.ble_eq.mp h
    have eq : 33 ≤ (n:ℝ)*(z/100000000000000:ℝ) := by
      rw [← mul_div_assoc,le_div_iff₀ (by norm_num)]
      norm_num
      exact_mod_cast H
    have b := small (by rw [div_le_one (by norm_num : (0:ℝ) < 100000000000000)]
                        exact_mod_cast hz) eq
    have e := (enclosure (by decide : 0 < 100000000000000) hz size).1
    norm_num at e
    have c : lower 100000000000000 z n < 1 := by exact_mod_cast e.trans_lt b
    change 0 = _
    omega

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.quick_eq

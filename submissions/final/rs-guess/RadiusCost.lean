import RadiusEndpoint

namespace RadiusChord
open Real
noncomputable section

theorem log_lower (j : ℕ) (hj : 4 < j) :
    (693147:ℝ)/1000000 * lowerLog j / 2^24 ≤ log ((j:ℝ)/4) := by
  have raw : (2:ℝ)^lowerLog j * 4^(2^24:ℕ) ≤ (j:ℝ)^(2^24:ℕ) := by
    have h := RadiusLog.lower_spec (by decide : 0 < 4) hj.le (by decide : 0 < 2^80) 24
    simpa only [lowerLog,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
  have h := Real.log_le_log (by positivity) raw
  have jp : 0 < j := by omega
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at h
  have two : (693147:ℝ) / 1000000 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.log_div (by positivity) (by norm_num)]
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_right two (Nat.cast_nonneg (α := ℝ) (lowerLog j))]

theorem top_bound {D j n d top : ℕ} (a : ℝ)
    (hj : 4 < j) (hd : 0 < d)
    (hn : (D:ℝ)*a ≤ (n:ℝ)/d) (cap : j^n * 10000000^d ≤ top^d * 4^n) :
    exp (D * log ((j:ℝ)/4) * a) ≤ (top:ℝ)/10000000 := by
  have hr : 1 < (j:ℝ)/4 := by
    rw [lt_div_iff₀ (by norm_num),one_mul]
    exact_mod_cast hj
  have hp := Real.log_pos hr
  have ec : ((j:ℝ)/4)^n ≤ ((top:ℝ)/10000000)^d := by
    rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast cap
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) hd.ne').mp
  apply le_trans _ ec
  have e : ((j:ℝ)/4)^n = exp (n*log ((j:ℝ)/4)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
  rw [e,← Real.exp_nat_mul,Real.exp_le_exp]
  have h := (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mp hn
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

def price (D : ℕ) (r a : ℝ) :=
  exp (D * log r * a) / (exp 1 * (D * log r))

theorem cost_bound {D j n d top : ℕ} (a : ℝ)
    (hD : 0 < D) (hj : 4 < j) (hd : 0 < d) (hl : 0 < lowerLog j)
    (hn : (D:ℝ)*a ≤ (n:ℝ)/d) (cap : j^n * 10000000^d ≤ top^d * 4^n) :
    price D ((j:ℝ)/4) a ≤ (cost D j top : ℝ) := by
  have he : (271828:ℝ)/100000 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have h := top_bound a hj hd hn cap
  unfold cost price
  push_cast
  apply div_le_div₀ (by positivity) h (by positivity)
  have he' := mul_le_mul he (log_lower j hj) (by positivity) (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) D)]

theorem power_bound {D j top : ℕ} {a x z : ℚ} (e : powerOK D j top a x z = true) :
    0 ≤ base ((j:ℝ)/4) x ∧ (z:ℝ) + cost D j top * base ((j:ℝ)/4) x ^ D ≤ a := by
  simp only [powerOK,Bool.and_eq_true,decide_eq_true_eq] at e
  unfold base
  constructor
  · have h := (Rat.cast_le (K := ℝ)).mpr e.1
    push_cast at h
    exact h
  · have h := (Rat.cast_le (K := ℝ)).mpr e.2
    push_cast at h
    exact h

end
end RadiusChord
#print axioms RadiusChord.cost_bound

import RadiusPairMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RadiusShorten
open Real
noncomputable section

def bits (x : ℝ) := log x / log 2

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem bits_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : bits x ≤ bits y ↔ x ≤ y := by
  rw [bits,bits,div_le_div_iff_of_pos_right log_two_pos,log_le_log_iff hx hy]

theorem bits_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x*y) = bits x + bits y := by
  rw [bits,bits,bits,log_mul hx.ne' hy.ne',add_div]

theorem bits_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bits (x/y) = bits x - bits y := by
  rw [bits,bits,bits,log_div hx.ne' hy.ne',sub_div]

theorem bits_pow (x : ℝ) (n : ℕ) : bits (x^n) = n*bits x := by
  rw [bits,bits,log_pow,mul_div_assoc]

theorem bits_two : bits 2 = 1 := div_self log_two_pos.ne'
theorem bits_one : bits 1 = 0 := by simp [bits]
theorem bits_128 : bits 128 = 7 := by
  rw [show (128:ℝ) = 2^7 by norm_num,bits_pow,bits_two]
  norm_num

theorem bits_amount (a : ℝ) : bits (exp (a*log 2)) = a := by
  rw [bits,log_exp,mul_div_cancel_right₀ _ log_two_pos.ne']

def Terms.odds (v : Terms) := (v.r:ℝ)/v.d

def increment (R : Rates) (v : Terms) (M L d : ℕ) :=
  let B := min R.p.k L
  let A := min R.p.k (L+d)
  B * bits v.odds - M * bits (1+v.odds) -
    ((R.p.k-A:ℕ):ℝ)*bits R.rho + ((d+B-A:ℕ):ℝ)*bits R.factor +
    (v.beta:ℝ)/U * (L-B:ℕ) - (if R.p.k ≤ L then (v.loss:ℝ) else 0) - 7

theorem Rates.factor_pos (R : Rates) : 0 < R.factor := by
  have := R.pos
  unfold factor
  positivity

theorem bits_mask {o : ℝ} (ho : 0 < o) (B M : ℕ) :
    bits (mask o B M) = B*bits o - M*bits (1+o) := by
  rw [mask,bits_div (by positivity) (by positivity),bits_pow,bits_pow]

theorem bits_charge {ρ f tail : ℝ} (hr : 0 < ρ) (hf : 0 < f) (ht : 0 < tail)
    (k L d : ℕ) :
    bits (chargeFactor k L d ρ f tail) =
      0 - ((k-min k (L+d):ℕ):ℝ)*bits ρ +
      (((d+min k L-min k (L+d):ℕ):ℝ)*bits f + bits tail) := by
  rw [chargeFactor,bits_mul (by positivity) (by positivity),bits_div (by positivity) (by positivity),
    bits_one,bits_pow,bits_mul (by positivity) ht,bits_pow]

set_option maxRecDepth 4096 in
theorem cost_exact (R : Rates) (v : Terms) (ho : 0 < v.odds) (M L d : ℕ)
    {tail here : ℝ} (ht : 0 < tail) (hh : 0 < here)
    (diff : bits here = bits tail + increment R v M L d) :
    slotCost R v M L d tail here := by
  have hu : (U:ℝ) ≠ 0 := by norm_num [U]
  unfold slotCost
  unfold increment at diff
  have hr : 0 < R.rho := lt_of_lt_of_le (zero_lt_one : (0:ℝ) < 1) (Rates.one R)
  have hf := Rates.factor_pos R
  have mc : 0 < mask v.odds (min R.p.k L) M := by unfold mask; positivity
  have cc : 0 < chargeFactor R.p.k L d R.rho R.factor tail := by unfold chargeFactor; positivity
  change (128*here)^U * 2^(if R.p.k ≤ L then v.loss*U else 0) ≤
    (2:ℝ)^(v.beta*(L-min R.p.k L)) *
      (mask v.odds (min R.p.k L) M * chargeFactor R.p.k L d R.rho R.factor tail)^U
  rw [← bits_le (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity),bits_pow,bits_pow,bits_two,
    bits_mul (by norm_num) hh,bits_128,bits_mul (by positivity) (by positivity),
    bits_pow,bits_two,bits_pow,bits_mul mc cc,bits_mask ho,bits_charge hr hf ht]
  simp only [diff]
  split <;> simp only [Nat.cast_mul,Nat.cast_zero] <;> apply le_of_eq <;> field_simp <;> ring

end
end RadiusShorten
#print axioms RadiusShorten.cost_exact

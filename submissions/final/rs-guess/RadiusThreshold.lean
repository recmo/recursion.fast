import RadiusAtom

namespace RadiusHistory
noncomputable section

/-- All normalization tests reduce to the same integer comparison. -/
theorem threshold {A B N t d m n L : ℕ} (hB : 0 < B) (hd : 0 < d) (hn : 0 < n)
    (test : N^B*(t*n)^A < L^B*(d*m)^A) :
    N * base A B ((t:ℝ)/d) < L * base A B ((m:ℝ)/n) := by
  have power (x : ℝ) (hx : 0 ≤ x) : base A B x ^ B = x^A :=
    Real.rpow_inv_natCast_pow (pow_nonneg hx A) hB.ne'
  by_contra! h
  have e := pow_le_pow_left₀ (by unfold base; positivity) h B
  rw [mul_pow,mul_pow,power _ (by positivity),power _ (by positivity),
    div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at e
  have test' : (N:ℝ)^B*((t:ℝ)*n)^A < (L:ℝ)^B*((d:ℝ)*m)^A := by exact_mod_cast test
  rw [mul_pow _ (n:ℝ),mul_pow _ (m:ℝ),mul_comm ((d:ℝ)^A),← mul_assoc,← mul_assoc] at test'
  exact test'.not_ge e

structure Checks (A B m n L N t M q : ℕ) : Prop where
  positive : 1 < L * base A B ((m:ℝ)/n)
  atom : N * base A B ((t:ℝ)/1000) < L * base A B ((m:ℝ)/n)
  low : M * base A B ((q:ℝ)/100) < L * base A B ((m:ℝ)/n)

theorem check {A B m n L N t M q : ℕ} (hB : 0 < B) (hn : 0 < n)
    (big : n^A < L^B*m^A)
    (atom : N^B*(t*n)^A < L^B*(1000*m)^A)
    (low : M^B*(q*n)^A < L^B*(100*m)^A) : Checks A B m n L N t M q where
  positive := by
    simpa [base] using threshold (N := 1) (t := 1) (d := 1) (m := m) (L := L)
      (A := A) hB (by decide) hn (by simpa using big)
  atom := by simpa using threshold hB (by decide : 0 < 1000) hn atom
  low := by simpa using threshold hB (by decide : 0 < 100) hn low

theorem checks0 : Checks 10 1 67200 12582912 (2^80) 295000 371 14000000 20 := by
  apply check <;> decide +kernel

theorem checks1 : Checks 500 71 5880 6029312 (2^77) 524288 278 9000000 18 := by
  apply check <;> decide +kernel

end
end RadiusHistory
#print axioms RadiusHistory.checks0
#print axioms RadiusHistory.checks1

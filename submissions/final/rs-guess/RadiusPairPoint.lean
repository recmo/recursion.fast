import RadiusPairCheck
import RadiusScaled

namespace RadiusHistory.AuxDebit.PairCheck
noncomputable section

def coord (z : ℕ) := (z:ℝ)/M
theorem pos : 0 < (M:ℝ) := by norm_num [M]

theorem clipped {a b : ℕ} {u : ℝ} (p : 0 ≤ u) (h : (a:ℝ)-b ≤ u) :
    (↑(a-b:ℕ):ℝ) ≤ u := by
  rcases le_total b a with le|le
  · rwa [Nat.cast_sub le]
  · simpa [Nat.sub_eq_zero_of_le le] using p

theorem above (a b : ℕ) : (a:ℝ)-b ≤ (↑(a-b:ℕ):ℝ) := by
  rw [sub_le_iff_le_add,← Nat.cast_add]
  exact_mod_cast (show a ≤ a-b+b by omega)

theorem upper_from {a b : ℕ} {u : ℝ} (h : u ≤ (a:ℝ)-b) :
    u ≤ (↑(a-b:ℕ):ℝ) := h.trans (above a b)

theorem nonnegative {x : ℝ} (hi : x ≤ 1) (n : ℕ) :
    0 ≤ hit n x ∧ 0 ≤ marks n x := by
  induction n with
  | zero => simp [hit,marks,power,geom]
  | succ n ih =>
    have e : hit (n+1) x = hit n x + (n+1:ℝ)*x^2*power n x := by
      simp only [hit,power,Nat.cast_succ,pow_succ]
      ring
    have d : marks (n+1) x = marks n x + hit n x := by
      simp only [marks,hit,power,geom,Nat.cast_succ,pow_succ,Finset.sum_range_succ]
      ring
    rw [e,d]
    exact ⟨add_nonneg ih.1 (mul_nonneg (by positivity)
      (pow_nonneg (sub_nonneg.mpr hi) _)),add_nonneg ih.2 ih.1⟩

structure Encloses (n z : ℕ) (a : Point) : Prop where
  priorPow : (M:ℝ)*power n (coord z) ≤ a.upper
  low : (a.p:ℝ) ≤ (M:ℝ)^2*power (n+1) (coord z)
  high : (M:ℝ)^2*power (n+1) (coord z) ≤ a.big
  lowDef : (a.lowDef:ℝ) ≤ (M:ℝ)^3*(1-hit (n+1) (coord z))
  highDef : (M:ℝ)^3*(1-hit (n+1) (coord z)) ≤ a.highDef
  lowMarks : (a.marks:ℝ) ≤ (M:ℝ)^3*Cell.scaled (marks (n+1)) (coord z)
  highMarks : (M:ℝ)^3*Cell.scaled (marks (n+1)) (coord z) ≤ a.upperMarks
  prev : (M:ℝ)^3*hit n (coord z) ≤ a.prior

theorem enclose (n z : ℕ) (hz : z ≤ M) : Encloses n z (point (n+2) z) := by
  let a := point (n+2) z
  let x := coord z
  have pm := pos
  have xl : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) pm.le
  have xh : x ≤ 1 := (div_le_one pm).mpr (by exact_mod_cast hz)
  have ex : (M:ℝ)*x = z := mul_div_cancel₀ _ pm.ne'
  have sub : (↑(M-z:ℕ):ℝ) = M*(1-x) := by
    rw [Nat.cast_sub hz,mul_sub,mul_one,ex]
  have h := Block.enclosure (by decide : 0 < M) hz n
  have eq : (M:ℝ)^2*power (n+1) x = (M*power n x)*(↑(M-z:ℕ):ℝ) := by
    rw [sub,power,power,pow_succ]
    ring
  have lp : (a.p:ℝ) ≤ (M:ℝ)^2*power (n+1) x := by
    rw [eq]
    change (↑(Block.lower M z n*(M-z):ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg _)
  have up : (M:ℝ)^2*power (n+1) x ≤ a.big := by
    rw [eq]
    change _ ≤ (↑(a.upper*(M-z):ℕ):ℝ)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg _)
  have hd : (M:ℝ)^3*(1-hit (n+1) x) =
      (↑(M+(n+1)*z:ℕ):ℝ)*((M:ℝ)^2*power (n+1) x) := by
    simp only [hit,Nat.cast_add,Nat.cast_mul,Nat.cast_one,← ex]
    ring
  let v := 2*M+n*z
  let w := (n+2)*z*M^2
  have md : (M:ℝ)^3*Cell.scaled (marks (n+1)) x =
      (w:ℝ)+v*((M:ℝ)^2*power (n+1) x)-↑(2*M^3:ℕ) := by
    rw [Cell.scaled_marks]
    unfold v w
    push_cast
    rw [← ex]
    ring
  have twice : Nat.mul 2 (Nat.pow M 3) = 2*M^3 := by decide +kernel
  have cube : Nat.pow M 3 = M^3 := by decide +kernel
  refine ⟨h.2,lp,up,?_,?_,?_,?_,?_⟩
  · rw [show coord z = x from rfl,hd]
    change (↑((M+(n+1)*z)*a.p:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg _)
  · rw [show coord z = x from rfl,hd]
    change _ ≤ (↑((M+(n+1)*z)*a.big:ℕ):ℝ)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left up (Nat.cast_nonneg _)
  · apply clipped (mul_nonneg (by positivity) (mul_nonneg xl (nonnegative xh (n+1)).2))
    unfold Cell.scaled at md
    change (↑(w+v*a.p:ℕ):ℝ)-_ ≤ _
    rw [twice,md,Nat.cast_add w (v*a.p),Nat.cast_mul v a.p]
    linarith only [mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg v)]
  · apply upper_from
    change (M:ℝ)^3*Cell.scaled (marks (n+1)) x ≤ (↑(w+v*a.big:ℕ):ℝ)-_
    rw [twice,md,Nat.cast_add w (v*a.big),Nat.cast_mul v a.big]
    linarith only [mul_le_mul_of_nonneg_left up (Nat.cast_nonneg v)]
  · apply upper_from
    change (M:ℝ)^3*hit n x ≤ _ - ↑(M*(M+n*z)*Block.lower M z n:ℕ)
    have l := mul_le_mul_of_nonneg_left h.1 (show (0:ℝ) ≤ M*(M+n*z) by positivity)
    rw [cube]
    simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,hit]
    change (M:ℝ)*(M+n*z)*Block.lower M z n ≤ (M:ℝ)*(M+n*z)*(M*power n x) at l
    rw [← ex] at l ⊢
    linarith only [l]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.enclose

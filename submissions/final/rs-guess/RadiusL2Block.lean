import RadiusL2Clip

namespace RadiusL2.Block
open RadiusHistory RadiusHistory.Law Finset
noncomputable section

variable {ι : Type} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)

include hw mass

theorem square {v : ι → ℝ} {a b : ℝ} (lo : ∀ i, a ≤ v i) (hi : ∀ i, v i ≤ b) :
    avg w (fun i => (v i)^2) ≤ (avg w v)^2 + (b-a)^2/4 := by
  have cmp : avg w (fun i => (v i)^2) ≤ avg w (fun i => (a+b)*v i-a*b) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    linarith only [mul_nonneg (sub_nonneg.mpr (lo i)) (sub_nonneg.mpr (hi i))]
  rw [avg_sub,avg_mul,avg_one mass] at cmp
  linarith only [cmp,sq_nonneg (2*avg w v-(a+b))]

theorem hinge (v : ι → ℝ) :
    max 0 (avg w v)^2 ≤ avg w (fun i => max 0 (v i)^2) := by
  let f (i : ι) := max 0 (v i)
  have he : max 0 (avg w v) ≤ avg w f := by
    apply max_le
    · exact sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_left _ _)
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i)
  have h := weighted_sq hw (fun _ => 1) f (fun _ => zero_le_one)
  simp only [one_mul,avg_one mass] at h
  exact (pow_le_pow_left₀ (le_max_left _ _) he 2).trans h

theorem save (v l h : ι → ℝ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    saving (avg w v) p (avg w l) (avg w h) ≤
      avg w (fun i => saving (v i) p (l i) (h i)) := by
  unfold saving
  rw [avg_add,avg_mul,avg_mul]
  have x := hinge hw mass (fun i => v i-h i)
  have y := hinge hw mass (fun i => l i-v i)
  rw [avg_sub] at x y
  exact add_le_add (mul_le_mul_of_nonneg_left x (mul_nonneg (by norm_num [pivot]) hp.1))
    (mul_le_mul_of_nonneg_left y (mul_nonneg (by norm_num [ratio]) (sub_nonneg.mpr hp.2)))

theorem average {v l h : ι → ℝ} {a b c f : ℝ}
    (va : ∀ i, a ≤ v i) (vb : ∀ i, v i ≤ b)
    (lc : ∀ i, c ≤ l i) (lf : ∀ i, l i ≤ f)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (err : ℝ) :
    avg w (fun i => band (v i) p (l i) (h i) err) ≤
    band (avg w v) p (avg w l) (avg w h)
      (err+((1-ratio)*(b-a)^2+cost*(f-c)^2)/4) := by
  have eq (x y z : ℝ) : band x p y z err =
      (1-ratio)*x^2-ratio*x+ratio^2+err+cost*(1-y)^2-saving x p y z := by
    unfold band
    ring
  have sq := square hw mass (v:=fun i => 1-l i)
    (fun i => sub_le_sub_left (lf i) 1) (fun i => sub_le_sub_left (lc i) 1)
  rw [avg_sub,avg_one mass,show 1-c-(1-f) = f-c by ring] at sq
  simp only [eq,avg_sub,avg_add,avg_mul,avg_one mass]
  unfold band
  linarith only [mul_le_mul_of_nonneg_left (square hw mass va vb)
    (by norm_num [ratio] : 0 ≤ 1-ratio),mul_le_mul_of_nonneg_left sq
    (by norm_num [cost] : 0 ≤ cost),save hw mass v l h hp]

end
end RadiusL2.Block

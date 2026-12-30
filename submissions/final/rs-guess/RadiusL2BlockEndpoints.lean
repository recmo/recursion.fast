import RadiusL2Block

namespace RadiusL2.Block
open RadiusHistory RadiusHistory.Law Finset
noncomputable section

theorem round {v p l h x y err : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (lo : x ≤ l)
    (hi : h ≤ y) (le : l ≤ 1) : band v p l h err ≤ band v p x y err := by
  have sq {a b : ℝ} (e : a ≤ b) : max 0 a ^ 2 ≤ max 0 b ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl e) 2
  have u := mul_le_mul_of_nonneg_left (sq (sub_le_sub_left hi v))
    (mul_nonneg (by norm_num [pivot] : 0 ≤ 1-pivot) hp.1)
  have w := mul_le_mul_of_nonneg_left (sq (sub_le_sub_right lo v))
    (mul_nonneg (by norm_num [ratio] : 0 ≤ ratio) (sub_nonneg.mpr hp.2))
  have c := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr le) (sub_le_sub_left lo 1) 2)
    (by norm_num [cost] : 0 ≤ cost)
  unfold band saving
  linarith only [u,w,c]

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

theorem endpoints (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    {v l h : ι → ℝ} {a b c f : ℝ}
    (va : ∀ i, a ≤ v i) (vb : ∀ i, v i ≤ b)
    (lc : ∀ i, c ≤ l i) (lf : ∀ i, l i ≤ f)
    {p : ℝ} (side : p = 0 ∨ p = 1) {d : ℝ} (hd : 0 < d)
    {x y L H : ℝ} (vx : x ≤ avg w v) (vy : avg w v ≤ y)
    (lo : L ≤ avg w l) (hi : avg w h ≤ H) (le : avg w l ≤ 1)
    (err : ℝ) :
    let E := err+((1-ratio)*(b-a)^2+cost*(f-c)^2)/4
    min (gain x p L H E d) (gain y p L H E d) ≤
      avg w (fun i => gain (v i) p (l i) (h i) err d) := by
  intro E
  have hp : p ∈ Set.Icc (0:ℝ) 1 := by rcases side with rfl|rfl <;> norm_num
  have q := (average hw mass (h:=h) va vb lc lf hp err).trans
    (round hp lo hi le)
  apply (band_endpoints vx vy hd side L H E).trans
  change _ ≤ avg w (fun i => lower (v i) (band (v i) p (l i) (h i) err) d)
  rw [lower_avg mass]
  exact sub_le_sub_left (div_le_div_of_nonneg_right q (by positivity)) _

end
end RadiusL2.Block
#print axioms RadiusL2.Block.endpoints

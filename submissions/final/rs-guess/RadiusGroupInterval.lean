import RadiusGroupTotal
import RadiusEndpoint

namespace RadiusCollect
open RadiusChord Finset
noncomputable section

variable {κ : Type} [Fintype κ] {t : ℝ}

def scatter (u : κ → ℝ) :=
  ∑ i, (u i - (∑ j, u j) / Fintype.card κ)^2

theorem scatter_le (u : κ → ℝ) {x y B D : ℝ}
    (inside : ∀ i, x ≤ u i ∧ u i ≤ y)
    (lo : B ≤ ∑ i, u i) (hi : ∑ i, u i ≤ D) (size : 0 < Fintype.card κ) :
    scatter u ≤ (Fintype.card κ*y-B)*(D-Fintype.card κ*x)/Fintype.card κ := by
  let r : ℝ := Fintype.card κ
  let m := (∑ i, u i)/r
  have hr : 0 < r := by unfold r; positivity
  have total : ∑ i, u i = r*m := (mul_div_cancel₀ _ hr.ne').symm
  have low : r*x ≤ ∑ i, u i := by
    simpa [r] using sum_le_sum (s:=univ) (fun i _ => (inside i).1)
  have high : ∑ i, u i ≤ r*y := by
    simpa [r] using sum_le_sum (s:=univ) (fun i _ => (inside i).2)
  have bound : scatter u ≤ ∑ i, ((x+y-2*m)*u i + (m^2-x*y)) := by
    apply sum_le_sum
    intro i _
    change (u i-m)^2 ≤ _
    linarith only [mul_nonneg (sub_nonneg.mpr (inside i).2) (sub_nonneg.mpr (inside i).1)]
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at bound
  apply (le_div_iff₀ hr).mpr
  refine (mul_le_mul_of_nonneg_right bound hr.le).trans ?_
  calc
    _ = (r*y-(∑ i, u i))*((∑ i, u i)-r*x) := by
      rw [total]
      change ((x+y-2*m)*(r*m)+r*(m^2-x*y))*r = _
      ring
    _ ≤ _ := mul_le_mul (sub_le_sub_left lo _) (sub_le_sub_right hi _)
      (sub_nonneg.mpr low) (sub_nonneg.mpr (lo.trans high))

theorem blend_mono (ht : 0 ≤ t) (ht' : t ≤ 1) {a b c d : ℝ}
    (l : a ≤ c) (r : b ≤ d) : mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left r ht)

theorem blend_sq (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : ℝ) :
    (mix t a b)^2 ≤ mix t (a^2) (b^2) := by
  unfold mix
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (a-b))]

theorem scatter_mix (ht : 0 ≤ t) (ht' : t ≤ 1) (a b : κ → ℝ) :
    scatter (fun i => mix t (a i) (b i)) ≤ mix t (scatter a) (scatter b) := by
  simp only [scatter,mix,sum_add_distrib,← mul_sum]
  conv_rhs => rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  convert blend_sq ht ht' (a i-(∑ j, a j)/Fintype.card κ)
    (b i-(∑ j, b j)/Fintype.card κ) using 1
  unfold mix
  ring
  rfl

end
end RadiusCollect
#print axioms RadiusCollect.scatter_mix

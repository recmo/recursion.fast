import RadiusL2Rows

namespace RadiusL2.Selection
open Finset RadiusHistory
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

theorem row_charge {N : ℝ} (pos : 0 < N) (size : N ≤ P.A.card)
    (u : α) (hu : u ∈ P.A) (i : ι) (hi : i ∈ s u)
    (row : (∑ j ∈ s u, P.q i j) ≤ 101*P.y i + 590/P.A.card)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (∑ j ∈ s u, P.q i j)/P.y i*spread v/590^2 ≤
      (ratio*v*(1-v) + (1/(4*N))/P.y i)/590 := by
  have hp := P.present u hu i hi
  have bound := row.trans (add_le_add le_rfl (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 590) pos size))
  have vv : 0 ≤ spread v := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
  have h := mul_le_mul_of_nonneg_right bound vv
  unfold spread at h
  unfold spread ratio
  field_simp
  field_simp at h
  linarith only [h,sq_nonneg (2*v-1)]

theorem variance {N : ℝ} (pos : 0 < N) (card : N ≤ P.A.card)
    (size : ∀ a, (s a).card = 590)
    (overlap : ∀ a b, a ≠ b → (s a ∩ s b).card ≤ 101)
    (v : ι → ℝ) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (V : α → ℝ) (bound : ∀ u ∈ P.A,
      V u ≤ (∑ i ∈ s u, (∑ j ∈ s u, P.q i j)/P.y i*spread (v i))/590^2) :
    P.labels V ≤ avg P.inc (fun i => ratio*v i*(1-v i)) + Fintype.card ι/(4*590*N) := by
  let f := fun i => ratio*v i*(1-v i)
  let g := fun i => (1/(4*N))/P.y i
  have tail : avg P.inc g ≤ Fintype.card ι/(4*590*N) := by
    apply le_trans (P.inverse (fun _ => 1/(4*N)) (by intro; positivity))
    simp only [width,sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)
  apply le_trans _ (add_le_add le_rfl tail)
  rw [← avg_add,P.incidence]
  apply div_le_div_of_nonneg_right _ P.positive.le
  apply sum_le_sum
  intro u hu
  apply (bound u hu).trans
  unfold count
  rw [sum_div,sum_div]
  exact sum_le_sum fun i hi => P.row_charge pos card u hu i hi
    (P.row size overlap u hu i) (hv i)

end
end RadiusL2.Selection
#print axioms RadiusL2.Selection.variance

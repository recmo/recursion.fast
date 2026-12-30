import RadiusL2Law

namespace RadiusL2
open Finset RadiusHistory
open scoped Classical
noncomputable section

abbrev ratio : ℝ := 101/590
abbrev pivot : ℝ := 13/25
abbrev cost : ℝ := 20399265707270/10^16

def saved (v p z : ℝ) :=
  (v-ratio)^2 - ((1-pivot)*p + ratio*(1-p))*(v-z)^2

namespace Selection
variable {α ι : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

theorem charge_pivot :
    (∑ u ∈ P.A, max 0 (P.c u-590*pivot)) ≤ P.A.card*(590*cost) := by
  have h := P.excess target_pos (show (0:ℝ) < 590*pivot by norm_num [pivot])
  have compare : 27*target^4 ≤ 256*(590*pivot)^3*(590*cost) := by
    norm_num [target,pivot,cost]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 256*(590*pivot)^3 by norm_num [pivot])).mp
  apply h.trans
  rw [mul_comm 27, mul_assoc (P.A.card:ℝ), mul_left_comm (256*(590*pivot)^3:ℝ)]
  exact mul_le_mul_of_nonneg_left compare (by positivity)

def mark (S : Finset ι) (j : ι) : ℝ := if j ∈ S then 1/590 else 0

theorem mark_avg (u : α) (f : ι → ℝ) :
    avg (mark (s u)) f = count s f u / 590 := by
  simp only [mark,avg,ite_mul,zero_mul,count, div_eq_mul_inv,one_mul]
  simp [sum_mul,mul_comm]

theorem one_mean (size : ∀ u, (s u).card = 590) (v : ι → ℝ) (z : ℝ)
    (hv : ∀ i, v i ≤ 1) (hi : ∀ i, P.θ ≤ P.y i → z ≤ v i)
    (lo : ∀ i, P.y i ≤ P.θ → v i ≤ z) (u : α) (hu : u ∈ P.A) :
    (count s v u / 590-ratio)^2 ≤
      count s (fun j => saved (v j) (P.chosen.p j) z) u / 590 +
      max 0 (P.c u-590*pivot)*((1-z)^2/590) := by
  have hw (i) : 0 ≤ mark (s u) i := by unfold mark; split <;> norm_num
  have mass : ∑ i, mark (s u) i = 1 := by simp [mark,size]
  have floor : ratio ≤ avg (mark (s u)) P.chosen.p := by
    rw [mark_avg]
    exact div_le_div_of_nonneg_right
      (le_trans (by norm_num [target]) (P.minimum target_pos u hu)) (by norm_num)
  have h := RadiusL2.split hw mass P.chosen.p v ratio pivot z
    (fun j => P.chosen.bound j (mem_univ _)) hv
    (fun j hj => hi j (P.used j hj)) (fun j hj => lo j (P.free j hj)) floor
  simp only [mark_avg] at h
  apply h.trans
  apply le_of_eq
  congr 1
  change max 0 (P.c u / 590-pivot)*(1-z)^2 = _
  rw [show P.c u/590-pivot = (P.c u-590*pivot)/590 by ring]
  generalize P.c u-590*pivot = x
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,max_eq_left (div_nonpos_of_nonpos_of_nonneg hx (by norm_num))]
    ring
  rw [max_eq_right hx,max_eq_right (div_nonneg hx (by norm_num))]
  ring

theorem mean (size : ∀ u, (s u).card = 590) (v : ι → ℝ) (z : ℝ)
    (hv : ∀ i, v i ≤ 1) (hi : ∀ i, P.θ ≤ P.y i → z ≤ v i)
    (lo : ∀ i, P.y i ≤ P.θ → v i ≤ z) :
    P.labels (fun u => (count s v u / 590-ratio)^2) ≤
      avg P.inc (fun j => saved (v j) (P.chosen.p j) z) + cost*(1-z)^2 := by
  rw [P.incidence]
  unfold labels
  apply le_trans (div_le_div_of_nonneg_right
    (sum_le_sum (P.one_mean size v z hv hi lo)) P.positive.le)
  rw [sum_add_distrib,← sum_mul,add_div]
  apply add_le_add le_rfl
  apply (div_le_iff₀ P.positive).mpr
  apply le_trans (mul_le_mul_of_nonneg_right P.charge_pivot (by positivity))
  exact le_of_eq (by ring)

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.mean

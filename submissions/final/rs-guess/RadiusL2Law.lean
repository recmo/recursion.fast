import RadiusL2Split

namespace RadiusL2.Selection
open Finset RadiusHistory
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

theorem sum_div {β : Type} (S : Finset β) (f : β → ℝ) (r : ℝ) :
    (∑ i ∈ S, f i) / r = ∑ i ∈ S, f i / r := by simp only [div_eq_mul_inv,sum_mul]

def y (j : ι) := hits s P.A j / P.A.card
def θ := P.chosen.t / P.A.card
def inc (j : ι) := P.y j / 590
def labels (f : α → ℝ) := (∑ u ∈ P.A, f u) / P.A.card

theorem positive : (0:ℝ) < P.A.card := by exact_mod_cast card_pos.mpr P.ne

theorem freq (j : ι) : P.y j ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (sum_nonneg fun u _ => by split <;> norm_num) P.positive.le
  apply (div_le_iff₀ P.positive).mpr
  rw [one_mul]
  have h : hits s P.A j ≤ ∑ _u ∈ P.A, (1:ℝ) :=
    sum_le_sum fun u _ => by split <;> norm_num
  simpa using h

theorem inc_pos (j : ι) : 0 ≤ P.inc j := div_nonneg (P.freq j).1 (by norm_num)

theorem used (j : ι) (h : 0 < P.chosen.p j) : P.θ ≤ P.y j :=
  div_le_div_of_nonneg_right (P.chosen.used j (mem_univ _) h) P.positive.le

theorem free (j : ι) (h : P.chosen.p j < 1) : P.y j ≤ P.θ :=
  div_le_div_of_nonneg_right (P.chosen.free j (mem_univ _) h) P.positive.le

theorem cutoff : P.θ ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨div_pos P.chosen.pos P.positive, ?_⟩
  by_contra! h
  have zero (j : ι) : P.chosen.p j = 0 :=
    le_antisymm (le_of_not_gt fun hj => h.not_ge ((P.used j hj).trans (P.freq j).2))
      (P.chosen.bound j (mem_univ _)).1
  have wid := width_ge P.ne P.chosen
  simp [width,zero] at wid
  exact target_pos.not_ge wid

theorem incidence (f : ι → ℝ) :
    avg P.inc f = P.labels (fun u => count s f u / 590) := by
  unfold avg inc y labels
  simp only [← sum_div,← RadiusL2.swap]
  simp only [div_mul_eq_mul_div,← sum_div]
  ring

theorem inc_mass (size : ∀ u, (s u).card = 590) : ∑ j, P.inc j = 1 := by
  have h := P.incidence (fun _ => 1)
  have hn := P.positive.ne'
  simpa [avg,labels,count,size,hn] using h

theorem prefix_mass : avg P.inc P.chosen.p = target/590 := by
  rw [P.incidence]
  change ((∑ u ∈ P.A, P.c u / 590) / (P.A.card:ℝ)) = _
  rw [← sum_div,P.total]
  have hn := P.positive.ne'
  field_simp

theorem inverse (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    avg P.inc (fun j => f j / P.y j) ≤ width f / 590 := by
  unfold width avg
  rw [sum_div]
  apply sum_le_sum
  intro i _
  dsimp only [inc]
  rcases (P.freq i).1.eq_or_lt with h|h
  · rw [← h,zero_div,zero_mul]
    exact div_nonneg (hf i) (by norm_num)
  exact le_of_eq (by field_simp)

end
end RadiusL2.Selection

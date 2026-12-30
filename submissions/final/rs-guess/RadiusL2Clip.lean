import RadiusL2Band

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Law
noncomputable section

variable {α ι β : Type} [Fintype ι] [Fintype β] {s : α → Finset ι}

theorem avg_add (w f g : ι → ℝ) :
    avg w (fun j => f j + g j) = avg w f + avg w g := by
  simp only [avg,mul_add,sum_add_distrib]

def lower (x y d : ℝ) := (x+ratio)/2-d/4-y/(4*d)

theorem lower_avg {w : ι → ℝ} (mass : ∑ i, w i = 1) (f g : ι → ℝ) (d : ℝ) :
    avg w (fun j => lower (f j) (g j) d) = lower (avg w f) (avg w g) d := by
  unfold lower
  simp only [div_eq_inv_mul,avg_sub,avg_mul,avg_add,avg_one mass]

namespace Selection
variable (P : Selection s target)

theorem label_lower (f g : α → ℝ) (d : ℝ) :
    P.labels (fun u => lower (f u) (g u) d) = lower (P.labels f) (P.labels g) d := by
  have hn := P.positive.ne'
  unfold labels lower
  simp only [sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  simp only [sub_div,add_div,mul_div_cancel_left₀ _ hn]
  ring_nf
  rw [mul_inv_cancel₀ hn]
  ring

theorem clip (size : ∀ u, (s u).card = 590) {w : β → ℝ}
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (f : α → β → ℝ)
    (v : ι → ℝ) (z l h err : ℝ) (hl : l ≤ z) (hh : z ≤ h) (hz : z ≤ 1)
    (hv : ∀ i, v i ≤ 1) (hi : ∀ i, P.θ ≤ P.y i → z ≤ v i)
    (lo : ∀ i, P.y i ≤ P.θ → v i ≤ z)
    (first : ∀ u ∈ P.A, avg w (f u) = count s v u / 590)
    (variance : P.labels (fun u => avg w (fun i => (f u i-avg w (f u))^2)) ≤
      avg P.inc (fun j => ratio*v j*(1-v j)) + err)
    {d : ℝ} (hd : 0 < d) :
    avg P.inc (fun j => gain (v j) (P.chosen.p j) l h err d) ≤
      P.labels (fun u => avg w (fun i => min (f u i) ratio)) := by
  have mi := P.inc_mass size
  have bound : avg P.inc (fun j => saved (v j) (P.chosen.p j) z +
      ratio*v j*(1-v j) + err + cost*(1-z)^2) ≤
      avg P.inc (fun j => band (v j) (P.chosen.p j) l h err) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (band_le (P.chosen.bound j (mem_univ _)) hl hh hz err) (P.inc_pos j)
  rw [avg_add,avg_add,avg_add,avg_one mi,avg_one mi] at bound
  let V := fun u => avg w (fun i => (f u i-avg w (f u))^2)
  let μ := fun u => count s v u / 590
  let R := fun u => V u + (μ u-ratio)^2
  have second : P.labels R ≤ avg P.inc (fun j => band (v j) (P.chosen.p j) l h err) := by
    have e : P.labels R = P.labels V + P.labels (fun u => (μ u-ratio)^2) := by
      simp only [labels,R,sum_add_distrib,add_div]
    rw [e]
    have m := P.mean size v z hv hi lo
    apply le_trans _ bound
    apply le_trans (add_le_add variance m)
    exact le_of_eq (by ring)
  change avg P.inc (fun j => lower (v j) (band (v j) (P.chosen.p j) l h err) d) ≤ _
  rw [lower_avg mi]
  apply le_trans (b := P.labels (fun u => lower (μ u) (R u) d))
  · rw [P.label_lower,P.incidence]
    exact sub_le_sub le_rfl (div_le_div_of_nonneg_right second (by positivity))
  apply div_le_div_of_nonneg_right _ P.positive.le
  apply sum_le_sum
  intro u hu
  have e := center mass (f u) ratio
  rw [first u hu] at e
  have e' : avg w (fun i => (f u i-ratio)^2) = R u := by
    unfold R V μ
    rw [first u hu]
    exact e
  change lower (count s v u / 590) (R u) d ≤ _
  rw [← first u hu,← e',← lower_avg mass]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_gain _ hd) (hw i)

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.clip

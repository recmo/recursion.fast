import RadiusPolynomial

namespace RadiusShorten
open Finset
open scoped Classical
noncomputable section

/-- One ordinary option and two options per row, each with probability 1/64. -/
def mixture (ordinary : ℝ) (left right : Aux → ℝ) (rows : List Aux) :=
  (ordinary + (rows.map (fun a => left a + right a)).sum)/64

theorem mixture_budget (rows : List Aux) (size : rows.length ≤ 20) :
    1+2*rows.length ≤ 64 := by omega

theorem sum_bounds (f : Aux → ℝ) (h : ∀ row, 0 ≤ f row) (rows : List Aux) :
    0 ≤ (rows.map f).sum ∧ ∀ row ∈ rows, f row ≤ (rows.map f).sum := by
  induction rows with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    refine ⟨add_nonneg (h a) ih.1,?_⟩
    intro row hr
    rcases List.mem_cons.mp hr with eq | inside
    · subst row
      exact le_add_of_nonneg_right ih.1
    · exact le_trans (ih.2 _ inside) (le_add_of_nonneg_left (h a))

theorem mixture_price {u : ℕ} {a ordinary : ℝ} {left right : Aux → ℝ}
    {rows : List Aux} (ho : 0 ≤ ordinary) (hl : ∀ row, 0 ≤ left row)
    (hr : ∀ row, 0 ≤ right row)
    (ok : a ≤ ordinary^u ∨ ∃ row ∈ rows, a ≤ (max (left row) (2*right row))^u) :
    a ≤ (128 * mixture ordinary left right rows)^u := by
  have hs := sum_bounds (fun row => left row + right row)
    (fun row => add_nonneg (hl row) (hr row)) rows
  rw [mixture,show (128:ℝ) = 2*64 by norm_num,mul_assoc,mul_div_cancel₀ _ (by norm_num : (64:ℝ) ≠ 0)]
  rcases ok with base | ⟨row,mem,step⟩
  · apply le_trans base
    apply pow_le_pow_left₀ ho
    rw [two_mul]
    exact le_trans (le_add_of_nonneg_right hs.1)
      (le_add_of_nonneg_right (add_nonneg ho hs.1))
  · apply le_trans step
    apply pow_le_pow_left₀ (le_max_of_le_left (hl row))
    have cover := le_trans (hs.2 row mem) (le_add_of_nonneg_left ho)
    have l := le_trans (le_add_of_nonneg_right (hr row)) cover
    have r := le_trans (le_add_of_nonneg_left (hl row)) cover
    exact max_le (by rw [two_mul]; exact le_trans l (le_add_of_nonneg_right
      (add_nonneg ho hs.1))) (mul_le_mul_of_nonneg_left r (by norm_num))

variable {F A W ι : Type} [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup A] [Module F A] [Fintype W] [Fintype A]
    {k : ℕ} (e : Evaluation F A W ι k)

def Evaluation.mass (H E : Finset ι) (rows : List Aux) (t d r Wd : ℕ) :=
  let q := ((2:ℝ)^64/Wd)^(e.extra H)
  mixture ((H.powersetCard k).card * mask ((r:ℝ)/d) k E.card)
    (fun row => e.leftMass E H t d r row * q)
    (fun row => e.rightMass E H t d r row * q) rows

theorem Evaluation.mixture_bound {H E : Finset ι} {rows : List Aux}
    {t d r Wd beta loss x : ℕ} (ok : e.Sufficient H E rows t d r Wd beta loss x) :
    (2:ℝ)^(beta*x)*(mask ((r:ℝ)/d) k E.card)^U ≤
      (128*e.mass H E rows t d r Wd)^U * 2^(loss*U) := by
  let q := ((2:ℝ)^64/Wd)^(e.extra H)
  have hq : 0 ≤ q := by unfold q; positivity
  unfold Evaluation.mass
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(loss*U))).mp
  apply mixture_price
  · unfold mask
    positivity
  · intro row
    apply mul_nonneg _ hq
    unfold leftMass
    dsimp only
    apply Finset.sum_nonneg
    intro I _
    apply Finset.sum_nonneg
    intro J _
    unfold extensionMass mask ratioGain
    have : (0:ℝ) ≤ 1-1/2^15 := by norm_num
    positivity
  · intro row
    apply mul_nonneg _ hq
    unfold rightMass
    dsimp only
    apply Finset.sum_nonneg
    intro I _
    unfold pathMass mask ratioGain
    positivity
  · rcases ok with a | ⟨row,mem,step⟩
    · exact .inl ((div_le_iff₀ (by positivity)).mpr a)
    · refine .inr ⟨row,mem,?_⟩
      rw [max_mul_of_nonneg _ _ hq,mul_assoc] at step
      exact (div_le_iff₀ (by positivity)).mpr step

end
end RadiusShorten
#print axioms RadiusShorten.Evaluation.mixture_bound

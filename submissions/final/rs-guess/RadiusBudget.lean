import RadiusMixture
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RadiusShorten
open Finset
open scoped Classical
noncomputable section

variable {ι : Type}

theorem mask_budget (E : Finset ι) {o : ℝ} (ho : 0 ≤ o) :
    ∑ I ∈ E.powerset, mask o I.card E.card = 1 := by
  have h := prod_one_add (f := fun _ => o) E
  simp only [prod_const] at h
  simp only [mask,div_eq_mul_inv,← Finset.sum_mul,← h]
  exact mul_inv_cancel₀ (by positivity)

theorem subset_budget {H E : Finset ι} (sub : H ⊆ E) (c : ℕ) {o : ℝ} (ho : 0 ≤ o)
    (p : Finset ι → ℝ) (bound : ∀ I ∈ H.powersetCard c, p I ≤ mask o c E.card) :
    ∑ I ∈ H.powersetCard c, p I ≤ 1 := by
  rw [← mask_budget E ho]
  apply le_trans (b := ∑ I ∈ H.powersetCard c, mask o I.card E.card)
  · apply sum_le_sum
    intro I h
    rw [(mem_powersetCard.mp h).2]
    exact bound I h
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun I h => mem_powerset.mpr (Subset.trans (mem_powersetCard.mp h).1 sub)
    · intro I _ _
      unfold mask
      positivity

theorem extension_budget (E I : Finset ι) :
    ∑ J ∈ (E \ I).powerset, extensionMass J.card (E \ (I ∪ J)).card = 1 := by
  have h := prod_add (fun _ => 1/(2:ℝ)^15) (fun _ => 1-1/(2:ℝ)^15) (E \ I)
  have diff (J : Finset ι) : (E \ I) \ J = E \ (I ∪ J) := by
    ext x
    simp [and_assoc]
  simpa only [extensionMass,prod_const,add_sub_cancel,one_pow,diff] using h.symm

variable {F W : Type} [Field F] [AddCommGroup W] [Module F W]

theorem basis_budget (f : ι → W →ₗ[F] F) (E H I : Finset ι) {q : ℝ} (hq : 0 ≤ q) :
    basisTotal f E H I q ≤ q := by
  have h := congrArg (fun x => q*x) (extension_budget E I)
  simp only [mul_one,mul_sum] at h
  apply le_trans _ (le_of_eq h)
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro J _ _
  unfold extensionMass
  have : (0:ℝ) ≤ 1-1/2^15 := by norm_num
  positivity

theorem path_budget {A : Type} [Fintype A] [Nonempty A] {q : ℝ} (hq : 0 ≤ q)
    (b : ℕ) (S : Finset (A × Fin (2^b))) : pathMass q b S ≤ q := by
  have h := card_le_univ S
  rw [Fintype.card_prod,Fintype.card_fin] at h
  have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  unfold pathMass
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) hq

theorem options_budget {rows : List Aux} {ordinary : ℝ} {left right : Aux → ℝ}
    (size : 1+2*rows.length ≤ 64) (base : ordinary ≤ 1)
    (l : ∀ a, left a ≤ 1) (r : ∀ a, right a ≤ 1) :
    mixture ordinary left right rows ≤ 1 := by
  have n : ((rows.map (fun a => left a + right a)).sum : ℝ) ≤ 2*rows.length := by
    clear size
    induction rows with
    | nil => simp
    | cons a rows ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,mul_add,mul_one,add_comm]
      exact add_le_add ih (by rw [show (2:ℝ) = 1+1 by norm_num]; exact add_le_add (l a) (r a))
  have cap : (1:ℝ) + 2*rows.length ≤ 64 := by exact_mod_cast size
  unfold mixture
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 64),one_mul]
  exact le_trans (add_le_add base n) cap

variable {A : Type} [AddCommGroup A] [Module F A] [Fintype W] [Fintype A]
  {k : ℕ} (e : Evaluation F A W ι k)

/-- The unweighted retained mass fits into one slot of the experiment. -/
theorem Evaluation.budget {H E : Finset ι} (sub : H ⊆ E) (rows : List Aux)
    (size : 1+2*rows.length ≤ 64) (t d r : ℕ) :
    mixture ((H.powersetCard k).card * mask ((r:ℝ)/d) k E.card)
      (e.leftMass E H t d r) (e.rightMass E H t d r) rows ≤ 1 := by
  apply options_budget size
  · rw [← nsmul_eq_mul,← sum_const]
    apply subset_budget sub k (by positivity : 0 ≤ (r:ℝ)/d)
    exact fun _ _ => le_rfl
  · intro row
    apply subset_budget sub k
      (by unfold ratioGain; positivity : 0 ≤ (r:ℝ)/d * ratioGain k t row.j k)
    intro I _
    exact basis_budget _ _ _ _ (by unfold mask ratioGain; positivity)
  · intro row
    apply subset_budget sub (k-row.j)
      (by unfold ratioGain; positivity : 0 ≤ (r:ℝ)/d * ratioGain k t row.j (k-row.j))
    intro I _
    exact path_budget (by unfold mask ratioGain; positivity) _ _

end
end RadiusShorten
#print axioms RadiusShorten.Evaluation.budget

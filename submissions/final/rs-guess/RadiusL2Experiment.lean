import RadiusL2Fresh
import RadiusL2Probability

namespace RadiusL2
open Finset Module RadiusShorten
open scoped Classical
noncomputable section

variable {ι F : Type} [Fintype ι] [Field F] [Fintype F]

/-- At fixed non-pair sites the initial equations can be chosen freely.
Their solution space must have dimension at most d whenever a completion
is possible. -/
def Prepared (k d : ℕ) (D : Finset ι) (event : (ι → F) → Prop) :=
  ∀ p : ι → F, (∃ x, (∀ j ∈ Dᶜ, x j = p j) ∧ event x) →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module F W) (_ : FiniteDimensional F W)
      (S : Submodule F W) (row : ι → F → W →ₗ[F] F),
      finrank F S ≤ d ∧ ∀ x, (∀ j ∈ Dᶜ, x j = p j) → event x → Separates k S D row x

def reward (k d : ℕ) (D : Finset ι) (event : (ι → F) → Prop) (ρ fee : ℝ) (x : ι → F) :=
  (ρ^d)⁻¹*(factor F k fee ^ D.card * indicator event x)

omit [Fintype ι] in
theorem reward_nn (k d : ℕ) (D : Finset ι) (event : (ι → F) → Prop)
    {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee) (x : ι → F) :
    0 ≤ reward k d D event ρ fee x := by
  have hp := zero_lt_one.trans_le one
  unfold reward indicator factor
  split <;> positivity

theorem prepared_under {k d : ℕ} {D : Finset ι} {event : (ι → F) → Prop}
    (prep : Prepared k d D event) {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ) :
    Under ∅ 0 1 (reward k d D event ρ fee) := by
  apply Under.forget (empty_subset Dᶜ) _ 0
  intro p
  by_cases e : ∃ x, (∀ j ∈ Dᶜ, x j = p j) ∧ event x
  · obtain ⟨W,add,modu,fd,S,row,dim,ok⟩ := prep p e
    have h := fresh one positive rate event row D Dᶜ p S disjoint_compl_right ok
    have hp := zero_lt_one.trans_le one
    exact Under.scale (by positivity : 0 ≤ (ρ^d)⁻¹)
      (by rw [← div_eq_inv_mul,div_le_one (by positivity)]; exact pow_le_pow_right₀ one dim) h
  apply Under.terminal
  intro x
  have no : ¬ event (paste Dᶜ p x) := fun he =>
    e ⟨_,fun j hj => by simp [paste,hj],he⟩
  simp [reward,indicator,no]

theorem rare_of_mixture {V τ : Type} [AddCommGroup V] [Module F V] {T : Trial}
    (opts : Finset τ) (prior : τ → ℝ) (pay : τ → (ι → F) → ℝ)
    (pos : ∀ t ∈ opts, 0 ≤ prior t) (mass : ∑ t ∈ opts, prior t ≤ 1)
    (nn : ∀ t ∈ opts, ∀ x, 0 ≤ pay t x)
    (under : ∀ t ∈ opts, Under ∅ 0 1 (pay t))
    (large : ∀ x, Run V T x → (2:ℝ)^280 ≤ ∑ t ∈ opts, prior t * pay t x) :
    Rare V ι F T := by
  exact (Under.mix opts prior pay zero_le_one pos mass under).tail
    (fun x => sum_nonneg fun t ht => mul_nonneg (pos t ht) (nn t ht x))
    (runs V ι F T) (fun x hx => large x (mem_filter.mp hx).2)

end
end RadiusL2
#print axioms RadiusL2.prepared_under
#print axioms RadiusL2.rare_of_mixture

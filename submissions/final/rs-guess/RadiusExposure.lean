import RadiusFresh

namespace RadiusShorten
open Finset Module
open scoped Classical
noncomputable section

variable {F ι : Type} [Fintype F] [Fintype ι]

def paste (S : Finset ι) (p x : ι → F) : ι → F := fun i => if i ∈ S then p i else x i

/-- Average over the coordinates outside S, with S fixed to p. -/
def Under (S : Finset ι) (p : ι → F) (cap : ℝ) (pay : (ι → F) → ℝ) : Prop :=
  (∑ x : ι → F, pay (paste S p x)) ≤ Fintype.card (ι → F) * cap

def swap (i : ι) : ((ι → F) × F) ≃ ((ι → F) × F) where
  toFun w := (Function.update w.1 i w.2,w.1 i)
  invFun w := (Function.update w.1 i w.2,w.1 i)
  left_inv := by rintro ⟨x,z⟩; simp [Function.update_idem]
  right_inv := by rintro ⟨x,z⟩; simp [Function.update_idem]

theorem expose {S : Finset ι} {i : ι} (fresh : i ∉ S)
    (p : ι → F) (pay : (ι → F) → ℝ) :
    (Fintype.card F : ℝ) * (∑ x, pay (paste S p x)) =
      ∑ z : F, ∑ x, pay (paste (insert i S) (Function.update p i z) x) := by
  have eq (x : ι → F) (z : F) :
      paste S p (Function.update x i z) = paste (insert i S) (Function.update p i z) x := by
    funext j
    by_cases h : j = i
    · subst j; simp [paste,fresh]
    · simp [paste,h]
  have h := Equiv.sum_comp (swap (F := F) i) (fun w => pay (paste S p w.1))
  simp only [Fintype.sum_prod_type,swap,Equiv.coe_fn_mk,eq,sum_const,card_univ,nsmul_eq_mul] at h
  rw [sum_comm,← Finset.mul_sum] at h
  exact h.symm

variable {S : Finset ι} {p : ι → F} {c : ℝ} {pay : (ι → F) → ℝ}

theorem Under.terminal (h : ∀ x, pay (paste S p x) ≤ c) : Under S p c pay := by
  apply le_trans (sum_le_sum (fun x _ => h x))
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem Under.mix {T : Type} (options : Finset T) (weight : T → ℝ)
    (branch : T → (ι → F) → ℝ) (pos : 0 ≤ c)
    (hw : ∀ t ∈ options, 0 ≤ weight t) (budget : ∑ t ∈ options, weight t ≤ 1)
    (ok : ∀ t ∈ options, Under S p c (branch t)) :
    Under S p c (fun x => ∑ t ∈ options, weight t * branch t x) := by
  unfold Under at *
  rw [sum_comm]
  apply le_trans (b := ∑ t ∈ options, weight t * (Fintype.card (ι → F) * c))
  · apply sum_le_sum
    intro t ht
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ok t ht) (hw t ht)
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) budget

theorem Under.reveal [Nonempty F] {i : ι} (fresh : i ∉ S)
    (child : F → (ι → F) → ℝ) (limit : F → ℝ) {factor : ℝ}
    (pos : 0 ≤ factor) (price : factor * ∑ z, limit z ≤ Fintype.card F * c)
    (ok : ∀ z, Under (insert i S) (Function.update p i z) (limit z) (child z)) :
    Under S p c (fun x => factor * child (x i) x) := by
  unfold Under at *
  have eq (z : F) (x : ι → F) :
      paste (insert i S) (Function.update p i z) x i = z := by simp [paste]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card F)
  rw [expose fresh p (fun x => factor * child (x i) x)]
  simp only [eq]
  simp_rw [← mul_sum]
  have le := sum_le_sum (s := univ) (fun z _ => ok z)
  rw [← mul_sum] at le
  apply le_trans (mul_le_mul_of_nonneg_left le pos)
  rw [mul_left_comm factor,mul_left_comm (Fintype.card F : ℝ)]
  exact mul_le_mul_of_nonneg_left price (by positivity)

theorem Under.skip [Nonempty F] {i : ι} (fresh : i ∉ S)
    (child : F → (ι → F) → ℝ)
    (ok : ∀ z, Under (insert i S) (Function.update p i z) c (child z)) :
    Under S p c (fun x => child (x i) x) := by
  simpa only [one_mul] using Under.reveal fresh child (fun _ => c) zero_le_one
    (c := c) (by rw [one_mul,sum_const,card_univ,nsmul_eq_mul]) ok

theorem Under.scale {b r : ℝ} (pos : 0 ≤ r) (le : r*b ≤ c) (ok : Under S p b pay) :
    Under S p c (fun x => r*pay x) := by
  unfold Under at *
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left ok pos)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left le (by positivity)

/-- The discrepancy between the new and old dimensions is charged exactly once. -/
theorem Under.slot {before after free extra : ℕ} {ρ : ℝ} (one : 1 ≤ ρ)
    (bound : extra+after ≤ before+free) (ok : Under S p (ρ^after) pay) :
    Under S p (ρ^before) (fun x => (ρ^extra/ρ^free)*pay x) := by
  have pos : 0 < ρ := lt_of_lt_of_le zero_lt_one one
  apply Under.scale (by positivity) _ ok
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← pow_add,← pow_add]
  exact pow_le_pow_right₀ one bound

theorem Under.tail (h : Under ∅ p 1 pay) (nonneg : ∀ x, 0 ≤ pay x)
    (bad : Finset (ι → F)) (large : ∀ x ∈ bad, (2:ℝ)^280 ≤ pay x) :
    (bad.card : ℝ) * 2^280 ≤ Fintype.card (ι → F) := by
  have hp (x : ι → F) : paste ∅ p x = x := by ext; simp [paste]
  simp only [Under,hp,mul_one] at h
  rw [← nsmul_eq_mul,← sum_const]
  exact le_trans (sum_le_sum large)
    (le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ bad) (fun x _ _ => nonneg x)) h)

variable [Field F] {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]

theorem Under.test {i : ι} (fresh : i ∉ S) {k : ℕ}
    (space : Submodule F W) (eqn : F → W →ₗ[F] F)
    (w : W) (mem : w ∈ space) (poly : Polynomial F)
    (fits : Fits k poly) (nz : poly ≠ 0) (eval : ∀ z, eqn z w = poly.eval z)
    {ρ fee : ℝ} (one : 1 ≤ ρ) (positive : 0 < fee)
    (rate : (Fintype.card F : ℝ) = fee * ρ)
    (child : F → (ι → F) → ℝ)
    (ok : ∀ z, Under (insert i S) (Function.update p i z)
      (ρ ^ finrank F (restrictAt space eqn z)) (child z)) :
    Under S p (ρ ^ finrank F space)
      (fun x => (Fintype.card F / ((k:ℝ)+fee)) * child (x i) x) := by
  apply Under.reveal fresh child _ (by positivity) _ ok
  have h := fresh_sum space eqn w mem poly fits nz eval one fee rate
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

variable {A : Type} [AddCommGroup A] [Module F A] [Fintype A]

omit [FiniteDimensional F W] in
theorem Under.prefix {k : ℕ} (e : Evaluation F A W ι k)
    (I : Finset ι) [Fintype (solutions e.eqn I)] (distinct : Set.InjOn e.x I)
    {ρ : ℝ} (one : 1 ≤ ρ)
    (ok : Under S p (ρ ^ finrank F (solutions e.eqn I)) pay) :
    Under S p (ρ ^ finrank F A) (fun x => (ρ^(e.extra I)/ρ^(k-I.card))*pay x) := by
  apply Under.slot one _ ok
  have residual := e.residual I distinct
  unfold Evaluation.extra
  omega

end
end RadiusShorten
#print axioms RadiusShorten.Under.test
#print axioms RadiusShorten.Under.prefix
#print axioms RadiusShorten.Under.tail

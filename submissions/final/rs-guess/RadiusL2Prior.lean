import RadiusL2Realize

namespace RadiusL2
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {α β ι F : Type}

theorem log_prod (S : Finset α) (f : α → ℝ) (pos : ∀ i ∈ S, 0 < f i) :
    bits (∏ i ∈ S, f i) = ∑ i ∈ S, bits (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [bits_one]
  | @insert a S ha ih =>
    have h := fun i hi => pos i (mem_insert_of_mem hi)
    rw [prod_insert ha,sum_insert ha,bits_mul (pos a (mem_insert_self _ _))
      (prod_pos h),ih h]

structure Prior (α : Type) where
  options : Finset α
  weight : α → ℝ
  pos : ∀ i ∈ options, 0 < weight i
  mass : ∑ i ∈ options, weight i ≤ 1

namespace Prior

def bernoulli (S : Finset α) (q : ℝ) (lo : 0 < q) (hi : q < 1) : Prior (Finset α) where
  options := S.powerset
  weight := fun t => q^t.card*(1-q)^(S.card-t.card)
  pos := by
    intro t _
    have := sub_pos.mpr hi
    positivity
  mass := by rw [sum_pow_mul_eq_add_pow,add_sub_cancel,one_pow]

def restrict (P : Prior α) (S : Finset α) (sub : S ⊆ P.options) : Prior α where
  options := S
  weight := P.weight
  pos := fun i hi => P.pos i (sub hi)
  mass := (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (P.pos i hi).le)).trans P.mass

def pi [Fintype ι] (P : ι → Prior α) : Prior (ι → α) where
  options := Fintype.piFinset (fun i => (P i).options)
  weight := fun f => ∏ i, (P i).weight (f i)
  pos := fun f hf => prod_pos fun i _ => (P i).pos _ (Fintype.mem_piFinset.mp hf i)
  mass := by
    rw [← Finset.prod_univ_sum (fun i => (P i).options) (fun i => (P i).weight)]
    exact prod_le_one₀ (fun i _ => sum_nonneg fun j hj => ((P i).pos j hj).le)
      (fun i _ => (P i).mass)

def eval (P : Prior α) (f : α → β → ℝ) (x : β) := ∑ a ∈ P.options, P.weight a*f a x

theorem nonneg (P : Prior α) {f : α → β → ℝ} {x : β}
    (h : ∀ a ∈ P.options, 0 ≤ f a x) : 0 ≤ P.eval f x :=
  sum_nonneg fun a ha => mul_nonneg (P.pos a ha).le (h a ha)

theorem under [Fintype ι] [Fintype F] [Zero F] (P : Prior α) {f : α → (ι → F) → ℝ}
    (h : ∀ a ∈ P.options, Under ∅ 0 1 (f a)) : Under ∅ 0 1 (P.eval f) :=
  Under.mix P.options P.weight f zero_le_one (fun a ha => (P.pos a ha).le) P.mass h

theorem lower (P : Prior α) {f : α → β → ℝ} {x : β} {S : Finset α}
    (sub : S ⊆ P.options) (nn : ∀ a ∈ P.options, 0 ≤ f a x)
    (g : α → ℝ) (le : ∀ i ∈ S, g i ≤ P.weight i*f i x) :
    ∑ i ∈ S, g i ≤ P.eval f x :=
  (sum_le_sum le).trans (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => mul_nonneg (P.pos i hi).le (nn i hi)))

end Prior
end
end RadiusL2

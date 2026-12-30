import RadiusL2List

namespace RadiusL2
open Finset
open scoped Classical
noncomputable section

variable (V ι F : Type) [Fintype ι] [Field F] [Fintype F] [AddCommGroup V] [Module F V]

def runs (T : Trial) := univ.filter fun x : ι → F => Run V T x
def Rare (T : Trial) :=
  ((runs V ι F T).card : ℝ) * 2^280 ≤ (Fintype.card (ι → F):ℝ)

variable [Fintype V]
def failures := univ.filter fun x : ι → F =>
  ∃ (D : Finset ι) (table : ι → V), Set.InjOn x (D : Set ι) ∧
    2^76 < (candidates univ x D table).card

/-- Conditional reduction. The band inequalities and the per-trial
rank experiments are separate obligations. -/
theorem list_probability {τ : Type} [Fintype τ] {T : τ → Trial}
    (n : Fintype.card ι = 2752512) (cover : Cover T)
    (rare : ∀ t, Rare V ι F (T t)) :
    ((failures V ι F).card : ℝ)*2^280 ≤ Fintype.card τ*(Fintype.card (ι → F):ℝ) := by
  let E := fun t => runs V ι F (T t)
  have sub : failures V ι F ⊆ univ.biUnion E := by
    intro x hx
    obtain ⟨D,t,distinct,h⟩ := (mem_filter.mp hx).2
    by_contra he
    have safe (a : τ) : ¬ Run V (T a) x := fun run =>
      he (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,run⟩⟩)
    exact h.not_ge (list_size cover n safe univ D distinct t)
  have h := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^280)).trans
  rw [sum_mul]
  have bound := sum_le_sum (s:=univ) (fun t _ => rare t)
  simpa only [sum_const,nsmul_eq_mul,card_univ] using bound

end
end RadiusL2
#print axioms RadiusL2.list_probability

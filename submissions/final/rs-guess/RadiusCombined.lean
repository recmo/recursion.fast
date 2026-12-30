import RadiusPairList
import RadiusL2Final

namespace RadiusCombined
open Finset
open scoped Classical
noncomputable section

variable {Ω A : Type} [Fintype Ω] [Fintype A]

def event (x : Ω → A) (s : Finset A) := univ.filter (fun w => x w ∈ s)

/-- Uniformity of the entire array in a layer. No independence across layers. -/
def Uniform (x : Ω → A) :=
  ∀ a, (univ.filter fun w => x w = a).card * Fintype.card A = Fintype.card Ω

theorem transfer {x : Ω → A} (h : Uniform x) {s : Finset A} {k : ℝ}
    (b : (s.card:ℝ)*2^280 ≤ k*Fintype.card A) :
    ((event x s).card:ℝ)*2^280 ≤ k*Fintype.card Ω := by
  by_cases ne : Nonempty A
  · have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    let fiber := fun a => univ.filter fun w => x w = a
    have sub : event x s ⊆ s.biUnion fiber := by
      intro w hw
      exact mem_biUnion.mpr ⟨x w,(mem_filter.mp hw).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have bound := Nat.mul_le_mul_right (Fintype.card A) ((card_le_card sub).trans card_biUnion_le)
    rw [sum_mul] at bound
    have eq (a : A) : (fiber a).card*Fintype.card A = Fintype.card Ω := h a
    simp only [eq,sum_const,nsmul_eq_mul] at bound
    have g : ((event x s).card:ℝ)*Fintype.card A ≤ (s.card:ℝ)*Fintype.card Ω := by
      exact_mod_cast bound
    apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [mul_le_mul_of_nonneg_right g (by norm_num : (0:ℝ) ≤ 2^280),
      mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) (Fintype.card Ω))]
  · have : IsEmpty Ω := ⟨fun w => ne ⟨x w⟩⟩
    simp [event]

variable {ι₀ ι₁ ι₂ F V : Type} [Fintype ι₀] [Fintype ι₁] [Fintype ι₂]
    [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

variable (V) in
theorem list_probability
    (n₀ : Fintype.card ι₀ = 12582912) (n₁ : Fintype.card ι₁ = 6029312)
    (n₂ : Fintype.card ι₂ = 2490368) (field : Fintype.card F = 2^64)
    {x : Ω → ι₀ → F} {y : Ω → ι₁ → F} {z : Ω → ι₂ → F}
    (hx : Uniform x) (hy : Uniform y) (hz : Uniform z) :
    (((event x (RadiusWitness0.failures V ι₀ F) ∪ event y (RadiusWitness1.failures V ι₁ F) ∪
      event z (RadiusL2.failures V ι₂ F)).card:ℝ)*2^280 ≤ 1267*Fintype.card Ω) := by
  have a := transfer hx (RadiusWitness0.list_probability (V:=V) n₀ field)
  have b := transfer hy (RadiusWitness1.list_probability (V:=V) n₁ field)
  have c := transfer hz (RadiusL2.list_probability_590 (V:=V) (by omega : Fintype.card ι₂ ≤ 2752512) field)
  have u (A B C : Finset Ω) :
      ((A ∪ B ∪ C).card:ℝ)*2^280 ≤ (A.card:ℝ)*2^280+B.card*2^280+C.card*2^280 := by
    rw [← add_mul,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_union_le (A ∪ B) C).trans (Nat.add_le_add_right (card_union_le A B) _)
  apply (u _ _ _).trans
  linarith only [a,b,c]

end
end RadiusCombined
#print axioms RadiusCombined.list_probability

import RadiusL2Restrict
import RadiusL2Narrow
import RadiusL2Wide

namespace RadiusL2
open Finset
open scoped Classical
noncomputable section

variable {ι F V : Type} [Fintype ι] [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V]

/-- Every distinct subdomain and received word, including those chosen after
the draws, are covered by the same exceptional set. -/
theorem list_probability_590 (n : Fintype.card ι ≤ 2752512) (field : Fintype.card F = 2^64) :
    ((failures V ι F).card : ℝ)*2^280 ≤ 326*(Fintype.card (ι → F):ℝ) :=
  restrict_probability (J:=Fin (2752512-Fintype.card ι))
    (Numeric.regions Numeric.narrow Numeric.wide
      (by rw [Fintype.card_sum,Fintype.card_fin]; omega) field)

theorem list_size_590 {x : ι → F} (safe : x ∉ failures V ι F)
    (D : Finset ι) (distinct : Set.InjOn x (D : Set ι)) (table : ι → V) :
    (candidates univ x D table).card ≤ 2^76 := by
  by_contra! h
  exact safe (mem_filter.mpr ⟨mem_univ _,D,table,distinct,h⟩)

end
end RadiusL2
#print axioms RadiusL2.list_probability_590
#print axioms RadiusL2.list_size_590

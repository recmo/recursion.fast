import RadiusL2Probability

namespace RadiusL2
open Finset
open scoped Classical
noncomputable section

variable {ι J F V : Type} [Fintype ι] [Fintype J] [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V]
local instance (priority := high) sumDecidable (A B : Type) : DecidableEq (A ⊕ B) := Classical.typeDecidableEq _

/-- Every extension of a bad array is bad. Keep the same marked sites. -/
theorem extend_failure {x : ι → F} (h : x ∈ failures V ι F) (y : J → F) :
    Sum.elim x y ∈ failures V (ι ⊕ J) F := by
  obtain ⟨D,t,distinct,many⟩ := (mem_filter.mp h).2
  let e : ι ↪ ι ⊕ J := ⟨Sum.inl,Sum.inl_injective⟩
  let u := Sum.elim t (fun _ : J => (0:V))
  refine mem_filter.mpr ⟨mem_univ _,D.map e,u,?_,many.trans_le (card_le_card ?_)⟩
  · intro a ha b hb eq
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (show a ∈ D.map e from ha)
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (show b ∈ D.map e from hb)
    exact congrArg e (distinct hi hj eq)
  · intro f hf
    have size := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _,size.trans ?_⟩
    rw [← card_map (f:=e)]
    apply card_le_card
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    obtain ⟨hi,mark⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_map.mpr ⟨i,hi,rfl⟩,mark⟩

theorem restrict_probability (full :
    ((failures V (ι ⊕ J) F).card:ℝ)*2^280 ≤ 326*(Fintype.card (ι ⊕ J → F):ℝ)) :
    ((failures V ι F).card:ℝ)*2^280 ≤ 326*(Fintype.card (ι → F):ℝ) := by
  let e := Equiv.sumArrowEquivProdArrow ι J F
  have sub : ((failures V ι F) ×ˢ (univ : Finset (J → F))).map e.symm.toEmbedding ⊆
      failures V (ι ⊕ J) F := by
    intro z hz
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_map.mp hz
    exact extend_failure (mem_product.mp h).1 y
  have low := card_le_card sub
  rw [card_map,card_product,card_univ] at low
  rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul] at full
  have g := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr low)
    (by norm_num : (0:ℝ) ≤ 2^280)
  rw [Nat.cast_mul] at g
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast Fintype.card_pos :
    (0:ℝ) < Fintype.card (J → F))).mp
  linarith only [g,full]

end
end RadiusL2
#print axioms RadiusL2.restrict_probability

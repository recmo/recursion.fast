import Vector76

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Balanced Finset LeanVM.Parameters
open Trial.Entry.Opening.Trace.Domain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 135000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem field_card : Fintype.card K = 2^64 := by
  rw [Fintype.card_congr BF64.equivFin,Fintype.card_fin]

def wordField : Word ≃ K := by
  let e : Word ≃ Fin (2^64) := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  let _ : Fintype Word := Fintype.ofEquiv _ e.symm
  exact Equiv.ofBijective wK ((Fintype.bijective_iff_injective_and_card wK).mpr
    ⟨fun _ _ h => wK_inj.mp h, by rw [Fintype.card_congr e,Fintype.card_fin,field_card]⟩)

def wordsK (l : Fin 3) : Block l [] ≃ (Position l → K) :=
  (iid l).trans ((Equiv.refl _).arrowCongr wordField)

def exceptions (n d m b : Nat) := univ.filter (over (n := n) d m b)

def radius (n d m b p : Nat) :=
  (exceptions n d m b).card * 2^280 ≤ p * Fintype.card (Fin n → K)

def large (l : Fin 3) (d m b : Nat) :=
  univ.filter fun z => Marked (iid l z) d m b

theorem large_bound {l : Fin 3} {d m b p : Nat}
    (h : radius (domainSize l) d m b p) :
    (large l d m b).card * 2^280 ≤ p * Fintype.card (Block l []) := by
  have sub : (large l d m b).map (wordsK l).toEmbedding ⊆ exceptions (domainSize l) d m b := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    exact mem_filter.mpr ⟨mem_univ _,marked_over (mem_filter.mp hz).2⟩
  rw [← card_map (f := (wordsK l).toEmbedding), Fintype.card_congr (wordsK l)]
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans h

attribute [local irreducible] iid Marked large three radius
set_option linter.constructorNameAsVariable false
private theorem total_price {a b c x y z : Nat}
    (h₀ : a * 2^280 ≤ 527*x) (h₁ : b * 2^280 ≤ 294*y) (h₂ : c * 2^280 ≤ 326*z) :
    (a * (y*z) + x * (b*z) + x * (y*c)) * 2^280 ≤ 1309 * (x * (y*z)) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (by decide : 1147 ≤ 1309))
  convert Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right (y*z) h₀)
    (Nat.mul_le_mul_right (x*z) h₁)) (Nat.mul_le_mul_right (x*y) h₂) using 1 <;> ring

private theorem weighted_three (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L))
    (ha : a.card * 2^280 ≤ 527 * Fintype.card (Block 0 L))
    (hb : b.card * 2^280 ≤ 294 * Fintype.card (Block 1 L))
    (hc : c.card * 2^280 ≤ 326 * Fintype.card (Block 2 L)) :
    (three L a b c).card * 2^280 ≤ 1309 * Fintype.card (Completion L) := by
  unfold three
  refine le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  simp only [card_product,card_univ,Fintype.card_prod]
  exact total_price ha hb hc

theorem list_price
    (first : radius 12582912 24837 69000 80 527)
    (mid : radius 6029312 1555 6000 77 294)
    (last : radius 2490368 100 590 76 326) : ListPrice := by
  let a := large 0 24837 69000 80
  let b := large 1 1555 6000 77
  let c := large 2 100 590 76
  have sub : marked ⊆ three [] a b c := by
    intro t h
    simp only [marked,three,a,b,c,large,mem_union,mem_product,mem_univ,mem_filter,true_and,and_true,or_assoc] at h ⊢
    exact h
  unfold ListPrice
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card sub)) ?_
  exact weighted_three [] a b c (@large_bound 0 24837 69000 80 527 first)
    (@large_bound 1 1555 6000 77 294 mid) (@large_bound 2 100 590 76 326 last)

end
end Packed674.Opening76Domain

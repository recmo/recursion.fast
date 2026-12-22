import PackedCompletion
import PackedCoefficients

namespace Lvm6.Balanced.PackedTable
open RecursionFast Lvm Lvm.X LeanVM.Parameters Polynomial Finset Packed674
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Adaptive.DensePruning LatePoint
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 5000

-- The marked-family theorem indexes lanes by Boolean strings. A
-- four-bit string is one of the sixteen packed extension elements.
def laneIndex : (Fin 4 → Bool) ≃ Fin 16 :=
  LeanVM.Protocol.Whir.bitsEquiv 4

def matchesAt {k : Fin 3} (x : Position k → Word) (rows : Position k → ByteArray)
    (P : Fin 16 → E2[X]) : Finset (Position k) :=
  univ.filter fun i => ∀ b, (P b).eval (embed (x i)) = Recovery.values rows b i

theorem packed_list {k : Fin 3} {x : Position k → Word} (hm : ¬ MarkedFamily x)
    (hr : ¬ Repeats 16 x) (rows : Position k → ByteArray)
    (C : Finset (Fin 16 → E2[X]))
    (good : ∀ P ∈ C, DegLE (Recovery.degree k) P ∧
      agreement k + 15 ≤ (matchesAt x rows P).card) :
    C.card ≤ 2^listBits k := by
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Label k) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  let P : Label k ↪ Tup E2 4 :=
    ⟨fun t b => (pick t).val (laneIndex b),by
      intro i j e
      apply pick.injective
      apply Subtype.ext
      funext a
      obtain ⟨b,rfl⟩ := laneIndex.surjective a
      exact congrFun e b⟩
  let A (t : Label k) := matchesAt x rows (pick t).val
  have large (t : Label k) : agreement k ≤ (A t \ redundant x).card := by
    have hu := agreement_allowance x hr (A t)
    have hl : agreement k + 15 ≤ (A t).card := (good _ (pick t).property).2
    omega
  choose S sub count using fun t => exists_subset_card_eq (large t)
  apply hm
  refine ⟨4,by decide,P,fun b i => Recovery.values rows (laneIndex b) i,
    univ \ redundant x,S,?_,?_⟩
  · intro i hi j hj
    exact representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
  · intro t
    refine ⟨fun b => (good _ (pick t).property).1 (laneIndex b),?_,count t,?_⟩
    · exact (sub t).trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    · intro i hi b
      exact (mem_filter.mp (mem_sdiff.mp (sub t hi)).1).2 (laneIndex b)

attribute [local irreducible] risk
set_option linter.constructorNameAsVariable false in
theorem logged_lists {L : Log} (h : risk L < 1) :
    ∃ x : ∀ k, Position k → Word,
      (∀ k, ¬ Repeats 16 (x k)) ∧ (∀ k, ¬ MarkedFamily (x k)) ∧
      (∀ l : Layer, ∀ k : Fin 3, k.val = l.idx → ∀ i : Position k, ∀ v,
        (l.point i.val).runLog L = some v → (x k i).toNat = v) ∧
      ∀ k (rows : Position k → ByteArray) (C : Finset (Fin 16 → E2[X])),
        (∀ P ∈ C, DegLE (Recovery.degree k) P ∧
          agreement k + 15 ≤ (matchesAt (x k) rows P).card) → C.card ≤ 2^listBits k := by
  obtain ⟨z,hz,read⟩ := good_completion (L := L) h
  exact ⟨fun k => iid k (block k z),fun k => (hz k).2,fun k => (hz k).1,read,
    fun k => packed_list (hz k).1 (hz k).2⟩

end
end Lvm6.Balanced.PackedTable

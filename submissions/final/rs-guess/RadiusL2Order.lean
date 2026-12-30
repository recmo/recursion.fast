import RadiusL2Frame

namespace RadiusL2.Frame
open Finset Module RadiusShorten Polynomial
open scoped Classical
noncomputable section

variable {ι F : Type} [Field F] {t k : ℕ} (A : Frame ι t)

def outgoing (j : Fin t) := (A.H j).filter fun i => ∃ a < j, i ∈ A.H a
def newSites (j : Fin t) := A.H j \ A.outgoing j

theorem order (p : ι → F) (inj : ∀ j, Set.InjOn p (A.H j)) (k : ℕ) :
    finrank F (A.space k p) ≤ ∑ j, freedom k A.outgoing j := by
  apply triangular A.outgoing p
  · exact fun j => (inj j).mono (filter_subset _ _)
  · intro w hw j hj
    rw [show j = A.first from Fin.ext hj]
    exact hw.1
  intro w hw j i hi
  obtain ⟨hit,a,ha,ha'⟩ := mem_filter.mp hi
  exact ⟨a,ha,hw.2 j a i hit ha'⟩

theorem earlier {a j : Fin t} (ha : a < j) : Disjoint (A.newSites a) (A.newSites j) := by
  apply disjoint_left.mpr
  intro i hi hj
  have e := mem_sdiff.mp hj
  exact e.2 (mem_filter.mpr ⟨e.1,a,ha,(mem_sdiff.mp hi).1⟩)

theorem new_bound (S : Finset ι) (sub : ∀ j, A.H j ⊆ S) :
    (∑ j, (A.newSites j).card) ≤ S.card := by
  have dis : Set.PairwiseDisjoint (univ : Finset (Fin t)) A.newSites := by
    intro a _ b _ ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact A.earlier h
    exact (A.earlier h).symm
  rw [← card_biUnion dis]
  apply card_le_card
  intro i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact sub j (mem_sdiff.mp hj).1

theorem interpolate (S : Finset ι) (sub : ∀ j, A.H j ⊆ S)
    (size : ∀ j, (A.H j).card = k) :
    (∑ j, freedom k A.outgoing j) ≤ S.card-k := by
  have e (j) : freedom k A.outgoing j + (if j = A.first then k else 0) =
      (A.newSites j).card := by
    rw [newSites,card_sdiff_of_subset (show A.outgoing j ⊆ A.H j from filter_subset _ _),
      size,freedom]
    by_cases h : j = A.first
    · subst j
      have empty : A.outgoing A.first = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨_,a,ha,_⟩ := mem_filter.mp hi
        exact Nat.not_lt_zero a.val ha
      rw [empty]
      simp [first]
    have hn : j.val ≠ 0 := fun e => h (Fin.ext e)
    simp [hn,h]
  have b := A.new_bound S sub
  simp_rw [← e] at b
  rw [sum_add_distrib] at b
  simp only [sum_ite_eq',mem_univ,ite_true] at b
  omega

end
end RadiusL2.Frame
#print axioms RadiusL2.Frame.interpolate

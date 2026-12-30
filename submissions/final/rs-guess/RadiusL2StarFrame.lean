import RadiusL2StarLaw

namespace RadiusL2.Stars
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ} (P : Stars t)

def frame (pat : ι → Choice t) : Frame ι t where
  ht := P.ht
  H := fun a => univ.filter (fun i => a ∈ mask (pat i))
  D := univ.filter (fun i => testSet (pat i) ≠ ∅)
  left := fun i => (PairPrior.pick P.ht (testSet (pat i))).1
  right := fun i => (PairPrior.pick P.ht (testSet (pat i))).2
  dis := by
    intro a
    apply disjoint_left.mpr
    intro i hi hj
    have e := (mem_filter.mp hi).2
    have h := (mem_filter.mp hj).2
    cases z : pat i <;> simp [z,mask,testSet] at e h

theorem slots (pat : ι → Choice t) (i : ι) :
    (P.frame pat).slots i = mask (pat i) := by
  ext a
  simp [Frame.slots,frame]

variable {α V F : Type} [Field F] [AddCommGroup V] [Module F V]
  {s : α → Finset ι} {xs : List α} {S : Finset ι} {pat : ι → Choice t}
  (R : Record s xs t) (valid : ∀ i, pat i ∈ good (i ∈ S) (R.atSite i))
include valid

theorem marked (a : Fin t) :
    (P.frame pat).H a ⊆ s (R.label a) ∩ S := by
  intro i hi
  have e := good_mask (valid i) a (mem_filter.mp hi).2
  exact mem_inter.mpr ⟨R.sub a (mem_filter.mp e.2).2,e.1⟩

theorem occurs {x : ι → F} {f : α → Fin 101 → V} (ok : Agrees x s f) :
    (P.frame pat).occurs V 101 x := by
  apply R.realize ok _ (fun a => (P.marked R valid a).trans inter_subset_left)
  intro i hi
  obtain ⟨sub,size⟩ := good_pair (valid i) (mem_filter.mp hi).2
  have g := PairPrior.pick_spec P.ht _ size
  exact ⟨g.1,sub g.2.1,sub g.2.2⟩

def excess (s : α → Finset ι) (S : Finset ι) (u : α) := (s u ∩ S).card - 101

theorem dimension :
    (∑ j, freedom 101 (P.frame pat).outgoing j) + (∑ i, ((mask (pat i)).card-1)) ≤
      (t-1)*101 + ∑ j, excess s S (R.label j) := by
  let A := P.frame pat
  have edges := A.edges
  simp_rw [show ∀ i, A.slots i = mask (pat i) from P.slots pat] at edges
  rw [← edges]
  have point (j) : (A.outgoing j).card ≤ min 101 (A.outgoing j).card + excess s S (R.label j) := by
    have e := card_le_card ((show A.outgoing j ⊆ A.H j from filter_subset _ _).trans
      (P.marked R valid j))
    unfold excess
    omega
  have sum := sum_le_sum (s:=univ) (fun j _ => point j)
  rw [sum_add_distrib] at sum
  have dim := A.dimension 101
  change (∑ j, freedom 101 A.outgoing j) + _ ≤ _
  omega

end
end RadiusL2.Stars
#print axioms RadiusL2.Stars.dimension

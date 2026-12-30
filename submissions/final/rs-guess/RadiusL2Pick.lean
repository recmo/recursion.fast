import RadiusL2PairPrior

namespace RadiusL2.PairPrior
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : ℕ} (P : PairPrior t)

def pick (ht : 0 < t) (I : Finset (Fin t)) : Fin t × Fin t :=
  if h : I.card = 2 then
    let a := (card_eq_two.mp h).choose
    (a,(card_eq_two.mp h).choose_spec.choose)
  else (⟨0,ht⟩,⟨0,ht⟩)

theorem pick_spec (ht : 0 < t) (I : Finset (Fin t)) (h : I.card = 2) :
    (pick ht I).1 ≠ (pick ht I).2 ∧ (pick ht I).1 ∈ I ∧ (pick ht I).2 ∈ I := by
  let a := (card_eq_two.mp h).choose
  let b := (card_eq_two.mp h).choose_spec.choose
  have e : a ≠ b ∧ I = {a,b} := (card_eq_two.mp h).choose_spec.choose_spec
  simp only [pick,h,dite_true]
  change a ≠ b ∧ a ∈ I ∧ b ∈ I
  exact ⟨e.1,by rw [e.2]; simp,by rw [e.2]; simp⟩

def frame (S : Finset ι) (H : Fin t → Finset ι) (sub : ∀ a, H a ⊆ S)
    (pat : ι → Finset (Fin t)) : Frame ι t where
  ht := P.ht
  H := H
  D := univ.filter (fun i => i ∉ S ∧ pat i ≠ ∅)
  left := fun i => (pick P.ht (pat i)).1
  right := fun i => (pick P.ht (pat i)).2
  dis := fun a => disjoint_left.mpr fun _ hi e => (mem_filter.mp e).2.1 (sub a hi)

variable {α V F : Type} [Field F] [AddCommGroup V] [Module F V]
  {s : α → Finset ι} {xs : List α}

theorem occurs (R : Record s xs t) {x : ι → F} {f : α → Fin 101 → V} (ok : Agrees x s f)
    {S : Finset ι} {H : Fin t → Finset ι} (sub : ∀ a, H a ⊆ S)
    (inside : ∀ a, H a ⊆ s (R.label a))
    {pat : ι → Finset (Fin t)} (valid : ∀ i, pat i ∈ allowed (i ∈ S) (R.atSite i)) :
    (P.frame S H sub pat).occurs V 101 x := by
  apply R.realize ok _ inside
  intro i hi
  have h : i ∉ S ∧ pat i ≠ ∅ := (mem_filter.mp hi).2
  have e := valid i
  unfold allowed at e
  split at e
  · exact (h.2 (mem_singleton.mp e)).elim
  obtain ⟨small,size⟩ := mem_powersetCard.mp e
  have g := pick_spec P.ht (pat i) size
  exact ⟨g.1,small g.2.1,small g.2.2⟩

theorem powers {S : Finset ι} {H : Fin t → Finset ι} (sub : ∀ a, H a ⊆ S)
    (J : ι → Finset (Fin t)) {pat : ι → Finset (Fin t)}
    (valid : ∀ i, pat i ∈ allowed (i ∈ S) (J i)) (g : ℝ) :
    g^(P.frame S H sub pat).D.card = ∏ i, if pat i = ∅ then 1 else g := by
  have e : (P.frame S H sub pat).D = univ.filter (fun i => pat i ≠ ∅) := by
    ext i
    simp only [frame,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp fun ne hi => ne (by simpa [allowed,hi] using valid i)
  rw [e,← prod_const,prod_filter]
  simp

end
end RadiusL2.PairPrior
#print axioms RadiusL2.PairPrior.occurs

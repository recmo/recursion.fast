import RadiusL2Record

namespace RadiusL2.Record
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {α ι V F : Type} [Field F] [AddCommGroup V] [Module F V] {t k : ℕ}
    {s : α → Finset ι} {xs : List α} (R : Record s xs t)

theorem realize {x : ι → F} {f : α → Fin k → V} (ok : Agrees x s f)
    (A : Frame ι t) (inside : ∀ a, A.H a ⊆ s (R.label a))
    (pairs : ∀ i ∈ A.D, A.left i ≠ A.right i ∧
      A.left i ∈ R.atSite i ∧ A.right i ∈ R.atSite i) :
    A.occurs V k x := by
  refine ⟨?_,fun a => f (R.label a),?_,?_⟩
  · intro a
    apply ok.distinct.mono
    exact fun _ hi => ⟨R.label a,inside a hi⟩
  · intro a b i ha hb
    exact ok.common _ _ _ (inside a ha) (inside b hb)
  intro i hi
  obtain ⟨ne,left,right⟩ := pairs i hi
  have ha := (mem_filter.mp left).2
  have hb := (mem_filter.mp right).2
  exact ⟨fun e => R.separate _ _ ne i ha hb (ok.inj e),
    ok.common _ _ _ (R.sub _ ha) (R.sub _ hb)⟩

def choices (s : α → Finset ι) (S : Finset ι) (k : ℕ) (u : α) :=
  (s u ∩ S).powersetCard k

theorem credit_count (S : Finset ι) :
    (xs.map (Selection.credit (s:=s) S)).sum =
      ∑ a, bits ((choices s S 101 (R.label a)).card) := by
  rw [← R.total]
  simp [choices,Selection.credit]

theorem choices_ok {S : Finset ι} {H : Fin t → Finset ι}
    (good : ∀ a, H a ∈ choices s S k (R.label a)) :
    (∀ a, H a ⊆ s (R.label a)) ∧ (∀ a, H a ⊆ S) ∧ (∀ a, (H a).card = k) := by
  have h (a) := mem_powersetCard.mp (good a)
  exact ⟨fun a => (h a).1.trans inter_subset_left,
    fun a => (h a).1.trans inter_subset_right, fun a => (h a).2⟩

end
end RadiusL2.Record
#print axioms RadiusL2.Record.realize

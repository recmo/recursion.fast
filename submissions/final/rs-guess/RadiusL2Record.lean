import RadiusL2Edges
import Mathlib.Algebra.BigOperators.Fin

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {α ι : Type} {t : ℕ}

structure Record (s : α → Finset ι) (xs : List α) (t : ℕ) where
  label : Fin t → α
  marks : Fin t → Finset ι
  mem : ∀ j, label j ∈ xs
  sub : ∀ j, marks j ⊆ s (label j)
  separate : ∀ a b, a ≠ b → ∀ i ∈ marks a, i ∈ marks b → label a ≠ label b
  counts : ∀ i, ∑ j, (if i ∈ marks j then 1 else 0) = Deletion.count (retain s xs) i
  total : ∀ g : α → ℝ, (∑ j, g (label j)) = (xs.map g).sum

theorem record_exists (s : α → Finset ι) (xs : List α) (len : xs.length = t) :
    Nonempty (Record s xs t) := by
  induction xs generalizing t with
  | nil =>
    subst t
    exact ⟨{ label := Fin.elim0, marks := Fin.elim0,
             mem := fun j => Fin.elim0 j, sub := fun j => Fin.elim0 j,
             separate := fun j => Fin.elim0 j, counts := by simp [retain,Deletion.count],
             total := by simp }⟩
  | cons u xs ih =>
    subst t
    rw [List.length_cons]
    obtain ⟨R⟩ := ih rfl
    let H := if u ∈ xs then (∅ : Finset ι) else s u
    have ne (i : ι) (hi : i ∈ H) (j) : u ≠ R.label j := by
      intro e
      have h : u ∈ xs := e.symm ▸ R.mem j
      simp [H,h] at hi
    refine ⟨{ label := Fin.cons u R.label, marks := Fin.cons H R.marks,
              mem := ?_, sub := ?_, separate := ?_, counts := ?_, total := ?_ }⟩
    · intro a
      cases a using Fin.cases <;> simp [R.mem]
    · intro a
      cases a using Fin.cases
      · by_cases h : u ∈ xs <;> simp [H,h]
      simpa using R.sub _
    · intro a b hab i hi hj
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ] at *
      · exact (hab rfl).elim
      · exact ne i hi _
      · exact (ne i hj _).symm
      exact R.separate _ _ (fun h => hab (congrArg Fin.succ h)) i hi hj
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,R.counts,retain,Deletion.count,H]
      omega
    intro g
    rw [Fin.sum_univ_succ]
    simp [R.total]

variable {s : α → Finset ι} {xs : List α}

def Record.atSite (R : Record s xs t) (i : ι) := univ.filter fun j => i ∈ R.marks j

theorem Record.card_at (R : Record s xs t) (i : ι) :
    (R.atSite i).card = Deletion.count (retain s xs) i := by
  simpa [atSite] using R.counts i

end
end RadiusL2
#print axioms RadiusL2.record_exists

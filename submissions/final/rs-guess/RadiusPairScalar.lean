import RadiusPairLimit
import RadiusIncome

namespace RadiusHistory.AuxDebit.PairCheck
open Finset Polynomial RadiusShorten
open scoped Classical
noncomputable section

variable {ι F : Type} [Fintype ι] [Field F] {tab k m n L bits gap : ℕ} {bs : List Book}

def TrialBound (x : ι → F) (k m : ℕ) (bs : List Book) :=
  ∀ {α : Type} [Fintype α] (P : Maximum α ι) (f : α → Fin k → F),
    Agrees x P.s f → P.m = m → (∀ u, P.w u ≤ 1/(2^48:ℝ)) →
      ∀ B ∈ bs, ∀ r ∈ B.trials, r.score P (k/(m:ℝ)) ≤ 0

theorem scalar_limit (test : Threshold k m n L bits) (route : Route tab k m n L 2 bs)
    (htab : validTable tab L 1025 = true) (sites : Fintype.card ι = n)
    (length : k+gap = m) (x : ι → F)
    (upper : TrialBound x k m bs) : AuxBound x univ k gap bits := by
  intro E _ inj z ps good
  let α := {p // p ∈ ps}
  have degree (p : α) : p.val ∈ degreeLT F k := by
    by_cases zero : p.val = 0
    · rw [zero]; exact Submodule.zero_mem _
    exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt zero).mp
      ((good p.val p.property).1.resolve_left zero))
  let f := fun p : α => degreeLTEquiv F k ⟨p.val,degree p⟩
  have evalEq (p : α) (a : F) : vectorEval (f p) a = p.val.eval a := by
    rw [eval_eq_sum_degreeLTEquiv (degree p) a]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have chooseMarks (p : α) : ∃ s ⊆ hits x z E p.val, s.card = m :=
    exists_subset_card_eq (length.ge.trans (good p.val p.property).2)
  choose s sub size using chooseMarks
  have ok : Agrees x s f := by
    refine ⟨fun _ _ h => Subtype.ext (congrArg (fun q : degreeLT F k => q.val)
      ((degreeLTEquiv F k).injective h)),?_,?_⟩
    · apply inj.mono
      rintro j ⟨p,hp⟩
      exact (mem_filter.mp (sub p hp)).1
    intro p q j hp hq
    rw [evalEq,evalEq,(mem_filter.mp (sub p hp)).2,(mem_filter.mp (sub q hq)).2]
  have bound : Fintype.card α ≤ 2^bits := by
    apply limit s test route htab sites size ok.overlap
    intro β _ e he P eq count atom
    apply upper P (f ∘ e) _ count atom
    rw [eq]
    exact ok.restrict e he
  simpa [α] using bound

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.scalar_limit

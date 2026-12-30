import RadiusPairCompare

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

variable {α ι β : Type} [Fintype α] [Fintype ι]
    (P : Maximum α ι) (w : Row) (T : Floor.Table (P.polynomial.law.eta/4))
    (I : Finset β) (o : β → Offer) (q : β → Trial)
    (v : Cell.Dual) (ρ a δ : ℝ)

/-- Empty catalogs exclude the crossing by the same argument. -/
theorem row_result (checkedRow : w.Passes T.word)
    (ok : Matches w I o q v ρ a δ T.zero)
    (side : ∀ i ∈ I, (o i).t = w.c ∨ w.b ≤ (o i).t)
    (lt : w.c < w.b ∨ I = ∅)
    (pos : 0 ≤ ρ) (size : ρ * Fintype.card ι ≤ P.m)
    (frequency : avg P.p P.polynomial.law.y ≤ a)
    (hc : avg P.p (P.polynomial.law.tail w.c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail w.b 2) ∨ (I = ∅ ∧ v.l = 0))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2) :
    ∃ i ∈ I, 0 < earned P a (q i) := by
  obtain ⟨A⟩ := select P w checkedRow
  have dataOK (i) (hi : i ∈ I) :
      ((q i).t = w.c ∨ w.b ≤ (q i).t) ∧
        0 ≤ (q i).R ∧ 0 ≤ (q i).V ∧ 0 ≤ (q i).J := by
    obtain ⟨ht,r,u,j⟩ := (ok.entries i hi).2
    rw [ht,r,u,j]
    exact ⟨side i hi,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  refine winner P w T A a δ v ρ I q pos size (ok.slope ▸ Nat.cast_nonneg _)
    frequency ok.order.1 lt (fun i hi => ⟨(dataOK i hi).1,(dataOK i hi).2.2.2⟩)
    hc hb hδ cost ?_
  intro j hj
  change 0 < P.polynomial.law.y j / (P.m:ℝ) at hj
  have hy : 0 < P.polynomial.law.y j := lt_of_not_ge fun h =>
    hj.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
  rw [expand P w T A a δ I q j hy ok.order.1 lt dataOK]
  exact compare_income T w _ _ I o q v ρ a δ _ (A.order j).le (A.cap j) hy ok

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.row_result

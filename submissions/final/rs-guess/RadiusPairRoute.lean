import RadiusPairUnround

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

/-- The last row has no trials and needs no lower bound on the late mean. -/
def Route (tab k m n L : ℕ) : ℕ → List Book → Prop
  | _, [] => False
  | c, B :: rest =>
    B.k = k ∧ B.m = m ∧ B.n = n ∧ B.L = L ∧ B.c = c ∧
    B.valid = true ∧ (B.row tab).Passes tab ∧
    ((B.trials = [] ∧ B.v.l = 0) ∨ Route tab k m n L B.b rest)

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)
    {tab k m n L : ℕ}

def Wins (P : Maximum α ι) (k m : ℕ) (bs : List Book) :=
  ∃ B ∈ bs, ∃ r ∈ B.trials, 0 < r.score P (k/(m:ℝ))

theorem follow (htab : validTable tab L 1025 = true)
    (eta : P.polynomial.law.eta ≤ 1/(L:ℝ))
    (size : m/(n:ℝ) * Fintype.card ι ≤ P.m)
    (frequency : avg P.p P.polynomial.law.y ≤ k/(m:ℝ))
    (bs : List Book) (c : ℕ) (route : Route tab k m n L c bs)
    (hc : avg P.p (P.polynomial.law.tail c 2) ≤ k/(m:ℝ)) :
    Wins P k m bs := by
  induction bs generalizing c with
  | nil => exact False.elim route
  | cons B rest ih =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,ok,check,nextRow⟩ := route
    have here (late : B.k/(B.m:ℝ) ≤ avg P.p (P.polynomial.law.tail B.b 2) ∨
        (B.trials = [] ∧ B.v.l = 0)) : Wins P B.k B.m (B :: rest) := by
      obtain ⟨r,hr,h⟩ := B.result P htab ok check eta size frequency hc late
      simp only [Book.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
      exact ⟨B,List.mem_cons_self,r,hr,undo_rounding P _ r (by positivity)
        (lt_of_lt_of_le (by decide : 0 < 2) (ok.2 r hr).1) h⟩
    rcases nextRow with empty|more
    · exact here (.inr empty)
    rcases le_total (B.k/(B.m:ℝ)) (avg P.p (P.polynomial.law.tail B.b 2)) with le|le
    · exact here (.inl le)
    obtain ⟨D,hD,w⟩ := ih B.b more le
    exact ⟨D,List.mem_cons_of_mem _ hD,w⟩

theorem Route.wins {bs : List Book} (route : Route tab k m n L 2 bs)
    (htab : validTable tab L 1025 = true)
    (eta : P.polynomial.law.eta ≤ 1/(L:ℝ))
    (size : m/(n:ℝ) * Fintype.card ι ≤ P.m)
    (frequency : avg P.p P.polynomial.law.y ≤ k/(m:ℝ)) : Wins P k m bs :=
  follow P htab eta size frequency bs 2 route
    (Crossing.start P.polynomial.law P.p P.ppos frequency)

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.Route.wins

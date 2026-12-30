import RadiusGroupLower

namespace RadiusShorten.Grouped
open RadiusHistory RadiusChord Finset
noncomputable section

variable {γ α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)
    (bid : γ → Bid) (one two : γ → Adjustment ι) (s : RadiusChord.Shape) (rows : List Row)
    (f rank : ℕ)

def foldSite : ℕ → List γ → ι → ℝ
  | _, [], _ => 0
  | start, g::gs, j =>
      scoreSite (bid g) f (totalMiss (gs.map bid)) P s.k rank start
        (clipSite P s rows (bid g) start 1 (one g))
        (clipSite P s rows (bid g) start 2 (two g)) j +
      foldSite (start+(bid g).count) gs j

theorem fold_lower (choice : ValidChoice s rows P) (size : P.m = s.m)
    (valid : ∀ g, (one g).valid P ∧ (two g).valid P)
    (c : Limits) (cap : c.Good f rank) (gs : List γ) (start : ℕ)
    (ok : (prices c s.k f (gs.map bid)).2 = true) :
    avg P.p (foldSite P bid one two s rows f rank start gs) ≤
      foldAmount bid (slotPay P s.k f rank) start gs := by
  induction gs generalizing start with
  | nil => simp [avg,foldSite,foldAmount]
  | cons g gs ih =>
    simp only [List.map_cons,prices,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hc : 0 ≤ money ((bid g).second s.k f) := by
      rw [← money_zero]
      exact money_le ok.1.2
    have first := site_lower P (bid g) start choice size (one g) (two g) f rank
      (totalMiss (gs.map bid)) (valid g).1 (valid g).2 (first_pos cap) hc
    have rest := ih (start+(bid g).count) ok.1.1.1.1.1
    rw [foldAmount]
    refine le_trans (le_of_eq ?_) (add_le_add first rest)
    simp only [avg,foldSite,mul_add,sum_add_distrib]

variable (b : Design)

def fixedIncome (δ : ℝ) :=
  Fintype.card ι * biasedLog b.emptyLog - (-biasedLog b.rank*b.R.p.k+7) * (b.t-1:ℕ)
    - 280 - (money b.c.span + (-biasedLog b.rank-scaledLog b.f) +
      money b.c.clip)*P.m*b.t.choose 2*δ

def trialSite (gs : List γ) (δ : ℝ) (j : ι) :=
  (fixedIncome P b δ + foldSite P bid one two s rows b.f b.rank 1 gs j) /
    ((b.t-1:ℕ)*(b.R.p.k:ℝ))

theorem trial_lower (choice : ValidChoice s rows P) (size : P.m = s.m)
    (valid : ∀ g, (one g).valid P ∧ (two g).valid P)
    (gs : List γ) (ok : b.Valid) (eq : b.gs = gs.map bid) (degree : b.R.p.k = s.k)
    (δ : ℝ) : avg P.p (trialSite P bid one two s rows b gs δ) ≤ b.income P δ := by
  obtain ⟨cap,check⟩ := valid_parts ok.cap
  rw [eq,degree] at check
  have lower := fold_lower P bid one two s rows b.f b.rank choice size valid b.c cap gs 1 check
  simp only [avg,trialSite,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [← div_eq_mul_inv]
  simp only [mul_add,sum_add_distrib,← sum_mul,P.pmass,one_mul]
  unfold Design.income
  dsimp only
  rw [by_groups bid P ok gs eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [degree]
  unfold fixedIncome
  rw [degree]
  unfold avg at lower
  linarith only [lower]

end
end RadiusShorten.Grouped
#print axioms RadiusShorten.Grouped.trial_lower

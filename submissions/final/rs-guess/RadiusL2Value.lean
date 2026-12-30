import RadiusL2Average

namespace RadiusL2
open Finset RadiusHistory
open scoped Classical
noncomputable section

def score (base scale : ℝ) (out pre : ℝ → ℝ) (y p : ℝ) :=
  scale*(base + 590*mix p (out y) (pre y)/y)

namespace Selection
variable {α ι : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

def siteSum (out pre : ℝ → ℝ) (S : Finset ι) :=
  ∑ j, if j ∈ S then pre (P.y j) else out (P.y j)

theorem site_mix (out pre : ℝ → ℝ) :
    P.chosen.round.mix (P.siteSum out pre P.chosen.round.low)
      (P.siteSum out pre P.chosen.round.high) =
    ∑ j, mix (P.chosen.p j) (out (P.y j)) (pre (P.y j)) := by
  unfold Round.mix siteSum
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [P.chosen.round.mean j]
  unfold mix
  split_ifs <;> ring

theorem score_eq (size : ∀ a, (s a).card = 590) (base scale : ℝ)
    (out pre : ℝ → ℝ) (ho : out 0 = 0) :
    P.value (score base scale out pre) =
      scale*(base + ∑ j, mix (P.chosen.p j) (out (P.y j)) (pre (P.y j))) := by
  have rep (y p : ℝ) : mix p (score base scale out pre y 0) (score base scale out pre y 1) =
      score base scale out pre y p := by
    unfold score mix
    ring
  unfold value
  simp only [rep]
  unfold score
  rw [Law.avg_mul,avg_add,avg_one (P.inc_mass size)]
  congr 2
  apply sum_congr rfl
  intro j _
  dsimp only [inc]
  rcases (P.freq j).1.eq_or_lt with h|h
  · have zero : P.chosen.p j = 0 :=
      le_antisymm (le_of_not_gt fun hj => P.cutoff.1.not_ge ((P.used j hj).trans h.ge))
        (P.chosen.bound j (mem_univ _)).1
    simp [← h,zero,mix,ho]
  field_simp

theorem rounded (size : ∀ a, (s a).card = 590)
    {base scale fee debit : ℝ} (hs : 0 ≤ scale)
    (out pre : ℝ → ℝ) (ho : out 0 = 0) (extra : Finset ι → ℝ)
    (charge : fee ≤ P.chosen.round.mix (extra P.chosen.round.low) (extra P.chosen.round.high))
    (bound : ∀ S, S = P.chosen.round.low ∨ S = P.chosen.round.high →
      base + extra S + P.siteSum out pre S ≤ debit) :
    P.value (score (base+fee-debit) scale out pre) ≤ 0 := by
  rw [P.score_eq size _ _ out pre ho,← P.site_mix]
  apply mul_nonpos_of_nonneg_of_nonpos hs
  let R := P.chosen.round
  have l := mul_le_mul_of_nonneg_left (bound R.low (.inl rfl)) (sub_nonneg.mpr R.lt.le)
  have h := mul_le_mul_of_nonneg_left (bound R.high (.inr rfl)) R.pos
  unfold Round.mix at *
  unfold R at l h
  linarith only [charge,l,h]

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.rounded

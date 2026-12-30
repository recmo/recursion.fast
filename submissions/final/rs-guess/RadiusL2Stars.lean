import RadiusL2Menu

namespace RadiusL2.Selection
open Finset RadiusHistory RadiusHistory.Deletion RadiusShorten
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] [Fintype α] {s : α → Finset ι}
    (P : Selection s target)

theorem stars (size : ∀ a, (s a).card = 590)
    {N : ℝ} (pos : 0 < N) (card : N ≤ P.A.card)
    (n : ℕ) (base X price scale : ℝ) (rs : List OptionRate)
    (hs : 0 ≤ scale) (hx : 0 ≤ X) (hp : 0 ≤ price)
    (limit : price + bits (n.choose 2) ≤ 83)
    (bound : ∀ S, S = P.chosen.round.low ∨ S = P.chosen.round.high →
      ∀ xs : List α, xs.length = n → (∀ a ∈ xs, a ∈ P.A) →
        base + (xs.map (excessCost s S X)).sum +
          pay (prefixPay S price rs) (retain s xs) ≤ 280) :
    P.value (score (base + -(X*n*(3341*101/10000)) - (280+83*590*n.choose 2/N))
      scale (pairGain price n) (offer price n rs)) ≤ 0 := by
  apply P.rounded size hs _ _ (pair_zero price n)
    (fun S => n*P.labels (excessCost s S X)) (P.cost_mean n hx)
  intro S hS
  have a := P.average size (by norm_num : (0:ℝ) ≤ 83) pos card n
    base (excessCost s S X) (prefixPay S price rs)
    (fun _ => stable_menu hp limit _) (bound S hS)
  apply le_trans _ a
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  have h := expected_menu s P.weights_nn P.weights_mass price j n
    (if j ∈ S then rs else [])
  rw [P.freq_eq] at h
  by_cases hj : j ∈ S <;> simpa [prefixPay,hj,offer] using h

end
end RadiusL2.Selection
#print axioms RadiusL2.Selection.stars

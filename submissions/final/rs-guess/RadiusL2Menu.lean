import RadiusL2Interpolate

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusShorten
open scoped Classical
noncomputable section

structure OptionRate where
  a : ℝ
  b : ℝ
  step : a ≤ 83
  last : 2*a+b ≤ 83

def menu (price : ℝ) : List OptionRate → ℕ → ℝ
  | [], c => pair price c
  | r::rs, c => max (star r.a r.b c) (menu price rs c)

def offer (price : ℝ) (n : ℕ) : List OptionRate → ℝ → ℝ
  | [], y => pairGain price n y
  | r::rs, y => max (starGain r.a r.b n y) (offer price n rs y)

theorem stable_menu {price : ℝ} {n : ℕ} (hp : 0 ≤ price)
    (limit : price + bits (n.choose 2) ≤ 83)
    (rs : List OptionRate) : Stable n 83 (menu price rs) := by
  induction rs with
  | nil => exact Stable.pair (by norm_num) hp limit
  | cons r rs ih => exact (Stable.star (by norm_num) r.step r.last).max ih

theorem expected_menu {α ι : Type} [Fintype α] {w : α → ℝ}
    (s : α → Finset ι) (hw : ∀ a, 0 ≤ w a) (mass : ∑ a, w a = 1)
    (price : ℝ) (j : ι) (n : ℕ) (rs : List OptionRate) :
    offer price n rs (avg w (flag s j)) ≤
      iid w n (fun xs => menu price rs (Deletion.count (xs.map s) j)) := by
  induction rs with
  | nil => exact expected_pair s hw mass price j n
  | cons r rs ih =>
    rw [offer]
    apply max_le
    · rw [← expected_star s hw mass]
      exact iid_mono hw n (fun _ _ => le_max_left _ _)
    exact ih.trans (iid_mono hw n (fun _ _ => le_max_right _ _))

def prefixPay {ι : Type} (S : Finset ι) (price : ℝ) (rs : List OptionRate) (j : ι) :=
  menu price (if j ∈ S then rs else [])

def excessCost {α ι : Type} (s : α → Finset ι) (S : Finset ι) (X : ℝ) (u : α) :=
  -X * max 0 (((s u ∩ S).card:ℝ)-101)

namespace Selection
variable {α ι : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

theorem cost_mean (n : ℕ) {X : ℝ} (hx : 0 ≤ X) :
    -(X*n*(3341*101/10000)) ≤ P.chosen.round.mix
      (n*P.labels (excessCost s P.chosen.round.low X))
      (n*P.labels (excessCost s P.chosen.round.high X)) := by
  let R := P.chosen.round
  have rep (u : α) :
      -X*max 0 (P.c u-101) = R.mix (excessCost s R.low X u) (excessCost s R.high X u) := by
    have e := R.excess (s u) 101
    norm_num only [Nat.cast_ofNat] at e
    unfold c RadiusL2.count excessCost
    rw [e]
    unfold Round.mix
    ring
  have h : P.labels (fun u => max 0 (P.c u-101)) ≤ 3341*101/10000 :=
    (div_le_iff₀ P.positive).mpr ((charge P).trans_eq (mul_comm _ _))
  apply le_trans (b := n*(-X*P.labels (fun u => max 0 (P.c u-101))))
  · linarith only [mul_le_mul_of_nonneg_left h
      (mul_nonneg hx (Nat.cast_nonneg (α:=ℝ) n))]
  unfold labels
  rw [← mul_div_assoc, mul_sum]
  simp_rw [rep]
  unfold Round.mix R
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact le_of_eq (by ring)

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.cost_mean

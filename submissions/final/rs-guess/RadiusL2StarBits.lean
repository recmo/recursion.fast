import RadiusL2StarPay

namespace RadiusL2.Stars
open Finset RadiusShorten
open scoped Classical
noncomputable section

variable {t : ℕ} (P : Stars t)

theorem rho_pos : 0 < P.ρ := zero_lt_one.trans_le P.one

theorem gain_nn {g : ℝ} (hg : 0 < g) (a : Choice t) (ha : a ∈ P.prior.options) :
    0 ≤ P.gain g a := by
  apply mul_nonneg _ (pow_nonneg P.rho_pos.le _)
  apply mul_nonneg (P.prior.pos a ha).le
  split <;> positivity

theorem pair_le {g : ℝ} (hg : 0 < g) (inside : Prop) (J : Finset (Fin t)) :
    P.toPairPrior.localMass False J g ≤ P.localMass g inside J := by
  rw [localMass,good,sum_disjSum]
  apply le_add_of_le_of_nonneg
  · apply sum_le_sum
    intro A _
    by_cases h : A = ∅ <;> simp [PairPrior.localLaw,gain,prior,testSet,mask,h]
  apply sum_nonneg
  intro A h
  exact P.gain_nn hg _ (by simp [prior])

theorem local_pos {g : ℝ} (hg : 0 < g) (inside : Prop) (J : Finset (Fin t)) :
    0 < P.localMass g inside J :=
  (P.toPairPrior.local_pos False J hg).trans_le (P.pair_le hg inside J)

def Costs (r : OptionRate) :=
  ∀ J : Finset (Fin t), 2 ≤ J.card →
    bits P.a + (r.a*J.card+r.b) ≤ bits (P.mass J) + ((J.card:ℝ)-1)*bits P.ρ

theorem menu_bits {g price : ℝ} (hg : 0 < g)
    (pr : price ≤ bits P.b+bits g-bits P.a) (J : Finset (Fin t))
    (inside : Prop) (rs : List OptionRate) (costs : ∀ r ∈ rs, P.Costs r) :
    bits P.a + menu price (if inside then rs else []) J.card ≤
      bits (P.localMass g inside J) := by
  have pair := (P.toPairPrior.local_bits hg pr J).trans
    ((bits_le (P.toPairPrior.local_pos False J hg) (P.local_pos hg inside J)).mpr
      (P.pair_le hg inside J))
  by_cases side : inside
  · rw [ite_eq_left side]
    induction rs with
    | nil => exact pair
    | cons r rs ih =>
      rw [menu,add_max]
      apply max_le _ (ih (fun u hu => costs u (List.mem_cons_of_mem _ hu)))
      by_cases h : 2 ≤ J.card
      · have take : Sum.inr J ∈ good inside J := by simp [good,side,h]
        have e := single_le_sum (f:=P.gain g)
          (fun a ha => P.gain_nn hg _ (P.legal inside J ha)) take
        have lower : P.mass J*P.ρ^(J.card-1) ≤ P.localMass g inside J := by
          simpa [localMass,gain,prior,mask,testSet] using e
        have b := (bits_le (mul_pos (P.pos J) (pow_pos P.rho_pos _))
          (P.local_pos hg inside J)).mpr lower
        rw [bits_mul (P.pos J) (pow_pos P.rho_pos _),bits_pow,
          Nat.cast_sub (by omega : 1 ≤ J.card),Nat.cast_one] at b
        rw [star,ite_eq_left h]
        exact (costs r List.mem_cons_self J h).trans b
      simpa [star,RadiusL2.pair,h] using pair
  rw [ite_eq_right side]
  exact pair

end
end RadiusL2.Stars
#print axioms RadiusL2.Stars.menu_bits

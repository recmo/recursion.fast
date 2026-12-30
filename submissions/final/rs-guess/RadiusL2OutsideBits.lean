import RadiusL2Inside

namespace RadiusL2
open Finset RadiusShorten RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι α : Type} [Fintype ι] {t : ℕ} {s : α → Finset ι} {xs : List α}

theorem bit_inv {x : ℝ} (pos : 0 < x) : bits x⁻¹ = -bits x := by
  rw [← one_div,bits_div zero_lt_one pos,bits_one,zero_sub]

theorem PairPrior.local_bits (P : PairPrior t) {g price : ℝ} (hg : 0 < g)
    (pr : price ≤ bits P.b+bits g-bits P.a) (J : Finset (Fin t)) :
    bits P.a + pair price J.card ≤ bits (P.localMass False J g) := by
  rw [P.local_eq,ite_eq_right (id : ¬ False)]
  unfold pair
  split
  · rename_i h
    have e : (0:ℝ) < J.card.choose 2 := by exact_mod_cast Nat.choose_pos h
    rw [bits_mul e (mul_pos P.hb hg),bits_mul P.hb hg]
    linarith only [pr]
  simp

theorem PairPrior.logs (P : PairPrior t) {g price : ℝ} (hg : 0 < g)
    (pr : price ≤ bits P.b+bits g-bits P.a) (R : Record s xs t) (S : Finset ι) :
    ((Fintype.card ι:ℝ)-S.card)*bits P.a + pay (outsidePair S price) (retain s xs) ≤
      bits (∏ i, P.localMass (i ∈ S) (R.atSite i) g) := by
  have E : ((Fintype.card ι:ℝ)-S.card)*bits P.a =
      ∑ i, if i ∈ S then 0 else bits P.a := by
    have e (i : ι) : (if i ∈ S then 0 else bits P.a) =
        bits P.a - (if i ∈ S then bits P.a else 0) := by split <;> simp
    simp_rw [e]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sub_mul]
    simp
  unfold pay
  rw [E,← sum_add_distrib,log_prod _ _ (fun _ _ => P.local_pos _ _ hg)]
  apply sum_le_sum
  intro i _
  by_cases h : i ∈ S
  · simp [outsidePair,h,P.local_eq,bits_one]
  simpa [outsidePair,h,R.card_at] using P.local_bits hg pr (R.atSite i)

namespace Interpolation
variable (P : Interpolation t) (F : Type) [Field F] [Fintype F]

theorem rho_pos : 0 < P.ρ := zero_lt_one.trans_le P.one

theorem factor_pos : 0 < factor F 101 P.fee :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) (add_pos (by norm_num) P.positive)

theorem sub_pos (R : Record s xs t) (S : Finset ι) : 0 < P.subtotal F R S :=
  mul_pos (inv_pos.mpr (pow_pos P.rho_pos _))
    (prod_pos fun _ _ => P.local_pos _ _ (P.factor_pos F))

theorem subtotal_bits (R : Record s xs t) (S : Finset ι) (le : 101 ≤ S.card)
    {price : ℝ} (pr : price ≤ bits P.b + bits (factor F 101 P.fee) - bits P.a) :
    -((S.card:ℝ)-101)*bits P.ρ + ((Fintype.card ι:ℝ)-S.card)*bits P.a +
      pay (outsidePair S price) (retain s xs) ≤ bits (P.subtotal F R S) := by
  rw [subtotal,bits_mul (inv_pos.mpr (pow_pos P.rho_pos _))
    (prod_pos fun _ _ => P.local_pos _ _ (P.factor_pos F)),
    bit_inv (pow_pos P.rho_pos _),bits_pow,Nat.cast_sub le,Nat.cast_ofNat]
  linarith only [P.logs (P.factor_pos F) pr R S]

end Interpolation
end
end RadiusL2
#print axioms RadiusL2.Interpolation.subtotal_bits

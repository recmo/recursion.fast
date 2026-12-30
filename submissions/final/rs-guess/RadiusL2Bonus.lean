import RadiusL2Basis

namespace RadiusL2
open Finset RadiusShorten
open scoped Classical
noncomputable section

def bonus :=
  slope 101 590*(target-101) +
    ∑ h ∈ Ico 102 590, drop 101 h*(target-101-27*target^4/(256*(h:ℝ)^3))

theorem Round.basis_mean {ι : Type} {p : ι → ℝ} (R : Round p)
    (k m : ℕ) (S : Finset ι) :
    basis k m (∑ i ∈ S, p i) =
      R.mix (basis k m (S ∩ R.low).card) (basis k m (S ∩ R.high).card) := by
  let L : ℝ := (S ∩ R.low).card
  let H : ℝ := (S ∩ R.high).card
  have cap (h : ℕ) : capped k h (∑ i ∈ S, p i) =
      R.mix (capped k h L) (capped k h H) := by
    unfold capped L H
    rw [R.excess,R.counts]
    unfold mix
    ring
  unfold basis
  simp_rw [cap]
  rw [R.counts]
  unfold mix L H
  simp only [mul_add,mul_sum,sum_add_distrib]
  simp only [mul_left_comm,mul_comm,mul_assoc]
  ring

namespace Selection
variable {α ι : Type} [Fintype ι] {s : α → Finset ι} (P : Selection s target)

theorem bonus_cap (h : ℕ) (hh : h ∈ Ico 102 590) :
    P.A.card*(target-101-27*target^4/(256*(h:ℝ)^3)) ≤
      ∑ u ∈ P.A, capped 101 h (P.c u) := by
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h from lt_of_lt_of_le (by decide)
    (mem_Ico.mp hh).1)
  have he := (le_div_iff₀ (show (0:ℝ) < 256*h^3 by positivity)).mpr
    (by rw [mul_comm]; exact P.excess target_pos hp :
      (∑ u ∈ P.A, max 0 (P.c u-h)) * (256*h^3) ≤ 27*P.A.card*target^4)
  simp only [capped,sum_sub_distrib,P.total,sum_const,nsmul_eq_mul,Nat.cast_ofNat]
  apply le_of_eq_of_le (by ring :
    (P.A.card:ℝ)*(target-101-27*target^4/(256*(h:ℝ)^3)) =
      P.A.card*target-P.A.card*101-27*P.A.card*target^4/(256*(h:ℝ)^3))
  exact sub_le_sub le_rfl he

theorem basis_bound :
    bonus ≤ P.labels (fun u => basis 101 590 (P.c u)) := by
  apply (le_div_iff₀ P.positive).mpr
  unfold bonus basis
  rw [mul_comm, mul_add, sum_add_distrib,← mul_sum, sum_sub_distrib,P.total,
    sum_const,nsmul_eq_mul,Nat.cast_ofNat,sum_comm (s:=P.A) (t:=Ico 102 590)]
  apply add_le_add
  · exact le_of_eq (by ring)
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (P.bonus_cap h hh)
    (drop_nonneg (mem_Ico.mp hh).1)

def credit (S : Finset ι) (u : α) := bits ((s u ∩ S).card.choose 101)

theorem bonus_bound (size : ∀ a, (s a).card = 590) :
    bonus ≤ P.chosen.round.mix
      (P.labels (credit (s:=s) P.chosen.round.low))
      (P.labels (credit (s:=s) P.chosen.round.high)) := by
  let R := P.chosen.round
  have eq (u : α) (hu : u ∈ P.A) :
      basis 101 590 (P.c u) =
      R.mix (credit (s:=s) R.low u) (credit (s:=s) R.high u) := by
    have le (S : Finset ι) : (s u ∩ S).card ≤ 590 := (card_le_card inter_subset_left).trans
      (size u).le
    obtain ⟨hl,hh⟩ := per_label P u hu
    unfold c RadiusL2.count credit
    rw [R.basis_mean,basis_eq (by decide : 101 < 590) hl (le R.low),
      basis_eq (by decide : 101 < 590) hh (le R.high)]
  apply P.basis_bound.trans
  unfold labels
  rw [sum_congr rfl eq]
  unfold Round.mix R
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact le_of_eq (by ring)

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.bonus_bound

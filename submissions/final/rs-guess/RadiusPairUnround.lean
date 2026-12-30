import RadiusPairBook

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι) (a : ℝ) (r : Raw)

/-- Per-trial inequality before forming or rounding any mixture. -/
def Raw.score :=
  let L := P.polynomial.law
  (r.fee:ℝ)*r.t/M + r.A * avg P.p (fun j => L.tail r.t 2 j / L.y j) +
    r.β * avg P.p (fun j => tailSum (fun n => L.tail n 2 j) r.t) +
    r.C * ∑ n ∈ range r.t, reward P a n

theorem undo_rounding (ha : 0 ≤ a) (ht : 0 < r.t)
    (win : 0 < earned P a r.term.trial) : 0 < r.score P a := by
  let L := P.polynomial.law
  have pair : 0 ≤ avg P.p (fun j => L.tail r.t 2 j / L.y j) :=
    sum_nonneg fun j _ => mul_nonneg (P.ppos j)
      (div_nonneg (bounds L j _ _).1 (frequency_bounds L j).1)
  have mark : 0 ≤ avg P.p (fun j => tailSum (fun n => L.tail n 2 j) r.t) :=
    sum_nonneg fun j _ => mul_nonneg (P.ppos j)
      (sum_nonneg fun n _ => (bounds L j n 2).1)
  have clip : 0 ≤ ∑ n ∈ range r.t, reward P a n := by
    apply sum_nonneg
    intro n _
    unfold reward
    apply draws_nonneg
    · intro j k
      unfold Law.threshold
      split <;> norm_num
    · intro f nn
      exact sum_nonneg fun u _ => mul_nonneg (P.pos u).le (le_min
        (div_nonneg (sum_nonneg fun j _ => nn j) (Nat.cast_nonneg _)) ha)
  have sp : 0 < (S:ℝ) := by norm_num [S]
  have lift (v : ℕ) {x : ℝ} (hx : 0 ≤ x) :
      ↑(r.w*v/r.t*S:ℕ)*x*r.t ≤ (r.w:ℝ)*S*(v*x) := by
    have le : (↑(r.w*v/r.t:ℕ):ℝ)*r.t ≤ (r.w:ℝ)*v := by
      exact_mod_cast Nat.div_mul_le_self (r.w*v) r.t
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_right le (mul_nonneg sp.le hx)]
  have total : earned P a r.term.trial*r.t ≤ (r.w:ℝ)*S*r.score P a := by
    simp only [earned,Raw.term,Term.trial,Raw.score,Int.cast_mul,Int.cast_natCast,
      div_eq_mul_inv]
    have h := lift r.A pair
    simp only [div_eq_mul_inv] at h
    unfold L at h mark
    linarith only [h,lift r.β mark,lift r.C clip]
  exact pos_of_mul_pos_right ((mul_pos win (by exact_mod_cast ht)).trans_le total)
    (mul_nonneg (Nat.cast_nonneg _) sp.le)

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.undo_rounding

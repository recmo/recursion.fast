import RadiusL2Grid

namespace RadiusL2.Numeric
open RadiusShorten
noncomputable section

theorem floor_amount {d : ℕ} (hd : 0 < d) {a : ℤ} {v : ℝ}
    (eq : (a:ℝ) = v*(S*U:ℝ)*d) : amount (a/(d:ℤ)) ≤ v :=
  (div_le_iff₀ su).mpr (floor_le hd eq.le)

namespace Sheet
variable (s : Sheet)

theorem at_point (p : Bool) {y : ℕ} (hy : 0 < y) :
    amount (s.adjustment p y) ≤ adjust s.dual s.fee 2 (point y) (side p) := by
  rw [adjustment,amount_add,adjust]
  have hd := dp
  apply add_le_add
  · apply floor_amount (by positivity)
    unfold point
    push_cast
    field_simp
  · apply floor_amount (by positivity)
    cases p <;> simp only [point,side,Bool.false_eq_true,↓reduceIte,target] <;> push_cast <;>
      field_simp <;> ring

theorem charge (p : Bool) {x y : ℕ} {z : ℝ} (c : Cell x y z) :
    amount (s.adjustment p y) ≤ adjust s.dual s.fee 2 z (side p) := by
  apply (s.at_point p c.right_pos).trans
  unfold adjust
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le c.pos c.hi) (by norm_num)) le_rfl)
      (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (div_le_div_of_nonneg_left (side_mem p).1 c.pos c.hi) le_rfl) (Nat.cast_nonneg _)

def band (a b : ℤ) (margin : 0 < 455266*a+134734*b) : Band where
  l := point s.l
  h := point s.h
  dual := s.dual
  fee := s.fee
  cap := 2
  out := amount a
  pre := amount b
  hd := Nat.cast_nonneg _
  hf := Nat.cast_nonneg _
  margin := by
    have e : (0:ℝ) < 455266*a+134734*b := by exact_mod_cast margin
    unfold mix amount target
    have hs := sp
    have hu : (0:ℝ) < U := by norm_num [U]
    field_simp
    linarith only [e]

end Sheet
end
end RadiusL2.Numeric

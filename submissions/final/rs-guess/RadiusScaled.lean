import RadiusAuxTotals

namespace RadiusHistory.AuxDebit.Cell
open RadiusChord
noncomputable section

def scaled (f : ℝ → ℝ) (x : ℝ) := x*f x

theorem scaled_pairs (n : ℕ) {x : ℝ} (pos : 0 < x) :
    scaled (pairs n) x = hit n x := by
  rw [scaled,pair_eq n x pos,mul_div_cancel₀ _ pos.ne']

theorem scaled_marks (n : ℕ) (x : ℝ) :
    scaled (marks n) x = ((n:ℝ)+1)*x-2+(2+((n:ℝ)-1)*x)*power n x := by
  unfold scaled marks
  linarith only [geom_eq n x]

variable (C : Cell)

theorem product_error (f : ℝ → ℝ) :
    C.err (scaled f) = C.y*C.err f + C.u*C.delta*(f C.h-f C.l) := by
  unfold err scaled y u delta mix
  ring

theorem square_error : C.err (fun x => x^2) = C.u*C.delta^2 := by
  unfold err y u delta mix
  ring

theorem marks_error (n : ℕ) :
    C.err (scaled (marks n)) =
      (2+((n:ℝ)-1)*C.y)*C.err (power n) - ((n:ℝ)-1)*C.u*C.delta*C.diff n := by
  simp only [err,scaled_marks,y,mix,u,delta,diff]
  ring

def upperMarks (n : ℕ) :=
  (2+((n:ℝ)-1)*C.h)*C.price C.l n-((n:ℝ)-1)*C.delta*C.diff n
def lowerMarks (n : ℕ) :=
  ((n:ℝ)-1)*C.delta*C.diff n-(2+((n:ℝ)-1)*C.l)*C.price C.h n

theorem prefix_error (n : ℕ) (hn : 1 ≤ n) :
    C.err (scaled (marks n)) ≤ C.u*C.upperMarks n ∧
    -C.err (scaled (marks n)) ≤ C.u*C.lowerMarks n := by
  have nn := (mul_nonneg C.weight.1 (C.price_nn C.right n)).trans (C.bounds n).1
  have lo := C.left
  have hi := C.left.trans C.order
  have pos : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  unfold upperMarks lowerMarks
  rw [marks_error]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (C.bounds n).2
      (show 0 ≤ 2+((n:ℝ)-1)*C.h by positivity),
      mul_nonneg (mul_nonneg pos (sub_nonneg.mpr C.inside.2)) nn]
  · linarith only [mul_le_mul_of_nonneg_left (C.bounds n).1
      (show 0 ≤ 2+((n:ℝ)-1)*C.l by positivity),
      mul_nonneg (mul_nonneg pos (sub_nonneg.mpr C.inside.1)) nn]

theorem signed_max {e r : ℝ} (h : e ≤ C.u*r) :
    C.y*e ≤ C.u*max (C.l*r) (C.h*r) := by
  have le : C.y*r ≤ max (C.l*r) (C.h*r) := by
    rcases le_total 0 r with pos|neg
    · exact (mul_le_mul_of_nonneg_right C.inside.2 pos).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right C.inside.1 neg).trans (le_max_left _ _)
  linarith only [mul_le_mul_of_nonneg_left h (C.left.trans C.inside.1),
    mul_le_mul_of_nonneg_left le C.weight.1]

theorem weighted_error (n : ℕ) :
    C.err (scaled (hit n)) ≤ C.u*(max (C.l*C.A n) (C.h*C.A n)
      + C.delta*(hit n C.h-hit n C.l)) ∧
    -C.err (scaled (hit n)) ≤ C.u*(max (C.l*C.B n) (C.h*C.B n)
      + C.delta*(hit n C.l-hit n C.h)) := by
  rw [product_error]
  constructor
  · linarith only [C.signed_max (C.hit_error n).1]
  · linarith only [C.signed_max (C.hit_error n).2]

theorem scaled_positive (F G : ℝ → ℝ) (w : ℝ) (pos : 0 < C.y)
    (agree : G C.y = C.y*F C.y) (bound : C.err G ≤ C.u*w)
    (left : max 0 w < 4*G C.l) (right : max 0 w < 4*G C.h) :
    0 < F C.y := by
  have h := (mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) w) C.weight.1).trans
    (mul_le_mul_of_nonneg_right C.weight.2 (le_max_left _ _))
  apply pos_of_mul_pos_right (a := C.y) _ pos.le
  rw [← agree]
  unfold err mix at bound
  rcases C.low.eq_or_lt with he|ht
  · rw [← he] at bound
    linarith only [bound,h,left]
  · linarith only [bound,h,mul_lt_mul_of_pos_left right ht,
      mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr C.high)]

end
end RadiusHistory.AuxDebit.Cell
#print axioms RadiusHistory.AuxDebit.Cell.scaled_positive
#print axioms RadiusHistory.AuxDebit.Cell.weighted_error
#print axioms RadiusHistory.AuxDebit.Cell.prefix_error

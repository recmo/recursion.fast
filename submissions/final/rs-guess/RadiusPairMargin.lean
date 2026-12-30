import RadiusPairPoint

namespace RadiusHistory.AuxDebit.PairCheck
open RadiusChord
noncomputable section

/-- Strict version of the clipping chord test. -/
theorem strict_chord {a b d u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (one : u+v=1)
    (sq : max d 0 ^ 2 < 4*a*b) :
    d*u*v < a*u^2 + b*v^2 := by
  rcases hu.eq_or_lt with h|hu
  · rw [← h,zero_add] at one
    simpa [← h,one] using hb
  rcases hv.eq_or_lt with h|hv
  · rw [← h,add_zero] at one
    simpa [← h,one] using ha
  have cmp : (max d 0*u*v)^2 < (a*u^2+b*v^2)^2 := by
    nlinarith only [sq_nonneg (a*u^2-b*v^2),
      mul_pos (sub_pos.mpr sq) (show 0 < (u*v)^2 by positivity)]
  have lt := (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : 2 ≠ 0)).mp cmp
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left d 0) hu.le) hv.le) lt

theorem margins_sound {l r p q w : ℕ} (ok : margins (l-p) (r-q) w = true)
    (C : Cell) :
    C.u*w < mix C.θ ((l:ℝ)-p) ((r:ℝ)-q) := by
  let a := l-p
  let b := r-q
  have test : (w-(a+b))*(w-(a+b)) < 4*a*b := Nat.blt_eq.mp ok
  have ha : 0 < a := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at test
  have hb : 0 < b := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at test
  have bound : max ((w:ℝ)-((a:ℝ)+b)) 0 ^ 2 < 4*(a:ℝ)*b := by
    have le : max ((w:ℝ)-((a:ℝ)+b)) 0 ≤ ↑(w-(a+b) : ℕ) :=
      max_le (by simpa using above w (a+b)) (by positivity)
    apply lt_of_le_of_lt (pow_le_pow_left₀ (le_max_right _ _) le 2)
    rw [sq]
    exact_mod_cast test
  have h := strict_chord (by exact_mod_cast ha : (0:ℝ) < a)
    (by exact_mod_cast hb : (0:ℝ) < b) (sub_nonneg.mpr C.high) C.low
    (by ring) bound
  rw [← Nat.cast_sub (Nat.sub_pos_iff_lt.mp ha).le,
    ← Nat.cast_sub (Nat.sub_pos_iff_lt.mp hb).le]
  change C.u*w < mix C.θ (a:ℝ) b
  unfold Cell.u mix
  linarith only [h]

theorem positive {l r p q w : ℕ} (ok : margins (l-p) (r-q) w = true)
    (C : Cell) (F G : ℝ → ℝ) (pos : 0 < C.y)
    (agree : G C.y = C.y*F C.y)
    (left : (l:ℝ)-p ≤ G C.l) (right : (r:ℝ)-q ≤ G C.h)
    (bound : C.err G ≤ C.u*w) : 0 < F C.y := by
  apply pos_of_mul_pos_right (a := C.y) _ pos.le
  rw [← agree]
  have lt := bound.trans_lt (margins_sound ok C)
  unfold Cell.err mix at lt
  linarith only [lt,mul_le_mul_of_nonneg_left left (sub_nonneg.mpr C.high),
    mul_le_mul_of_nonneg_left right C.low]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.positive

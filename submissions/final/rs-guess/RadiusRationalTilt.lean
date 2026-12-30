import RadiusMoment
import RadiusEndpoint

namespace RadiusHistory
open RadiusChord
noncomputable section

theorem inverse_tangent (D : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a^D)⁻¹ * (1-D*((b-a)/a)) ≤ (b^D)⁻¹ := by
  have sq : -( (b-a)/a ) ≤ a/b-1 := by
    field_simp
    nlinarith [sq_nonneg (a-b)]
  have h := one_add_mul_le_pow (show -2 ≤ a/b-1 by linarith [div_pos ha hb]) D
  rw [add_sub_cancel,div_pow] at h
  rw [inv_mul_le_iff₀ (pow_pos ha D),← div_eq_mul_inv]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) D)]) h

variable {l h t T : ℝ}

theorem supporting (ht : T ≤ 1) (hl : 0 ≤ l) (hh : 0 ≤ h) :
    gain T l - gain T l * 3 * (h-l)/factor T l ≤ gain T h := by
  have e := inverse_tangent tiltDegree (factor_pos ht hl) (factor_pos ht hh)
  have f : (tiltDegree:ℝ) = 4096 := by unfold tiltDegree; norm_num
  rw [f] at e
  change gain T l * (1-4096*((factor T h-factor T l)/factor T l)) ≤ gain T h at e
  have diff : factor T h - factor T l = 3*(h-l)/4096 := by unfold factor; ring
  rw [diff] at e
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [e]

theorem gain_chord (ht : T ≤ 1) (hl : 0 ≤ l) (hh : 0 ≤ h) (lo : 0 ≤ t) (hi : t ≤ 1) :
    gain T (mix t l h) ≤ mix t (gain T l) (gain T h) := by
  have hy : 0 ≤ mix t l h :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hi) hl) (mul_nonneg lo hh)
  have a := mul_le_mul_of_nonneg_left (supporting ht hy hl) (sub_nonneg.mpr hi)
  have b := mul_le_mul_of_nonneg_left (supporting ht hy hh) lo
  unfold mix at *
  simp only [div_eq_mul_inv] at a b
  linarith only [a,b]

theorem pair_mono {a b c d : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (ac : a ≤ c) (bd : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left ac (sub_nonneg.mpr hi)) (mul_le_mul_of_nonneg_left bd lo)

theorem product_gap (a b : ℝ) :
    mix t l h * mix t a b =
      mix t (l*a) (h*b) + t*(1-t)*(h-l)*(a-b) := by unfold mix; ring

theorem tilt_pair {e u v w : ℝ} (ht : T ≤ 1) (hl : 0 ≤ l) (lh : l ≤ h)
    (lo : 0 ≤ t) (hi : t ≤ 1) (el : e ≤ gain T l) (lu : gain T l ≤ u)
    (hv : gain T h ≤ v) (vu : v ≤ u) (debit : u*3*(h-l)/factor T l ≤ w) :
    let y := mix t l h
    let gap := (u-v)*(h-l)/4
    mix t (l*e) (h*(e-w)) ≤ y * gain T y ∧
    y * gain T y ≤ mix t (l*u+gap) (h*v+gap) := by
  have hh := hl.trans lh
  have hy : 0 ≤ mix t l h :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hi) hl) (mul_nonneg lo hh)
  have hdiff := sub_nonneg.mpr lh
  have hz := factor_pos ht hl
  have gu := (gain_pos ht hl).le.trans lu
  have hw : 0 ≤ w := le_trans (by positivity) debit
  have slope := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lu (by norm_num : (0:ℝ) ≤ 3)) hdiff) hz.le
  constructor
  · have lower : mix t e (e-w) ≤ gain T (mix t l h) := by
      apply le_trans _ (supporting ht hl hy)
      unfold mix
      have d := mul_le_mul_of_nonneg_left (slope.trans debit) lo
      simp only [div_eq_mul_inv] at d ⊢
      linarith only [el,d]
    apply le_trans _ (mul_le_mul_of_nonneg_left lower hy)
    rw [product_gap,sub_sub_cancel]
    exact le_add_of_nonneg_right (by have := sub_nonneg.mpr hi; positivity)
  · apply le_trans (mul_le_mul_of_nonneg_left
      ((gain_chord ht hl hh lo hi).trans (pair_mono lo hi lu hv)) hy)
    rw [product_gap]
    have quarter : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (2*t-1)]
    unfold mix
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right quarter hdiff)
      (sub_nonneg.mpr vu)]

end
end RadiusHistory
#print axioms RadiusHistory.tilt_pair

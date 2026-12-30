import RadiusL2Mean

namespace RadiusL2
noncomputable section

theorem pos_sq (x : ℝ) : max 0 x ^ 2 = x^2 - max 0 (-x)^2 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    ring
  rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
  ring

theorem pos_chord {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : ℝ) :
    max 0 ((1-t)*x+t*y)^2 ≤ (1-t)*max 0 x^2 + t*max 0 y^2 := by
  have p := sub_nonneg.mpr ht'
  apply le_trans (b := ((1-t)*max 0 x+t*max 0 y)^2)
  · apply pow_le_pow_left₀ (le_max_left _ _)
    exact max_le (by positivity) (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) p)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht))
  linarith only [mul_nonneg (mul_nonneg p ht) (sq_nonneg (max 0 x-max 0 y))]

/-- The gap in Jensen's inequality for the squared positive part is at
most the gap for a square. This avoids splitting an interval at the pivot. -/
theorem rebate {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x y : ℝ) :
    (1-t)*max 0 x^2 + t*max 0 y^2 ≤
      max 0 ((1-t)*x+t*y)^2 + t*(1-t)*(x-y)^2 := by
  rw [pos_sq x,pos_sq y,pos_sq ((1-t)*x+t*y),show -((1-t)*x+t*y) =
    (1-t)*(-x)+t*(-y) by ring]
  linarith only [pos_chord ht ht' (-x) (-y)]

def clipped (a b c r slope offset x : ℝ) :=
  a + (b+c*x)*x + r*max 0 (slope*x+offset)^2

theorem clipped_chord {t r slope c : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hr : 0 ≤ r) (hc : c+r*slope^2 ≤ 0) (a b offset x y : ℝ) :
    (1-t)*clipped a b c r slope offset x + t*clipped a b c r slope offset y ≤
      clipped a b c r slope offset ((1-t)*x+t*y) := by
  have h := rebate ht ht' (slope*x+offset) (slope*y+offset)
  rw [show (1-t)*(slope*x+offset)+t*(slope*y+offset) =
    slope*((1-t)*x+t*y)+offset by ring] at h
  have q := mul_nonpos_of_nonpos_of_nonneg hc
    (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (x-y)))
  unfold clipped
  linarith only [mul_le_mul_of_nonneg_left h hr,q]

theorem endpoints {r slope c l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (hr : 0 ≤ r) (hc : c+r*slope^2 ≤ 0) (a b offset : ℝ) :
    min (clipped a b c r slope offset l) (clipped a b c r slope offset u) ≤
      clipped a b c r slope offset x := by
  rcases (hl.trans hu).eq_or_lt with h|h
  · rw [le_antisymm hl (hu.trans h.ge)]
    exact min_le_left _ _
  let t := (x-l)/(u-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub hu le_rfl)
  have e : (1-t)*l+t*u = x := by
    unfold t
    have ne := (sub_pos.mpr h).ne'
    field_simp
    ring
  have result := clipped_chord ht ht' hr hc a b offset l u
  rw [e] at result
  apply le_trans _ result
  generalize clipped a b c r slope offset l = L
  generalize clipped a b c r slope offset u = U
  linarith only [mul_le_mul_of_nonneg_left (min_le_left L U) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (min_le_right L U) ht]

end
end RadiusL2
#print axioms RadiusL2.endpoints

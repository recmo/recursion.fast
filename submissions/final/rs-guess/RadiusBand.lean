import RadiusLayerHistory

namespace RadiusHistory.Band
open Finset Real RadiusChord
noncomputable section

def price (a y : ℝ) := (log a - log y) / log 2
def clamped (a ε y : ℝ) := price a (max y ε)

theorem log2pos : 0 < log 2 := Real.log_pos (by norm_num)
theorem two : (2:ℝ)/3 ≤ log 2 := by linarith [Real.log_two_gt_d9]

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : log x - log y ≤ x/y - 1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

variable {a p ε y : ℝ}

theorem bottom (he : 0 < ε) (ha : 4*ε ≤ a) (hy : 0 ≤ y) :
    1 - y/a ≤ clamped a ε y * log 2 := by
  have h : 0 < a := by linarith
  unfold clamped price
  rw [div_mul_cancel₀ _ log2pos.ne']
  rcases le_total ε y with e|e
  · rw [max_eq_left e]
    linarith [tangent (he.trans_le e) h]
  · rw [max_eq_right e]
    have b := Real.log_le_log (by positivity : 0 < 4*ε) ha
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_mul (by positivity) he.ne',Real.log_pow] at b
    push_cast at b
    linarith [two,div_nonneg hy h.le]

theorem top (he : 0 < ε) (hp : 0 < p) (hy : 0 < y) :
    clamped a ε y * log 2 ≤ price a p * log 2 + (p/y-1) := by
  have t := tangent hp (he.trans_le (le_max_right y ε))
  unfold clamped price
  rw [div_mul_cancel₀ _ log2pos.ne',div_mul_cancel₀ _ log2pos.ne']
  linarith [div_le_div_of_nonneg_left hp.le hy (le_max_left y ε)]

variable {ι : Type} [Fintype ι]

theorem mean {w x : ι → ℝ} (he : 0 < ε) (ha : 4*ε ≤ a) (hp : 0 < p)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, x i = 0 → w i = 0)
    (mass : ∑ i, w i = 1) (first : avg w x ≤ a) (inv : avg w (fun i => p/x i) ≤ 1) :
    0 ≤ avg w (fun i => clamped a ε (x i)) ∧
    avg w (fun i => clamped a ε (x i)) ≤ price a p := by
  have h : 0 < a := by linarith
  have left := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (bottom he ha (hx i)) (hw i))
  have right : ∑ i, w i * (clamped a ε (x i) * log 2) ≤
      ∑ i, w i * (price a p * log 2 + (p/x i-1)) := by
    apply sum_le_sum
    intro i _
    rcases (hx i).eq_or_lt with e|e
    · simp [hz i e.symm]
    exact mul_le_mul_of_nonneg_left (top he hp e) (hw i)
  unfold avg at *
  simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,
    ← mul_assoc,← sum_mul,mass,one_mul] at left right
  constructor
  · apply nonneg_of_mul_nonneg_left _ log2pos
    have e : ∑ i, w i * (x i/a) ≤ 1 := by
      simp only [div_eq_mul_inv,← mul_assoc,← sum_mul]
      rw [← div_eq_mul_inv]
      exact (div_le_one h).mpr first
    exact (sub_nonneg.mpr e).trans left
  · apply le_of_mul_le_mul_right _ log2pos
    linarith only [right,inv]

variable {l h t : ℝ}

theorem secant (hl : 0 < l) (hh : 0 < h) (lo : 0 ≤ t) (hi : t ≤ 1) :
    let y := mix t l h
    let C := mix t (price a l) (price a h)
    C - 3*(h-l)^2/(8*l*h) ≤ price a y ∧ price a y ≤ C := by
  let z := mix t l h
  have ht := sub_nonneg.mpr hi
  have hy : 0 < z := by
    rcases lo.eq_or_lt with e|e
    · simpa [z,mix,← e] using hl
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht hl.le) (mul_pos e hh)
  have up := add_le_add (mul_le_mul_of_nonneg_left (tangent hl hy) ht)
    (mul_le_mul_of_nonneg_left (tangent hh hy) lo)
  have low := add_le_add (mul_le_mul_of_nonneg_left (tangent hy hl) ht)
    (mul_le_mul_of_nonneg_left (tangent hy hh) lo)
  have eq : (1-t)*(l/z-1) + t*(h/z-1) = 0 := by
    field_simp
    unfold z mix
    ring
  have gap : (1-t)*(z/l-1) + t*(z/h-1) = t*(1-t)*(h-l)^2/(l*h) := by
    field_simp
    unfold z mix
    ring
  rw [eq] at up
  rw [gap] at low
  have q : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (2*t-1)]
  have bound : t*(1-t)*(h-l)^2/(l*h) ≤ 3*(h-l)^2/(8*l*h)*log 2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right q (sq_nonneg (h-l)),
      mul_le_mul_of_nonneg_right two (sq_nonneg (h-l))]
  have cancel (x) : price a x * log 2 = log a - log x :=
    div_mul_cancel₀ _ log2pos.ne'
  have chord : mix t (price a l) (price a h) * log 2 =
      (1-t)*(log a-log l)+t*(log a-log h) := by
    unfold mix
    rw [add_mul,mul_assoc,mul_assoc t,cancel,cancel]
  change mix t (price a l) (price a h) - _ ≤ price a z ∧ price a z ≤ _
  constructor
  · apply le_of_mul_le_mul_right _ log2pos
    rw [sub_mul,chord,cancel]
    linarith only [low.trans bound]
  · apply le_of_mul_le_mul_right _ log2pos
    rw [chord,cancel]
    linarith only [up]

end
end RadiusHistory.Band
#print axioms RadiusHistory.Band.mean
#print axioms RadiusHistory.Band.secant

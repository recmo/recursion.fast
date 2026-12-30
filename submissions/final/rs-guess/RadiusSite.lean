import RadiusBandCell

namespace RadiusHistory.Site
open TiltFloor
open RadiusChord (mix)

def support (m n l h x : ℕ) : ℤ :=
  if l = 0 then ((P:ℤ)*m*Y)/(n*h)-P
  else (4*(P:ℤ)*m*Y*(↑l+↑h-x))/(n*(↑l+↑h)^2)-P

def freq (k m x : ℕ) : ℤ :=
  ((P:ℤ)*((m:ℤ)*x-(k:ℤ)*Y))/(m*Y)

noncomputable section
variable {k m n l h x : ℕ}

theorem round_down {a b : ℤ} (hb : 0 < (b:ℝ)) :
    score (a/b) ≤ (a:ℝ)/((b:ℝ)*P) := by
  have t : (↑(a/b):ℝ)*b ≤ a := by
    have e : 0 < b := by exact_mod_cast hb
    exact_mod_cast Int.ediv_mul_le a e.ne'
  unfold score
  have := sp
  field_simp
  exact t

theorem freq_bound (hm : 0 < m) :
    score (freq k m x) ≤ coord x - k/(m:ℝ) := by
  have := sy
  have := sp
  have h : (0:ℝ) < ↑((m:ℤ)*Y) := by push_cast; positivity
  apply le_trans (round_down h)
  push_cast
  unfold coord
  field_simp
  exact le_of_eq (by ring)

theorem scoreP : score P = 1 := by
  unfold score
  rw [Int.cast_natCast,div_self sp.ne']

theorem support_first (hn : 0 < n) (hh : 0 < h) :
    score (support m n 0 h x) ≤ (m/(n:ℝ))/coord h - 1 := by
  have := sy
  have := sp
  simp only [support,ite_true,Band.score_sub,scoreP]
  refine sub_le_sub ?_ le_rfl
  have e : (0:ℝ) < ↑((n:ℤ)*h) := by push_cast; positivity
  apply le_trans (round_down e)
  push_cast
  unfold coord
  field_simp
  exact le_of_eq (by ring)

theorem support_pos (hn : 0 < n) (hl : 0 < l) :
    score (support m n l h x) ≤
      4*(m/(n:ℝ))*(coord l+coord h-coord x)/(coord l+coord h)^2-1 := by
  have := sy
  have := sp
  simp only [support,hl.ne',ite_false,Band.score_sub,scoreP]
  refine sub_le_sub ?_ le_rfl
  have e : (0:ℝ) < ↑((n:ℤ)*((l:ℤ)+h)^2) := by push_cast; positivity
  apply le_trans (round_down e)
  push_cast
  unfold coord
  field_simp
  exact le_of_eq (by ring)

theorem tangent {l h y p : ℝ} (hl : 0 < l) (hh : 0 ≤ h) (hy : 0 < y) (hp : 0 ≤ p) :
    4*p*(l+h-y)/(l+h)^2 ≤ p/y := by
  field_simp
  linarith only [mul_nonneg hp (sq_nonneg (l+h-2*y))]

theorem support_bound {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (hn : 0 < n) (lh : l < h)
    (hy : 0 < mix t (coord l) (coord h)) :
    mix t (score (support m n l h l)) (score (support m n l h h)) ≤
      (m/(n:ℝ))/mix t (coord l) (coord h)-1 := by
  have hh : 0 < h := by omega
  by_cases e : l = 0
  · have le : mix t (coord l) (coord h) ≤ coord h :=
      (pair_mono lo hi (Band.coord_mono lh.le) le_rfl).trans (Band.same t _).le
    rw [e] at hy le ⊢
    apply le_trans (pair_mono lo hi (support_first hn hh) (support_first hn hh))
    rw [Band.same]
    exact sub_le_sub (div_le_div_of_nonneg_left (by positivity) hy le) le_rfl
  have hl := Nat.pos_of_ne_zero e
  apply le_trans (pair_mono lo hi (support_pos hn hl) (support_pos hn hl))
  apply le_trans _ (sub_le_sub
    (tangent (Band.coord_pos hl) (Band.coord_pos hh).le hy (by positivity)) le_rfl)
  exact le_of_eq (by unfold mix; ring)

theorem frequency_bound {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (hm : 0 < m) :
    mix t (score (freq k m l)) (score (freq k m h)) ≤
      mix t (coord l) (coord h) - k/(m:ℝ) := by
  apply le_trans (pair_mono lo hi (freq_bound hm) (freq_bound hm))
  exact le_of_eq (by unfold mix; ring)

end
end RadiusHistory.Site
#print axioms RadiusHistory.Site.support_bound
#print axioms RadiusHistory.Site.frequency_bound

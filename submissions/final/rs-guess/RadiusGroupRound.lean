import RadiusGroupQuad
import RadiusGroupScalar

namespace RadiusCollect
open RadiusChord RadiusShorten.Grouped Finset
noncomputable section

def Terms.real (x : Terms) (T V R : ℝ) :=
  x.fixed + x.linear*T + x.spread*V + x.square*R

theorem floor_mul (n d : ℤ) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (↑(n/d:ℤ):ℝ)*x*d ≤ n*x := by
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.ediv_mul_le n hd.ne') hx

theorem rounded_le (v : Terms) (d : ℤ) (hd : 0 < d) {T V R : ℝ}
    (ht : 0 ≤ T) (hv : 0 ≤ V) (hr : 0 ≤ R) :
    (v.roundDown d).real T V R * d ≤ v.real T V R := by
  simp only [Terms.real,Terms.roundDown,add_mul]
  have first := floor_mul v.fixed d hd (show (0:ℝ) ≤ 1 by norm_num)
  rw [mul_one,mul_one] at first
  exact add_le_add (add_le_add (add_le_add first (floor_mul _ d hd ht))
    (floor_mul _ d hd hv)) (floor_mul _ d hd hr)

theorem real_contribution (s m r p b den : ℤ) (a : Quad) (q : Quadratic)
    (z : ℝ) (enc : a.encodes q z) (hd : 0 < den) {T V R : ℝ}
    (ht : 0 ≤ T) (hv : 0 ≤ V) (hr : 0 ≤ R) :
    (contribution a s m r p b den).real T V R * den ≤
      s*m*(b*T + p*(r*(q.c+q.h*z^2) + (q.b-2*q.h*z)*T - q.h*(r*R+V))) := by
  obtain ⟨pos,ec,eb,eh⟩ := enc
  apply le_of_mul_le_mul_right _ (Int.cast_pos.mpr pos)
  rw [mul_assoc,← Int.cast_mul]
  unfold contribution
  apply le_trans (rounded_le _ _ (mul_pos hd pos) ht hv hr)
  unfold Terms.real
  dsimp only
  push_cast
  rw [ec,eb,eh]
  exact le_of_eq (by ring)

def variance {κ : Type} [Fintype κ] (u : κ → ℝ) (eta price : ℝ) :=
  let m := (∑ i, u i) / Fintype.card κ
  (∑ i, (u i-m)^2) + eta * ∑ i, price * RadiusHistory.spread (u i)

theorem variance_nonneg {κ : Type} [Fintype κ] (u : κ → ℝ) {eta price : ℝ}
    (he : 0 ≤ eta) (hp : 0 ≤ price) (bounds : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    0 ≤ variance u eta price :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg he
    (sum_nonneg fun i _ => mul_nonneg hp (mul_nonneg (bounds i).1
      (sub_nonneg.mpr (bounds i).2))))

theorem block {κ : Type} [Fintype κ]
    (s m p b den : ℤ) (a : Quad) (q : Quadratic) (z x y eta price : ℝ)
    (enc : a.encodes q z) (hd : 0 < den) (u : κ → ℝ)
    (he : 0 ≤ eta) (hp : 0 ≤ price) (bounds : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    let T := ∑ i, u i
    let R := correction (T/Fintype.card κ) z x y
    (contribution a s m (Fintype.card κ) p b den).real T (variance u eta price) (R^2) * den ≤
      s*m*(b*T+p*quadraticSum u q z x y eta price) := by
  intro T R
  apply le_trans (real_contribution s m _ p b den a q z enc hd
    (sum_nonneg fun i _ => (bounds i).1) (variance_nonneg u he hp bounds) (sq_nonneg R))
  simp only [Int.cast_natCast,quadraticSum,variance,T,R,add_assoc]
  exact le_rfl

end
end RadiusCollect
#print axioms RadiusCollect.block

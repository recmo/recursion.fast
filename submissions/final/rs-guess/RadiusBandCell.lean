import RadiusBandPrice

namespace RadiusHistory.Band
open TiltFloor Real
open RadiusChord (mix)

def loss (l h : ℕ) : ℤ :=
  -((-(3*(P:ℤ)*((h:ℤ)-l)^2))/(8*l*h))

structure Ends where
  ll : ℤ
  lh : ℤ
  ul : ℤ
  uh : ℤ

def columns (k m l h : ℕ) : Ends :=
  let a := k*Y
  if l = 0 then
    let low := down a (m*h)
    let high := -down m a
    ⟨low,low,high,high⟩
  else
    let w := loss l h
    ⟨down a (m*l)-w,down a (m*h)-w,-down (m*l) a,-down (m*h) a⟩

noncomputable section
variable {k m l h x : ℕ}

theorem loss_bound (hl : 0 < l) (hh : 0 < h) :
    3*(coord h-coord l)^2/(8*coord l*coord h) ≤ score (loss l h) := by
  have pos : 8*(l:ℤ)*h ≠ 0 := by positivity
  have test : 3*(P:ℤ)*((h:ℤ)-l)^2 ≤ loss l h * (8*l*h) := by
    unfold loss
    rw [neg_mul]
    exact neg_le_neg_iff.mp (by rw [neg_neg]; exact Int.ediv_mul_le _ pos)
  have f : 3*(P:ℝ)*((h:ℝ)-l)^2 ≤ (loss l h:ℝ)*(8*l*h) := by exact_mod_cast test
  unfold coord score
  have := sp
  have := sy
  field_simp
  linarith

theorem coord_mono (e : l ≤ h) : coord l ≤ coord h :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr e) sy.le

theorem coord_pos (e : 0 < l) : 0 < coord l := div_pos (Nat.cast_pos.mpr e) sy

theorem prices (hk : 0 < k) (hm : 0 < m) (hx : 0 < x)
    (lo : m*x ≤ 2^64*(k*Y)) (hi : k*Y ≤ 2^64*(m*x)) :
    score (down (k*Y) (m*x)) ≤ price (k/(m:ℝ)) (coord x) ∧
    price (k/(m:ℝ)) (coord x) ≤ score (-down (m*x) (k*Y)) := by
  have hy : 0 < Y := by decide
  have id : price (k/(m:ℝ)) (coord x) = price (↑(k*Y:ℕ)) (↑(m*x:ℕ)) := by
    unfold coord price
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  rw [id]
  exact ⟨down_bound (Nat.mul_pos hk hy) (Nat.mul_pos hm hx) lo,
    up_bound (Nat.mul_pos hk hy) (Nat.mul_pos hm hx) hi⟩

theorem score_sub (a b : ℤ) : score (a-b) = score a - score b := by
  unfold score
  rw [Int.cast_sub,sub_div]

theorem dec {a x y : ℝ} (hx : 0 < x) (le : x ≤ y) : price a y ≤ price a x :=
  div_le_div_of_nonneg_right (sub_le_sub_left (log_le_log hx le) _) log2pos.le

theorem same (t a : ℝ) : mix t a a = a := by unfold mix; ring

theorem columns_sound (hk : 0 < k) (hm : 0 < m)
    (smallK : k*Y ≤ 2^64) (smallM : m*Y ≤ 2^64)
    (lh : l < h) (fit : h ≤ Y) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    let y := mix t (coord l) (coord h)
    let e := columns k m l h
    let L := clamped (k/(m:ℝ)) (coord 1) y
    mix t (score e.ll) (score e.lh) ≤ L ∧ L ≤ mix t (score e.ul) (score e.uh) := by
  have ends (i : ℕ) (h0 : 0 < i) (h1 : i ≤ h) :=
    prices hk hm h0
      (((Nat.mul_le_mul_left m (h1.trans fit)).trans smallM).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos hk (by decide : 0 < Y))))
      (smallK.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hm h0)))
  have hh : 0 < h := by omega
  have r := ends h hh le_rfl
  have zero := coord_pos (by decide : 0 < 1)
  have both := coord_mono lh.le
  have y0 : coord l ≤ mix t (coord l) (coord h) :=
    (same t _).symm.le.trans (pair_mono lo hi le_rfl both)
  have y1 : mix t (coord l) (coord h) ≤ coord h :=
    (pair_mono lo hi both le_rfl).trans (same t _).le
  by_cases e : l = 0
  · have one := ends 1 (by decide) hh
    rw [Nat.mul_one] at one
    rw [e] at y1
    simp only [columns,e,ite_true,clamped,same]
    exact ⟨r.1.trans (dec (zero.trans_le (le_max_right _ _))
        (max_le y1 (coord_mono hh))), (dec zero (le_max_right _ _)).trans one.2⟩
  have hl := Nat.pos_of_ne_zero e
  have left := ends l hl lh.le
  have y2 : coord 1 ≤ mix t (coord l) (coord h) := (coord_mono hl).trans y0
  have sec := secant (a := k/(m:ℝ)) (coord_pos hl) (coord_pos hh) lo hi
  simp only [columns,e,ite_false,clamped,max_eq_left y2,score_sub]
  constructor
  · have cost := loss_bound hl hh
    apply le_trans (pair_mono lo hi (sub_le_sub left.1 cost) (sub_le_sub r.1 cost))
    apply le_trans _ sec.1
    exact le_of_eq (by unfold mix; ring)
  · exact sec.2.trans (pair_mono lo hi left.2 r.2)

end
end RadiusHistory.Band
#print axioms RadiusHistory.Band.columns_sound

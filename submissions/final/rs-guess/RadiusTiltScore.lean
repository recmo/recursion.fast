import RadiusTiltFloor

namespace RadiusHistory.TiltFloor
open RadiusChord
noncomputable section

def P : ℕ := 10^7
def score (x : ℤ) := (x : ℝ) / P

def lower (x : ℕ) (e z : ℤ) : Prop := z*Y*S ≤ P*(x:ℤ)*e

def upper (x l h k u v : ℕ) (z : ℤ) : Prop :=
  (P:ℤ)*(4*x*k + ((u:ℤ)-v)*((h:ℤ)-l)) ≤ z*4*Y*S

theorem sp : (0:ℝ) < P := Nat.cast_pos.mpr (by decide)

theorem low {x e w : ℕ} {z : ℤ} (test : lower x ((e:ℤ)-w) z) :
    score z ≤ coord x * (unit e - unit w) := by
  have t : (z:ℝ)*Y*S ≤ P*(x:ℝ)*((e:ℝ)-w) := by unfold lower at test; exact_mod_cast test
  unfold score coord unit
  have := sp
  have := sy
  have := ss
  field_simp
  linarith

theorem high {x l h k u v : ℕ} {z : ℤ} (test : upper x l h k u v z) :
    coord x * unit k + (unit u-unit v)*(coord h-coord l)/4 ≤ score z := by
  have t : (P:ℝ)*(4*x*k + ((u:ℝ)-v)*((h:ℝ)-l)) ≤ z*4*(Y:ℝ)*S := by
    unfold upper at test
    exact_mod_cast test
  unfold score coord unit
  have := sp
  have := sy
  have := ss
  field_simp
  linarith

theorem sound {c l h : ℕ} (hc : c ≤ Y) (lh : l ≤ h) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    {a b d f : ℤ}
    (ll : lower l (value c l) a)
    (rl : lower h ((value c l:ℤ)-debit c l h) b)
    (lu : upper l l h (value c l+1) (value c l+1) (value c h+1) d)
    (ru : upper h l h (value c h+1) (value c l+1) (value c h+1) f) :
    let y := mix t (coord l) (coord h)
    mix t (score a) (score b) ≤ y * gain (coord c) y ∧
    y * gain (coord c) y ≤ mix t (score d) (score f) := by
  have left := low (e := value c l) (w := 0) (z := a) (x := l) (by simpa using ll)
  simp only [unit,Nat.cast_zero,zero_div,sub_zero] at left
  have e := bounds hc lh lo hi
  exact ⟨(pair_mono lo hi left (low rl)).trans e.1,
    e.2.trans (pair_mono lo hi (high lu) (high ru))⟩

end

def down (x : ℕ) (e : ℤ) := ((P:ℤ)*x*e)/((Y:ℤ)*S)

def up (x l h k u v : ℕ) :=
  -((-((P:ℤ)*(4*x*k + ((u:ℤ)-v)*((h:ℤ)-l))))/(4*(Y:ℤ)*S))

theorem down_ok (x : ℕ) (e : ℤ) : lower x e (down x e) := by
  unfold lower down
  rw [mul_assoc]
  exact Int.ediv_mul_le _ (by decide)

theorem up_ok (x l h k u v : ℕ) : upper x l h k u v (up x l h k u v) := by
  unfold upper up
  rw [mul_assoc _ 4, mul_assoc _ (4*(Y:ℤ)),neg_mul]
  exact neg_le_neg_iff.mp (by rw [neg_neg]; exact Int.ediv_mul_le _ (by decide))

structure Scores where
  lowerLeft : ℤ
  lowerRight : ℤ
  upperLeft : ℤ
  upperRight : ℤ

def columns (c l h : ℕ) : Scores :=
  let e := value c l
  let u := e+1
  let v := value c h+1
  ⟨down l e, down h ((e:ℤ)-debit c l h), up l l h u u v, up h l h v u v⟩

theorem columns_sound {c l h : ℕ} (hc : c ≤ Y) (lh : l ≤ h) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    let y := mix t (coord l) (coord h)
    let r := columns c l h
    mix t (score r.lowerLeft) (score r.lowerRight) ≤ y * gain (coord c) y ∧
    y * gain (coord c) y ≤ mix t (score r.upperLeft) (score r.upperRight) :=
  sound hc lh lo hi (down_ok _ _) (down_ok _ _) (up_ok _ _ _ _ _ _) (up_ok _ _ _ _ _ _)

end RadiusHistory.TiltFloor
#print axioms RadiusHistory.TiltFloor.columns_sound

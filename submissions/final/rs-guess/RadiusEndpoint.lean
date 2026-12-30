import RadiusChord
import Mathlib.Analysis.Convex.Mul
import RadiusAlgebra
import Mathlib.Analysis.Complex.ExponentialBounds

namespace RadiusChord
open Real
noncomputable section

def mix (t x y : ℝ) := (1-t)*x + t*y

def gap (a x z : ℝ) := x+a-2*z

def cross (a η x z y v : ℝ) :=
  2*(x-a)*(y-a) + η*(x*(1-y)+y*(1-x)) ≤ 2*gap a x z*gap a y v

theorem interpolate {a η x y z v t : ℝ} (l : 0 ≤ gap a x z) (r : 0 ≤ gap a y v)
    (ll : cross a η x z x z) (lr : cross a η x z y v) (rr : cross a η y v y v)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    0 ≤ gap a (mix t x y) (mix t z v) ∧
    (mix t x y-a)^2+η*mix t x y*(1-mix t x y) ≤ (gap a (mix t x y) (mix t z v))^2 := by
  unfold cross at *
  unfold gap mix at *
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hi) l,mul_nonneg lo r]
  · linarith only [mul_le_mul_of_nonneg_left ll (sq_nonneg (1-t)),
      mul_le_mul_of_nonneg_left lr (mul_nonneg (sub_nonneg.mpr hi) lo),
      mul_le_mul_of_nonneg_left rr (sq_nonneg t)]

def base (r x : ℝ) := 1-x+x/r

theorem interpolate_power {a r c x y z v t : ℝ} {D : ℕ}
    (cx : 0 ≤ base r x) (cy : 0 ≤ base r y) (hc : 0 ≤ c)
    (l : z + c * base r x ^ D ≤ a) (h : v + c * base r y ^ D ≤ a)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    mix t z v + c * base r (mix t x y) ^ D ≤ a := by
  have ht := sub_nonneg.mpr hi
  have bound := (convexOn_pow (𝕜 := ℝ) D).2 (show base r x ∈ Set.Ici 0 from cx)
    (show base r y ∈ Set.Ici 0 from cy) ht lo (sub_add_cancel _ _)
  simp only [smul_eq_mul] at bound
  rw [show base r (mix t x y) = (1-t)*base r x + t*base r y by unfold mix base; ring]
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left bound hc, mul_le_mul_of_nonneg_left l ht,
    mul_le_mul_of_nonneg_left h lo]

structure Shape where
  k : ℕ
  m : ℕ
  eta : ℕ
  degree : ℕ

def coord (x : ℕ) : ℚ := x / (2^20:ℚ)
def height (u : ℕ) : ℚ := u / (10^7*2^40:ℚ) - 6

def qcross (a η x z y v : ℚ) : Bool :=
  decide (2*(x-a)*(y-a) + η*(x*(1-y)+y*(1-x)) ≤ 2*(x+a-2*z)*(y+a-2*v))

def lowerLog (j : ℕ) := RadiusLog.lower j 4 (2^80) 24

def cost (D j top : ℕ) : ℚ :=
  (top:ℚ) / 10000000 / (271828/100000 * D * (693147/1000000) * lowerLog j / 2^24)

def powerOK (D j top : ℕ) (a x z : ℚ) : Bool :=
  decide (0 ≤ 1-x+x/(j/4:ℚ)) &&
  decide (z + cost D j top * (1-x+x/(j/4:ℚ)) ^ D ≤ a)

def ratFlip (f : Bool) (x : ℚ) := if f then 1-x else x
def ratShift (f : Bool) (a x z : ℚ) := if f then z+1-a-x else z

def endpoints (s : Shape) (p : Piece) : Bool :=
  let a := (s.k:ℚ) / s.m
  let η := (s.eta:ℚ) / 1000
  let x := coord p.l
  let y := coord p.r
  let z := height p.u
  let v := height p.v
  match p.source with
  | .second =>
    decide (0 ≤ x+a-2*z) && decide (0 ≤ y+a-2*v) &&
    qcross a η x z x z && qcross a η x z y v && qcross a η y v y v
  | .tilt f j n d top =>
    Nat.blt 4 j && Nat.blt 0 d && Nat.blt 0 (lowerLog j) &&
    decide ((s.degree:ℚ)*ratFlip f a ≤ (n:ℚ)/d) &&
    Nat.ble (j^n * 10000000^d) (top^d * 4^n) &&
    powerOK s.degree j top (ratFlip f a) (ratFlip f x) (ratShift f a x z) &&
    powerOK s.degree j top (ratFlip f a) (ratFlip f y) (ratShift f a y v)

end
end RadiusChord

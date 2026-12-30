import RadiusRationalTilt
import RadiusBinaryBlocks

namespace RadiusHistory
open RadiusBinaryBlocks RadiusChord
namespace TiltFloor

def Y : ℕ := 10^10
def S : ℕ := 10^13
def B : ℕ := 4096*Y
def den (c x : ℕ) := B-3*c+3*x
def value (c x : ℕ) := S*B^tiltDegree/den c x^tiltDegree
def debit (c l h : ℕ) :=
  (3*4096*(h-l)*(value c l+1)+(den c l-1))/den c l

noncomputable section
def coord (x : ℕ) := (x:ℝ)/Y
def unit (z : ℕ) := (z:ℝ)/S
variable {c l h x : ℕ}

theorem sy : (0:ℝ) < Y := Nat.cast_pos.mpr (by decide)
theorem ss : (0:ℝ) < S := Nat.cast_pos.mpr (by decide)
theorem sb : (0:ℝ) < B := Nat.cast_pos.mpr (by decide)

theorem pos (hc : c ≤ Y) : 0 < den c x := by
  unfold den B
  have : 0 < Y := by decide
  omega

theorem denom (hc : c ≤ Y) : factor (coord c) (coord x) = (den c x:ℝ)/B := by
  have e : 3*c ≤ B := by unfold B; omega
  unfold factor coord den
  rw [Nat.cast_add,Nat.cast_sub e]
  unfold B
  push_cast
  have := sy
  field_simp
  ring

theorem floor (hc : c ≤ Y) :
    unit (value c x) ≤ gain (coord c) (coord x) ∧
    gain (coord c) (coord x) ≤ unit (value c x+1) := by
  have e := floor_bounds (S*B^tiltDegree) (pow_pos (pos (x := x) hc) tiltDegree)
  unfold unit value gain
  rw [denom hc,div_pow,inv_div,Nat.cast_add,Nat.cast_one,div_le_iff₀ ss,le_div_iff₀ ss]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_div_assoc,mul_comm (S:ℝ)] at e
  exact e

theorem ceiling (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (((a+(b-1))/b:ℕ):ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
  have e := Nat.lt_mul_div_succ (a+(b-1)) hb
  rw [mul_add,mul_one,mul_comm] at e
  exact_mod_cast (show a ≤ (a+(b-1))/b*b by omega)

theorem slope (hc : c ≤ Y) (lh : l ≤ h) :
    unit (value c l+1)*3*(coord h-coord l)/factor (coord c) (coord l) ≤ unit (debit c l h) := by
  have e := ceiling (3*4096*(h-l)*(value c l+1)) (den c l) (pos hc)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub lh] at e
  rw [denom hc]
  unfold unit debit coord
  rw [le_div_iff₀ ss]
  apply le_trans _ e
  have hz : (0:ℝ) < den c l := Nat.cast_pos.mpr (pos hc)
  have := ss
  have := sy
  unfold B
  push_cast
  field_simp
  exact le_of_eq (by ring)

theorem bounds (hc : c ≤ Y) (lh : l ≤ h) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    let y := mix t (coord l) (coord h)
    let e := unit (value c l)
    let u := unit (value c l+1)
    let v := unit (value c h+1)
    let gap := (u-v)*(coord h-coord l)/4
    mix t (coord l*e) (coord h*(e-unit (debit c l h))) ≤ y * gain (coord c) y ∧
    y * gain (coord c) y ≤ mix t (coord l*u+gap) (coord h*v+gap) := by
  have vu : value c h ≤ value c l :=
    Nat.div_le_div_left (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ lh) _)
      tiltDegree) (pow_pos (pos hc) _)
  apply tilt_pair ((div_le_one sy).mpr (Nat.cast_le.mpr hc))
    (div_nonneg (Nat.cast_nonneg _) sy.le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr lh) sy.le)
    lo hi (floor hc).1 (floor hc).2 (floor hc).2 _ (slope hc lh)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right vu _)) ss.le

end
end TiltFloor
end RadiusHistory
#print axioms RadiusHistory.TiltFloor.bounds

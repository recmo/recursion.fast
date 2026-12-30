import RadiusL2Cell
import RadiusL2Partition

namespace RadiusL2.Numeric
open RadiusCollect
noncomputable section

def maskPay (ps : List Piece) (p : Bool) (N l h x y t : ℕ) (b c r : ℤ) :=
  b*per x t+divide (c*(hit x t).lo) y+r*subtotal ps p N l h x y

def starPay (x y t : ℕ) (a b : ℤ) := a*per x t+divide (b*(hit y t).hi) x

namespace Cell
variable {x y : ℕ} {z : ℝ} (C : Cell x y z)
include C

theorem mask {p : Bool} {N t l h : ℕ} {ps : List Piece}
    (hn : 0 < N) (ok : joined t 0 ps = true) (hl : l ≤ D) (hh : h ≤ D)
    {b c r : ℤ} (hb : 0 ≤ val b) (hc : 0 ≤ val c) (hr : 0 ≤ val r) :
    amount (maskPay ps p N l h x y t b c r) ≤
      trimSite t (val b) (val c) (val r) (error N)
        (fun i => nextHit i (point l)) (fun i => nextHit i (point h))
        (schedule ps) z (side p)/z := by
  have pair := (Fraction.enclose (hit_exact C.left t)).1.trans
    (next_mono t (point_valid C.left).1 C.lo C.upper)
  have pay : amount (c*(hit x t).lo) ≤ val c*nextHit t z := by
    rw [mul_unit]
    exact mul_le_mul_of_nonneg_left pair hc
  have e := subtotal_le (p:=p) hn ok hl hh C.left C.right C.lo C.hi
  rw [maskPay,amount_add,amount_add,mul_unit,amount_mul,trimSite,starGain,
    add_div,add_div,mul_div_assoc,mul_right_comm (val r),mul_div_cancel_right₀ _ C.pos.ne']
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.per_le t) hb)
    (C.low pay (mul_nonneg hc (next_nn t ⟨C.pos.le,C.upper⟩))))
    (mul_le_mul_of_nonneg_left e hr)

theorem star (t : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 0) (hx : 0 < x) :
    amount (starPay x y t a b) ≤ starGain (val a) (val b) t z / z := by
  have pair := (next_mono t C.pos.le C.hi (point_valid C.right).2).trans
    (Fraction.enclose (hit_exact C.right t)).2
  have pay : amount (b*(hit y t).hi) ≤ val b*nextHit t z := by
    rw [mul_unit]
    exact mul_le_mul_of_nonpos_left pair (val_np hb)
  rw [starPay,amount_add,mul_unit,starGain,add_div,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (C.per_le t) (val_nn ha))
    (C.high pay (mul_nonpos_of_nonpos_of_nonneg (val_np hb)
      (next_nn t ⟨C.pos.le,C.upper⟩)) hx)

end Cell
end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.Cell.mask
#print axioms RadiusL2.Numeric.Cell.star

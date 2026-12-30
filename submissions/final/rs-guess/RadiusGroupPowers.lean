import RadiusGroupDecimal

namespace RadiusCollect
open RadiusBinaryBlocks RadiusHistory.TiltFloor
noncomputable section

def length : Option Tree → ℕ
  | none => 0
  | some t => t.len

def power (x : ℕ) : Option Tree → Digits
  | none => ⟨binaryScale,0⟩
  | some t => (t.roundAt binaryScale Y x).last

theorem grid_pos : 0 < Y := by decide

variable {x : ℕ} (fit : x ≤ Y)

theorem power_lower (hx : x ≤ Y) (a : Option Tree) :
    Below ((power x a).value binaryScale) (term (coord x) (length a))
      ((allowanceAt (length a):ℝ)/binaryScale) := by
  cases a with
  | none =>
    have hp : (binaryScale:ℝ) ≠ 0 := by norm_num [binaryScale]
    constructor <;> simp [power,length,Digits.value,Pair.mass,term,hp,allowanceAt]
  | some t =>
    have h := (t.valid binary_pos grid_pos hx).last
    have e : t.len = (t.roundAt binaryScale Y x).len := (t.valid binary_pos grid_pos hx).length
    rw [← e] at h
    exact ⟨h.zero,h.pos,h.miss,h.one,h.loss.trans (round_err t.len)⟩

def sumDigits (x : ℕ) (a : Option Tree) (r : Tree) :=
  (power x a).product (r.roundAt binaryScale Y x).sum binaryScale

def indexDigits (x : ℕ) (a : Option Tree) (r : Tree) :=
  (power x a).product (r.roundAt binaryScale Y x).weighted binaryScale

include fit

theorem power_decimal (a : Option Tree) :
    Decimal (power x a) (term (coord x) (length a)) (allowanceAt (length a)) :=
  enclose (power_lower fit a) le_rfl

theorem sum_decimal (a : Option Tree) (r : Tree) :
    Decimal (sumDigits x a r) (interval (coord x) (length a) r.len)
      (r.len*allowanceAt (length a+r.len)) := by
  apply enclose _ (sum_err (length a) r.len)
  cases a with
  | none =>
    simp only [length,Nat.cast_zero,zero_add]
    exact initial_bound r binary_pos grid_pos fit
  | some t => exact interval_bound t r binary_pos grid_pos fit

theorem index_decimal (a : Option Tree) (r : Tree) :
    units (down (indexDigits x a r).one) ≤ index (length a+1) r.len (coord x) := by
  obtain ⟨e,g⟩ := (r.valid binary_pos grid_pos fit).weighted
  have h := index_lower _ _ _ (power_lower fit a) g
  exact lower_decimal ((product_round binary_pos _ _).one.trans h)

end
end RadiusCollect
#print axioms RadiusCollect.index_decimal

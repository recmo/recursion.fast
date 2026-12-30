import RadiusGroupAnalytic

namespace RadiusCollect
open RadiusBinaryBlocks
noncomputable section

def binaryScale : ℕ := 2^72
def decimalScale : ℕ := 10^11
def down (x : ℕ) := x*decimalScale/binaryScale
def up (x e : ℕ) := (x*decimalScale+e*decimalScale+binaryScale-1)/binaryScale
def units (x : ℕ) := (x:ℝ)/decimalScale

theorem binary_pos : 0 < binaryScale := by decide
theorem decimal_pos : 0 < (decimalScale:ℝ) := by norm_num [decimalScale]

theorem lower_decimal {x : ℕ} {a : ℝ} (h : (x:ℝ)/binaryScale ≤ a) :
    units (down x) ≤ a := by
  apply (div_le_iff₀ decimal_pos).mpr
  apply (floor_bounds (x*decimalScale) binary_pos).1.trans
  rw [Nat.cast_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h decimal_pos.le

structure Decimal (x : Digits) (p : Pair) (e : ℕ) : Prop where
  missLow : units (down x.miss) ≤ p.miss
  missHigh : p.miss ≤ units (up x.miss e)
  massLow : units (down (x.miss+x.one)) ≤ p.mass
  massHigh : p.mass ≤ units (up (x.miss+x.one) e)

theorem enclose {x : Digits} {p : Pair} {a : ℝ} {e : ℕ}
    (b : Below (x.value binaryScale) p a) (err : a ≤ (e:ℝ)/binaryScale) :
    Decimal x p e := by
  have one := b.ends.1
  have two := b.ends.2
  have mass : (x.value binaryScale).mass = (↑(x.miss+x.one:ℕ):ℝ)/binaryScale := by
    simp [Digits.value,Pair.mass,add_div]
  rw [mass] at two
  exact ⟨lower_decimal one.1,(le_div_iff₀ decimal_pos).mpr
    (decimal binary_pos one.1 (one.2.trans (add_le_add (le_refl _) err))).2,
    lower_decimal two.1,(le_div_iff₀ decimal_pos).mpr
    (decimal binary_pos two.1 (two.2.trans (add_le_add (le_refl _) err))).2⟩

def allowanceAt (n : ℕ) := 4*n-2

theorem round_err (n : ℕ) : err n (1/(binaryScale:ℝ)) ≤ (allowanceAt n:ℝ)/binaryScale := by
  rw [err,mul_one_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have e : 4*n ≤ allowanceAt n + 2 := by unfold allowanceAt; omega
  rw [sub_le_iff_le_add]
  exact_mod_cast e

theorem sum_err (j r : ℕ) :
    r * err ((j:ℝ)+r) (1/(binaryScale:ℝ)) ≤ (↑(r*allowanceAt (j+r):ℕ):ℝ)/binaryScale := by
  rw [Nat.cast_mul,mul_div_assoc]
  have h := round_err (j+r)
  rw [Nat.cast_add] at h
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

end
end RadiusCollect
#print axioms RadiusCollect.enclose

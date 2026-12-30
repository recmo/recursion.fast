import RadiusL2Constants

namespace RadiusL2.Numeric
open RadiusShorten
noncomputable section

def Q : ℕ := 2^64
def D : ℕ := 100000000
def val (x : ℤ) := (x:ℝ)/U
def log (a b : ℕ) : ℤ := (lg (a*Q) b:ℤ) - 64*U

theorem quote {a b : ℕ} (hb : 0 < b) (ha : b ≤ a*Q) :
    val (log a b) ≤ bits ((a:ℝ)/b) := by
  have ap : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at ha; omega)
  have e := lg_le hb ha
  have eq : (Q:ℝ) = 2^64 := by rw [Q,Nat.cast_pow,Nat.cast_ofNat]
  rw [Nat.cast_mul,eq,bits_div (by positivity) (by positivity),bits_mul (by positivity)
    (by positivity),bits_pow,bits_two] at e
  rw [bits_div (by positivity) (by positivity),val,log,Int.cast_sub,Int.cast_natCast,
    Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,sub_div,
    mul_div_cancel_right₀ _ (by norm_num [U] : (U:ℝ) ≠ 0)]
  unfold scaledLog at e
  norm_num only [Nat.cast_ofNat] at e
  linarith only [e]

theorem val_add (x y : ℤ) : val (x+y) = val x+val y := by
  rw [val,Int.cast_add,add_div]; rfl

theorem val_sub (x y : ℤ) : val (x-y) = val x-val y := by
  rw [val,Int.cast_sub,sub_div]; rfl

theorem val_mul (n : ℕ) (x : ℤ) : val (n*x) = n*val x := by
  rw [val,Int.cast_mul,Int.cast_natCast,mul_div_assoc]; rfl

theorem val_mono {x y : ℤ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem val_U (x : ℤ) : val (x*U) = x := by
  rw [val,Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ (by norm_num [U] : (U:ℝ) ≠ 0)]

def pairs (t : ℕ) := t*(t-1)/2

theorem pairs_eq (t : ℕ) : pairs t = t.choose 2 := (Nat.choose_two_right t).symm

theorem cancel_price {t : ℕ} (A : PairPrior t) {w z : ℝ} (hw : 0 < w)
    (hz : 0 < z) (rel : A.b = A.a*z) :
    pairPrice A w = bits (((2:ℝ)^64/(101+w))*z) := by
  rw [pairPrice,rel,bits_mul A.ha hz,bits_mul (by positivity) hz]
  ring

end
end RadiusL2.Numeric

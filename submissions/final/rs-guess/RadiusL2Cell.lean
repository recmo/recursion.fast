import RadiusL2PairBonus

namespace RadiusL2.Numeric
open RadiusCollect RadiusShorten
noncomputable section

structure Cell (x y : ℕ) (z : ℝ) : Prop where
  left : x ≤ D
  right : y ≤ D
  lo : point x ≤ z
  hi : z ≤ point y
  pos : 0 < z

def divide (n : ℤ) (x : ℕ) : ℤ := n*D/x

theorem su : 0 < (S:ℝ)*U := mul_pos sp (by norm_num [U])

theorem divide_le (n : ℤ) {x : ℕ} (h : 0 < x) :
    amount (divide n x) ≤ amount n/point x := by
  have hd := dp
  rw [amount,amount,point,divide,div_le_iff₀ su]
  apply floor_le h
  rw [Int.cast_mul,Int.cast_natCast]
  have := su
  have hs := sp
  have hu : (0:ℝ) < U := by norm_num [U]
  apply le_of_eq
  field_simp

theorem amount_mono {a b : ℤ} (h : a ≤ b) : amount a ≤ amount b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) su.le

theorem amount_mul (a : ℤ) (b : ℤ) : amount (a*b) = val a*signed b := by
  rw [amount,val,signed,Int.cast_mul,mul_comm (S:ℝ),div_mul_div_comm]

theorem val_nn {a : ℤ} (h : 0 ≤ a) : 0 ≤ val a := by unfold val; positivity

theorem val_np {a : ℤ} (h : a ≤ 0) : val a ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (by positivity)

def first (x t : ℕ) : Fraction := ⟨D^t-(D-x)^t,D^t⟩

theorem first_exact {x : ℕ} (hx : x ≤ D) (t : ℕ) :
    (first x t).Exact (firstHit t (point x)) := by
  have hd : 0 < D := by decide
  have e := tail_nn t 1 (point_valid hx)
  rw [tail_one] at e
  apply Fraction.sub_exact (by positivity) e
  rw [firstHit,point,show 1-(x:ℝ)/D = ((D:ℝ)-x)/D by field_simp,div_pow,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hx]
  field_simp

def per (x t : ℕ) := t*(first x (t-1)).lo

namespace Cell
variable {x y : ℕ} {z : ℝ} (C : Cell x y z)
include C

theorem upper : z ≤ 1 := C.hi.trans (point_valid C.right).2
theorem right_pos : 0 < y := by
  by_contra! h
  have e := C.pos.trans_le C.hi
  simp [point,show y = 0 by omega] at e

theorem per_le (t : ℕ) : unit (per x t) ≤ multimean t z / z := by
  have h := tail_mono (t-1) 1 (point_valid C.left).1 C.lo C.upper
  rw [tail_one,tail_one] at h
  rw [per,unit,Nat.cast_mul,mul_div_assoc,multimean,mul_right_comm, mul_div_cancel_right₀ _ C.pos.ne']
  exact mul_le_mul_of_nonneg_left ((Fraction.enclose (first_exact C.left _)).1.trans h)
    (Nat.cast_nonneg _)

theorem low {v : ℝ} {a : ℤ} (av : amount a ≤ v) (hv : 0 ≤ v) :
    amount (divide a y) ≤ v/z :=
  (divide_le _ C.right_pos).trans ((div_le_div_of_nonneg_right av (C.pos.le.trans C.hi)).trans
    (div_le_div_of_nonneg_left hv C.pos C.hi))

theorem high {v : ℝ} {a : ℤ} (av : amount a ≤ v) (hv : v ≤ 0) (hx : 0 < x) :
    amount (divide a x) ≤ v/z := by
  have px : 0 < point x := by unfold point D; positivity
  apply (divide_le _ hx).trans
  apply (div_le_div_of_nonneg_right av px.le).trans
  rw [div_le_div_iff₀ px C.pos]
  exact mul_le_mul_of_nonpos_left C.lo hv

theorem pair (t : ℕ) {price : ℤ} (hp : 0 ≤ val price) :
    amount (divide (pairPay t x price) y) ≤ pairGain (val price) t z / z := by
  have q := pair_pay C.left C.lo C.upper t hp
  apply C.low q
  exact le_trans (by
    rw [pairPay,amount_add,mul_unit]
    exact add_nonneg (mul_nonneg hp (by unfold unit; positivity))
      (by unfold amount; positivity)) q

end Cell
end
end RadiusL2.Numeric

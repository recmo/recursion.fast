import RadiusAuxBlocks

namespace RadiusHistory.AuxDebit
open Finset RadiusChord
noncomputable section

structure Cell where
  l : ℝ
  h : ℝ
  θ : ℝ
  left : 0 ≤ l
  order : l ≤ h
  right : h ≤ 1
  low : 0 ≤ θ
  high : θ ≤ 1

def power (n : ℕ) (x : ℝ) := (1-x)^n
def geom (n : ℕ) (x : ℝ) := ∑ i ∈ range n, power i x

namespace Cell
variable (I : Cell)

def y := mix I.θ I.l I.h
def delta := I.h-I.l
def u := I.θ*(1-I.θ)
def diff (n : ℕ) := power n I.l - power n I.h
def err (f : ℝ → ℝ) := mix I.θ (f I.l) (f I.h) - f I.y

theorem inside : I.l ≤ I.y ∧ I.y ≤ I.h := by
  unfold y mix
  constructor <;> nlinarith only [I.order,I.low,I.high]

theorem weight : 0 ≤ I.u ∧ I.u ≤ 1/4 := by
  unfold u
  exact ⟨mul_nonneg I.low (sub_nonneg.mpr I.high),by nlinarith only [sq_nonneg (2*I.θ-1)]⟩

theorem diff_nn (n : ℕ) : 0 ≤ I.diff n :=
  sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr I.right) (sub_le_sub_left I.order _) n)

def price (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1-x)*price x n + I.delta*I.diff n

theorem price_nn {x : ℝ} (hx : x ≤ 1) (n : ℕ) : 0 ≤ I.price x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [price]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx) ih)
      (mul_nonneg (sub_nonneg.mpr I.order) (I.diff_nn n))

theorem step (n : ℕ) :
    I.err (power (n+1)) = (1-I.y)*I.err (power n) + I.u*I.delta*I.diff n := by
  simp only [err,diff,power,pow_succ,y,mix,u,delta]
  ring

theorem bounds (n : ℕ) :
    I.u*I.price I.h n ≤ I.err (power n) ∧ I.err (power n) ≤ I.u*I.price I.l n := by
  induction n with
  | zero => simp [err,power,mix,price]
  | succ n ih =>
    rw [I.step,price,price]
    have nn := sub_nonneg.mpr (I.inside.2.trans I.right)
    have low := mul_le_mul_of_nonneg_left ih.1 nn
    have high := mul_le_mul_of_nonneg_left ih.2 nn
    constructor
    · nlinarith only [low,mul_nonneg (sub_nonneg.mpr I.inside.2)
        (mul_nonneg I.weight.1 (I.price_nn I.right n))]
    · nlinarith only [high,mul_nonneg (sub_nonneg.mpr I.inside.1)
        (mul_nonneg I.weight.1 (I.price_nn (I.order.trans I.right) n))]

theorem prices (n : ℕ) :
    I.price I.l (n+1) = I.delta*(n+1:ℝ)*power n I.l - I.diff (n+1) ∧
    I.price I.h (n+1) = I.diff (n+1) - I.delta*(n+1:ℝ)*power n I.h := by
  induction n with
  | zero => norm_num [price,power,diff,delta]
  | succ n ih =>
    rw [price,ih.1,price,ih.2]
    simp only [diff,power,pow_succ,delta,Nat.cast_succ]
    constructor <;> ring

def sumPrice (x : ℝ) (n : ℕ) := ∑ i ∈ range n, I.price x i

theorem sums (x : ℝ) (n : ℕ) :
    x*I.sumPrice x n = I.delta*(geom n I.l-geom n I.h) - I.price x n := by
  induction n with
  | zero => simp [sumPrice,geom,price]
  | succ n ih =>
    unfold sumPrice geom at *
    rw [sum_range_succ,sum_range_succ,sum_range_succ,mul_add,ih,price,diff]
    ring

theorem sum_bounds (n : ℕ) :
    I.u*I.sumPrice I.h n ≤ I.err (geom n) ∧ I.err (geom n) ≤ I.u*I.sumPrice I.l n := by
  have eq : I.err (geom n) = ∑ i ∈ range n, I.err (power i) := by
    simp only [err,geom,mix,mul_sum,sum_sub_distrib,sum_add_distrib]
  rw [eq,sumPrice,sumPrice,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun i _ => (I.bounds i).1, sum_le_sum fun i _ => (I.bounds i).2⟩

end Cell
end
end RadiusHistory.AuxDebit

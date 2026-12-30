import RadiusL2Binomial
import RadiusL2BlockRound

namespace RadiusL2.Numeric
open RadiusCollect RadiusShorten Finset
noncomputable section

def tailPay (t x : ℕ) : Fraction :=
  let q := tally t x 15
  ⟨q.weight*D^t-q.debit*common t x,D^t⟩

theorem pay_exact {x : ℕ} (hx : x ≤ D) (t : ℕ) :
    (tailPay t x).Exact (∑ i ∈ Ico 2 17, income t x i) := by
  have hn : 0 ≤ ∑ i ∈ Ico 2 17, income t x i :=
    sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (tail_nn _ _ (point_valid hx))
  have hd : 0 < D := by decide
  unfold tailPay
  apply Fraction.sub_exact (by positivity) hn
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  exact (tally_eq hx t (by decide : 15 ≤ 15)).2

def amount (v : ℤ) := (v:ℝ)/(S*U:ℝ)

theorem tail_pay {x : ℕ} (hx : x ≤ D) {y : ℝ} (xy : point x ≤ y) (hy : y ≤ 1) (t : ℕ) :
    amount (tailPay t x).lo ≤ ∑ i ∈ Ico 2 17, slope 2 (i+1)*tail t (i+1) y := by
  have hu : (0:ℝ) < U := by norm_num [U]
  have h := div_le_div_of_nonneg_right (Fraction.enclose (pay_exact hx t)).1 hu.le
  rw [unit,div_div,Selection.sum_div] at h
  rw [amount,Int.cast_natCast]
  apply le_trans h
  apply sum_le_sum
  intro i hi
  rw [income,mul_div_right_comm]
  have p := tick_le (mem_Ico.mp hi).1
  have nn : 0 ≤ scaledLog (tick i) := by unfold scaledLog; positivity
  exact mul_le_mul p (tail_mono _ _ (point_valid hx).1 xy hy)
    (tail_nn _ _ (point_valid hx)) (nn.trans p)

def pairPay (t x : ℕ) (price : ℤ) := price*(hit x t).lo+(tailPay t x).lo

theorem mul_unit (a : ℤ) (b : ℕ) : amount (a*b) = val a*unit b := by
  rw [amount,val,unit,Int.cast_mul,Int.cast_natCast,mul_comm (S:ℝ),div_mul_div_comm]

theorem amount_add (a b : ℤ) : amount (a+b) = amount a+amount b := by
  rw [amount,Int.cast_add,add_div]; rfl

theorem pair_pay {x : ℕ} (hx : x ≤ D) {y : ℝ} (xy : point x ≤ y)
    (hy : y ≤ 1) (t : ℕ) {price : ℤ} (hp : 0 ≤ val price) :
    amount (pairPay t x price) ≤ pairGain (val price) t y := by
  rw [pairPay,amount_add,mul_unit,pairGain]
  exact add_le_add (mul_le_mul_of_nonneg_left ((Fraction.enclose (hit_exact hx t)).1.trans
    (next_mono _ (point_valid hx).1 xy hy)) hp) (tail_pay hx xy hy t)

end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.pair_pay

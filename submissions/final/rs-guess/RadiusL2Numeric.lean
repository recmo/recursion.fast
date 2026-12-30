import RadiusL2Certificate
import RadiusLogPrice

namespace RadiusL2.Numeric
open RadiusShorten Finset
noncomputable section

def lg (a b : ℕ) := RadiusLog.lower a b (2^80) 24

theorem lg_le {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) :
    scaledLog (lg a b) ≤ bits ((a:ℝ)/b) :=
  scaled_bound (hb.trans_le ha) hb (RadiusLog.lower_spec hb ha (by decide : 0 < 2^80) 24)

def gap (h : ℕ) := lg (h*(h-100)) ((h+1)*(h-101))

theorem gap_le {h : ℕ} (hh : 102 ≤ h) :
    scaledLog (gap h) ≤ drop 101 h := by
  have pos : 0 < h-101 := by omega
  have hm : 0 < h-100 := by omega
  have hp : 0 < h := by omega
  have step : (h+1)*(h-101) ≤ h*(h-100) := by
    rw [show h-100 = h-101+1 by omega,add_mul,mul_add,one_mul,mul_one]
    omega
  have q := lg_le (by positivity) step
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    bits_div (by positivity) (by positivity),bits_mul (by positivity) (by positivity),
    bits_mul (by positivity) (by positivity),Nat.cast_sub (by omega : 100 ≤ h),
    Nat.cast_sub (by omega : 101 ≤ h)] at q
  have h' : (102:ℝ) ≤ h := by exact_mod_cast hh
  unfold gap drop slope
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,bits_div (by positivity) (by linarith),
    bits_div (by positivity) (by linarith),
    show (h:ℝ)+1-101 = h-100 by ring]
  norm_num at q
  linarith only [q]

def denom (h : ℕ) := 256000000000000*h^3
def num (h : ℕ) := 8635904000000000*h^3-27*134734^4
def item (h : ℕ) := gap h*num h/denom h

theorem num_eq {h : ℕ} (hh : 102 ≤ h) :
    (num h:ℝ)/denom h = target-101-27*target^4/(256*(h:ℝ)^3) := by
  have hp : 0 < h := by omega
  have le : 27*134734^4 ≤ 8635904000000000*h^3 :=
    le_trans (by decide : 27*134734^4 ≤ 8635904000000000*102^3)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 3))
  unfold num denom target
  rw [Nat.cast_sub le]
  push_cast
  field_simp
  ring

theorem floor_mul (x y : ℕ) {z : ℕ} (hz : 0 < z) :
    scaledLog (x*y/z) ≤ scaledLog x*((y:ℝ)/z) := by
  have e : (↑(x*y/z:ℕ):ℝ)*z ≤ (x:ℝ)*y := by exact_mod_cast Nat.div_mul_le_self (x*y) z
  have hu : (0:ℝ) < U := by norm_num [U]
  unfold scaledLog
  field_simp
  exact e

theorem item_le {h : ℕ} (hh : 102 ≤ h) :
    scaledLog (item h) ≤ drop 101 h*(target-101-27*target^4/(256*(h:ℝ)^3)) := by
  have : 0 < h := by omega
  rw [← num_eq hh]
  exact (floor_mul _ _ (by unfold denom; positivity)).trans
    (mul_le_mul_of_nonneg_right (gap_le hh) (by positivity))

def total (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (lg 590 489*33734/1000)
    (fun i a => a + item (102+i)) n

theorem total_le (n : ℕ) :
    scaledLog (total n) ≤ slope 101 590*(target-101) +
      ∑ h ∈ Ico 102 (102+n), drop 101 h*(target-101-27*target^4/(256*(h:ℝ)^3)) := by
  induction n with
  | zero =>
    rw [add_zero,Ico_self,sum_empty,add_zero]
    apply (floor_mul (lg 590 489) 33734 (by decide : 0 < 1000)).trans
    have e := lg_le (by decide : 0 < 489) (by decide : 489 ≤ 590)
    norm_num [slope,target] at e ⊢
    linarith only [e]
  | succ n ih =>
    rw [← Nat.add_assoc 102 n 1,sum_Ico_succ_top (by omega : 102 ≤ 102+n),← add_assoc]
    change scaledLog (total n + item (102+n)) ≤ _
    rw [scaledLog,Nat.cast_add,add_div]
    exact add_le_add ih (item_le (by omega))

end
end RadiusL2.Numeric

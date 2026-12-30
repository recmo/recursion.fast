import RadiusAuxBounds

namespace RadiusHistory.AuxDebit.Cell
open Finset
noncomputable section

/-- Raw bounds on the endpoint differences and previous powers.
All values use scale m, and n is one less than the trial length. -/
structure Inputs (C : Cell) (n : ℕ) (m : ℝ) where
  p : ℝ
  P : ℝ
  s : ℝ
  S : ℝ
  a : ℝ
  A : ℝ
  b : ℝ
  B : ℝ
  dp : p ≤ m*C.diff n
  dP : m*C.diff n ≤ P
  ds : s ≤ m*(geom n C.l - geom n C.h)
  dS : m*(geom n C.l - geom n C.h) ≤ S
  la : a ≤ m*n*power (n-1) C.l
  ha : m*n*power (n-1) C.l ≤ A
  lb : b ≤ m*n*power (n-1) C.h
  hb : m*n*power (n-1) C.h ≤ B

variable {C : Cell} {n : ℕ} {m : ℝ} (f : Inputs C n m)

def Inputs.U := (m*C.delta)*f.A - m*f.p
def Inputs.V := max 0 (m*f.p - (m*C.delta)*f.B)
def Inputs.R := (m*C.delta)*(f.S-f.a) + m*f.P
def Inputs.T := max 0 ((m*C.delta)*(f.s+f.b) - m*f.P)

theorem prices_at (C : Cell) (hn : 1 ≤ n) :
    C.price C.l n = C.delta*n*power (n-1) C.l - C.diff n ∧
    C.price C.h n = C.diff n - C.delta*n*power (n-1) C.h := by
  cases n with
  | zero => omega
  | succ k => simpa only [Nat.cast_succ,Nat.succ_sub_one] using C.prices k

theorem Inputs.prices (hm : 0 < m) (hn : 1 ≤ n) :
    m^2*C.price C.l n ≤ f.U ∧ f.V ≤ m^2*C.price C.h n ∧
    m^2*C.l*C.sumPrice C.l n ≤ f.R ∧ f.T ≤ m^2*C.h*C.sumPrice C.h n := by
  have hd := mul_nonneg hm.le (sub_nonneg.mpr C.order)
  change 0 ≤ m*C.delta at hd
  have zero : 0 ≤ C.sumPrice C.h n :=
    sum_nonneg fun i _ => C.price_nn C.right i
  have lo : 0 ≤ C.h := C.left.trans C.order
  refine ⟨?_,?_,?_,?_⟩
  · rw [(C.prices_at hn).1,Inputs.U]
    linarith only [mul_le_mul_of_nonneg_left f.ha hd,mul_le_mul_of_nonneg_left f.dp hm.le]
  · apply max_le (mul_nonneg (sq_nonneg m) (C.price_nn C.right n))
    rw [(C.prices_at hn).2]
    linarith only [mul_le_mul_of_nonneg_left f.hb hd,mul_le_mul_of_nonneg_left f.dp hm.le]
  · rw [mul_assoc, C.sums, (C.prices_at hn).1, Inputs.R]
    linarith only [mul_le_mul_of_nonneg_left (sub_le_sub f.dS f.la) hd,
      mul_le_mul_of_nonneg_left f.dP hm.le]
  · apply max_le (mul_nonneg (mul_nonneg (sq_nonneg m) lo) zero)
    rw [mul_assoc (m^2) C.h,C.sums,(C.prices_at hn).2]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add f.ds f.lb) hd,
      mul_le_mul_of_nonneg_left f.dP hm.le]

theorem pad_bound {d y z : ℝ} (hd : 0 < d) (h : d*m*y ≤ z) :
    m*pad y ≤ max 0 z / (4*d) := by
  apply (le_div_iff₀ (by positivity)).mpr
  unfold pad
  rcases le_total y 0 with hy|hy
  · rw [max_eq_left hy]
    simp
  · rw [max_eq_right hy]
    linarith only [h,le_max_right (0:ℝ) z]

theorem Inputs.offsets (hl : 0 < C.l) (hm : 0 < m) (hn : 1 ≤ n) :
    m*C.subHit n ≤ max 0 (n*(m*C.delta)*f.P*m-(m+n*(m*C.l))*f.V)/(4*m^2) ∧
    m*C.addHit n ≤ max 0 ((m+n*(m*C.h))*f.U-n*(m*C.delta)*f.p*m)/(4*m^2) ∧
    m*C.subMarks n ≤ max 0 (((n:ℝ)-1)*f.U*(m*C.h)-2*f.T*m)/(4*(m*(m*C.h))) ∧
    m*C.addMarks n ≤ max 0 (2*f.R*m-((n:ℝ)-1)*f.V*(m*C.l))/(4*(m*(m*C.l))) ∧
    m*C.subPairs n ≤ max 0 (f.R*m-n*f.V*(m*C.l))/(4*(m*(m*C.l))) := by
  have hh := hl.trans_le C.order
  have hd : 0 ≤ C.delta := sub_nonneg.mpr C.order
  have nn : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  obtain ⟨U,V,R,T⟩ := f.prices hm hn
  refine ⟨pad_bound (by positivity) ?_,pad_bound (by positivity) ?_,
    pad_bound (by positivity) ?_,pad_bound (by positivity) ?_,pad_bound (by positivity) ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left f.dP
        (show 0 ≤ n*(m*C.delta)*m by positivity),
      mul_le_mul_of_nonneg_left V (show 0 ≤ m+n*(m*C.l) by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left f.dp
        (show 0 ≤ n*(m*C.delta)*m by positivity),
      mul_le_mul_of_nonneg_left U (show 0 ≤ m+n*(m*C.h) by positivity)]
  · linarith only [mul_le_mul_of_nonneg_left U (mul_nonneg nn (mul_pos hm hh).le),
      mul_le_mul_of_nonneg_right T hm.le]
  · linarith only [mul_le_mul_of_nonneg_left V (mul_nonneg nn (mul_pos hm hl).le),
      mul_le_mul_of_nonneg_right R hm.le]
  · linarith only [mul_le_mul_of_nonneg_left V (show 0 ≤ n*(m*C.l) by positivity),
      mul_le_mul_of_nonneg_right R hm.le]

end
end RadiusHistory.AuxDebit.Cell
#print axioms RadiusHistory.AuxDebit.Cell.Inputs.offsets

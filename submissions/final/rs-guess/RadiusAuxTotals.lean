import RadiusAuxPower

namespace RadiusHistory.AuxDebit
open Finset RadiusChord
noncomputable section

/-- All three functions use n = trial length minus one. -/
def hit (n : ℕ) (x : ℝ) := 1-(1+n*x)*power n x
def marks (n : ℕ) (x : ℝ) := (n:ℝ)+1-2*geom n x+(n-1:ℝ)*power n x
def pairs (n : ℕ) (x : ℝ) := geom n x-n*power n x

theorem geom_eq (n : ℕ) (x : ℝ) : x*geom n x = 1-power n x := by
  induction n with
  | zero => simp [geom,power]
  | succ n ih =>
    unfold geom at *
    rw [sum_range_succ,mul_add,ih]
    simp only [power,pow_succ]
    ring

theorem pair_eq (n : ℕ) (x : ℝ) (hx : 0 < x) : pairs n x = hit n x/x := by
  rw [eq_div_iff hx.ne',pairs,hit]
  linarith only [geom_eq n x]

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem hit_eq (L : Law α ι) (j : ι) (n : ℕ) :
    hit n (L.y j) = L.tail (n+1) 2 j := by
  rw [Law.tail_two,hit,power,Nat.succ_sub_one,Nat.cast_succ,pow_succ]
  ring

theorem marks_eq (L : Law α ι) (j : ι) (n : ℕ) :
    marks n (L.y j) = tailSum (fun i => L.tail i 2 j) (n+1) := by
  induction n with
  | zero => simp [tailSum,Law.tail_two,marks,geom,power]
  | succ n ih =>
    unfold tailSum at *
    rw [sum_range_succ,← ih,← hit_eq]
    simp only [marks,hit,geom,power,pow_succ,sum_range_succ,Nat.cast_succ]
    ring

namespace Cell
variable (I : Cell)

def pad (x : ℝ) := max 0 x / 4

theorem offset {x c : ℝ} (h : x ≤ I.u*c) : x ≤ pad c :=
  h.trans (by
    unfold pad
    apply le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 c) I.weight.1)
    linarith only [mul_le_mul_of_nonneg_right I.weight.2 (le_max_left 0 c)])

def subHit (n : ℕ) := pad (n*I.delta*I.diff n - (1+n*I.l)*I.price I.h n)
def addHit (n : ℕ) := pad ((1+n*I.h)*I.price I.l n - n*I.delta*I.diff n)
def subMarks (n : ℕ) := pad (((n:ℝ)-1)*I.price I.l n - 2*I.sumPrice I.h n)
def addMarks (n : ℕ) := pad (2*I.sumPrice I.l n - ((n:ℝ)-1)*I.price I.h n)
def subPairs (n : ℕ) := pad (I.sumPrice I.l n - n*I.price I.h n)

def A (n : ℕ) := n*I.delta*I.diff n-(1+n*I.l)*I.price I.h n
def B (n : ℕ) := (1+n*I.h)*I.price I.l n-n*I.delta*I.diff n
theorem hit_error (n : ℕ) :
    I.err (hit n) ≤ I.u*I.A n ∧ -I.err (hit n) ≤ I.u*I.B n := by
  have eq : I.err (hit n) = I.u*n*I.delta*I.diff n-(1+n*I.y)*I.err (power n) := by
    simp only [err,hit,diff,delta,u,y,mix]
    ring
  have nn := (mul_nonneg I.weight.1 (I.price_nn I.right n)).trans (I.bounds n).1
  have lo := I.left
  have hi := I.left.trans I.order
  unfold A B
  constructor
  · linarith only [eq,mul_le_mul_of_nonneg_left (I.bounds n).1 (show 0 ≤ 1+n*I.l by positivity),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr I.inside.1)) nn]
  · linarith only [eq,mul_le_mul_of_nonneg_left (I.bounds n).2 (show 0 ≤ 1+n*I.h by positivity),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr I.inside.2)) nn]

theorem tail (n : ℕ) :
    I.err (hit n) ≤ I.subHit n ∧ -I.err (hit n) ≤ I.addHit n :=
  ⟨I.offset (I.hit_error n).1,I.offset (I.hit_error n).2⟩

theorem prefix_bounds (n : ℕ) (hn : 1 ≤ n) :
    I.err (marks n) ≤ I.subMarks n ∧ -I.err (marks n) ≤ I.addMarks n := by
  have eq : I.err (marks n) = ((n:ℝ)-1)*I.err (power n) - 2*I.err (geom n) := by
    simp only [err,marks,mix]
    ring
  have nn : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  constructor
  · apply I.offset
    nlinarith only [eq,(I.sum_bounds n).1,mul_le_mul_of_nonneg_left (I.bounds n).2 nn]
  · apply I.offset
    nlinarith only [eq,(I.sum_bounds n).2,mul_le_mul_of_nonneg_left (I.bounds n).1 nn]

theorem pair_bound (n : ℕ) : I.err (pairs n) ≤ I.subPairs n := by
  have eq : I.err (pairs n) = I.err (geom n) - n*I.err (power n) := by
    simp only [err,pairs,mix]
    ring
  apply I.offset
  nlinarith only [eq,(I.sum_bounds n).2,mul_le_mul_of_nonneg_left (I.bounds n).1 (Nat.cast_nonneg n)]

end Cell
end
end RadiusHistory.AuxDebit

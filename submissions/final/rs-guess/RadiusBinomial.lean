import RadiusBinaryBlocks
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RadiusBinaryBlocks
open Finset
noncomputable section

def term (y : ℝ) (n : ℕ) : Pair :=
  ⟨(1-y)^n,n*y*(1-y)^(n-1)⟩

theorem term_add (y : ℝ) (a b : ℕ) :
    term y (a+b) = (term y a).mul (term y b) := by
  cases a with
  | zero => simp [term,Pair.mul]
  | succ a =>
    cases b with
    | zero => simp [term,Pair.mul]
    | succ b =>
      simp only [term,Pair.mul,pow_add,Nat.succ_sub_one,Nat.cast_add]
      congr 1
      rw [show a.succ + b.succ - 1 = a.succ + b by omega,pow_add]
      simp only [pow_succ,Nat.cast_succ]
      ring

def sumPair (n : ℕ) (f : ℕ → Pair) : Pair :=
  ⟨∑ i ∈ range n, (f i).miss, ∑ i ∈ range n, (f i).one⟩

theorem sumPair_add (a b : ℕ) (f : ℕ → Pair) :
    sumPair (a+b) f = (sumPair a f).add (sumPair b (fun i => f (a+i))) := by
  simp only [sumPair,Pair.add,Finset.sum_range_add]

theorem distribute (n : ℕ) (p : Pair) (f : ℕ → Pair) :
    sumPair n (fun i => p.mul (f i)) = p.mul (sumPair n f) := by
  simp only [sumPair,Pair.mul,Finset.sum_add_distrib,Finset.mul_sum]

def analytic (y : ℝ) (n : ℕ) : Block Pair :=
  ⟨n,term y n,sumPair n (fun i => term y (i+1)),
    sumPair n (fun i => (term y (i+1)).scale i)⟩

theorem analytic_add (y : ℝ) (a b : ℕ) :
    analytic y (a+b) = exactJoin (analytic y a) (analytic y b) := by
  have shift (i) : term y (a+i+1) = (term y a).mul (term y (i+1)) := by
    rw [Nat.add_assoc,term_add]
  have shiftW (i) : (term y (a+i+1)).scale (a+i) =
      (term y a).mul (((term y (i+1)).scale i).add ((term y (i+1)).scale a)) := by
    rw [shift]
    simp only [Pair.mul,Pair.scale,Pair.add,Nat.cast_add]
    congr 1 <;> ring
  have weighted (f : ℕ → Pair) : sumPair b (fun i => ((f i).scale i).add ((f i).scale a)) =
      (sumPair b (fun i => (f i).scale i)).add ((sumPair b f).scale a) := by
    simp only [sumPair,Pair.add,Pair.scale,sum_add_distrib,mul_sum]
  unfold analytic exactJoin
  dsimp only
  rw [term_add,sumPair_add,sumPair_add]
  simp_rw [shiftW,shift,distribute,weighted (fun i => term y (i+1))]

def Tree.len : Tree → ℕ
  | leaf => 1
  | node l r => l.len+r.len

theorem Tree.analytic_eq (t : Tree) (y : ℝ) : t.exactAt y = analytic y t.len := by
  induction t with
  | leaf => simp [exactAt,len,analytic,sumPair,term,Pair.scale]
  | node l r hl hr => rw [exactAt,len,analytic_add,hl,hr]

theorem Tree.valid (t : Tree) {Z d i : ℕ} (hz : 0 < Z) (hd : 0 < d) (hi : i ≤ d) :
    Valid Z (t.roundAt Z d i) (analytic ((i:ℝ)/d) t.len) := by
  rw [← t.analytic_eq]
  exact t.correct hz hd hi

def interval (y : ℝ) (a r : ℕ) := sumPair r (fun j => term y (a+j+1))

theorem interval_eq (y : ℝ) (a r : ℕ) :
    interval y a r = (term y a).mul (analytic y r).sum := by
  have shift (i) : term y (a+i+1) = (term y a).mul (term y (i+1)) := by
    rw [Nat.add_assoc,term_add]
  unfold interval
  simp_rw [shift,distribute]
  rfl

theorem interval_bound (a r : Tree) {Z d i : ℕ} (hz : 0 < Z) (hd : 0 < d) (hi : i ≤ d) :
    Below (((a.roundAt Z d i).last.product (r.roundAt Z d i).sum Z).value Z)
      (interval ((i:ℝ)/d) a.len r.len)
      (r.len * err ((a.len:ℝ)+r.len) (1/(Z:ℝ))) := by
  rw [interval_eq]
  have h := a.valid hz hd hi
  have g := r.valid hz hd hi
  have lenA : a.len = (a.roundAt Z d i).len := h.length
  have lenR : r.len = (r.roundAt Z d i).len := g.length
  have bound := range_join h.last g.sum h.unit g.total
    (product_round hz _ _) g.positive (by positivity)
  rw [← lenA,← lenR] at bound
  exact bound

theorem initial_bound (r : Tree) {Z d i : ℕ} (hz : 0 < Z) (hd : 0 < d) (hi : i ≤ d) :
    Below (((Digits.mk Z 0).product (r.roundAt Z d i).sum Z).value Z)
      (interval ((i:ℝ)/d) 0 r.len)
      (r.len * err r.len (1/(Z:ℝ))) := by
  have g := r.valid hz hd hi
  have lenR : r.len = (r.roundAt Z d i).len := g.length
  have bound := g.sum
  rw [← lenR] at bound
  have e (x : Digits) : (Digits.mk Z 0).product x Z = x := by
    simp [Digits.product,Nat.mul_div_cancel_left _ hz]
  rw [e]
  simpa only [analytic,interval,zero_add] using bound

theorem decimal {x E U Z : ℕ} {v : ℝ} (hz : 0 < Z)
    (lo : (x:ℝ)/Z ≤ v) (hi : v ≤ (x:ℝ)/Z + (E:ℝ)/Z) :
    ((x*U/Z : ℕ):ℝ) ≤ v*U ∧
    v*U ≤ (((x*U+E*U+Z-1)/Z : ℕ):ℝ) := by
  constructor
  · apply (floor_bounds (x*U) hz).1.trans
    rw [Nat.cast_mul,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg _)
  · let n := x*U+E*U
    have le : n ≤ (n+Z-1)/Z * Z := by
      have h := Nat.mod_add_div (n+Z-1) Z
      have k := Nat.mod_lt (n+Z-1) hz
      rw [Nat.mul_comm Z] at h
      omega
    apply (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)).trans
    rw [← add_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    rw [add_mul]
    exact_mod_cast le

end
end RadiusBinaryBlocks
#print axioms RadiusBinaryBlocks.interval_bound
#print axioms RadiusBinaryBlocks.initial_bound
#print axioms RadiusBinaryBlocks.decimal

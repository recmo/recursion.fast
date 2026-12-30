import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace RadiusMidpoint
open Finset
open scoped Classical
noncomputable section
variable {ι α : Type} {A H : ℕ}

def diff (x y : ℝ) := (y-x)/(x+y)

/-- AM–GM for a product of one, with two multiplicities. -/
theorem tangent (s : Finset ι) (r : ι → ℝ) (q : ℝ)
    (hr : ∀ i ∈ s, 0 < r i) (hq : 0 < q)
    (prod : q^H * (∏ i ∈ s, r i)^A = 1) :
    (A:ℝ) * (∑ i ∈ s, (1-r i)) ≤ H * (q-1) := by
  have eq := congrArg Real.log prod
  rw [Real.log_mul (pow_pos hq H).ne' (pow_pos (prod_pos hr) A).ne',
    Real.log_pow,Real.log_pow,Real.log_prod (fun i hi => (hr i hi).ne'),Real.log_one] at eq
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq)
    (Nat.cast_nonneg (α := ℝ) H)
  have f : ∑ i ∈ s, (1-r i) ≤ -∑ i ∈ s, Real.log (r i) := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro i hi
    linarith [Real.log_le_sub_one_of_pos (hr i hi)]
  apply le_trans (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _))
  rw [mul_neg]
  linarith

theorem square {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y-x ≤ 2*y*diff x y ∧ (2*y*diff x y ≤ y-x → x = y) := by
  unfold diff
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have e : x = y := by linarith
    simp [e]
  rw [← mul_div_assoc,le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · nlinarith [sq_nonneg (x-y)]
  · intro he
    nlinarith [sq_nonneg (x-y)]

variable {x y : ι → ℝ}

theorem label (s : Finset ι) (hA : 0 < A) (hH : 0 < H)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {g z : ℝ} (hg : 0 ≤ g) (hz : 0 ≤ z)
    (p : g^H = (∏ i ∈ s, x i)^A)
    (m : z^H = (∏ i ∈ s, ((x i+y i)/2))^A) :
    (A:ℝ)*g*(∑ i ∈ s, diff (x i) (y i)) ≤ H*(z-g) := by
  rcases hg.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul,sub_zero]
    positivity
  have pos : ∀ i ∈ s, 0 < x i := by
    intro i hi
    apply (hx i).lt_of_ne
    intro he
    rw [prod_eq_zero hi he.symm,zero_pow hA.ne'] at p
    exact (pow_pos h H).ne' p
  let mid (i : ι) := (x i+y i)/2
  have hmid (i) (hi : i ∈ s) : 0 < mid i := half_pos (add_pos_of_pos_of_nonneg (pos i hi) (hy i))
  have hz' : 0 < z := hz.lt_of_ne (by
    intro he
    rw [← he,zero_pow hH.ne'] at m
    exact (pow_pos (prod_pos hmid) A).ne m)
  have pay := tangent (H := H) (A := A) s (fun i => x i/mid i) (z/g)
    (fun i hi => div_pos (pos i hi) (hmid i hi)) (div_pos hz' h) (by
      rw [prod_div_distrib,div_pow,div_pow,p,m]
      exact div_mul_div_cancel₀ (pow_pos (prod_pos pos) A).ne' |>.trans
        (div_self (pow_pos (prod_pos hmid) A).ne'))
  have e : ∑ i ∈ s, diff (x i) (y i) = ∑ i ∈ s, (1-x i/mid i) := by
    apply sum_congr rfl
    intro i hi
    have d := add_pos_of_pos_of_nonneg (pos i hi) (hy i)
    unfold diff mid
    field_simp
    ring
  rw [e,mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_right pay hg)
  rw [mul_assoc,sub_mul,div_mul_cancel₀ _ h.ne',one_mul]

/-- The sole maximality comparison needed for self-consistency. -/
theorem fixed [Fintype ι] [Fintype α] (marks : α → Finset ι)
    (hA : 0 < A) (hH : 0 < H) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (total : ∑ i, x i = ∑ i, y i)
    {g z : α → ℝ} (hg : ∀ u, 0 ≤ g u) (hz : ∀ u, 0 ≤ z u)
    (p : ∀ u, g u^H = (∏ i ∈ marks u, x i)^A)
    (m : ∀ u, z u^H = (∏ i ∈ marks u, ((x i+y i)/2))^A)
    (pos : 0 < ∑ u, g u) (maximal : ∑ u, z u ≤ ∑ u, g u)
    (hits : ∀ i, ∑ u, (if i ∈ marks u then g u else 0) = (∑ u, g u)*y i) :
    x = y := by
  have bound := sum_le_sum (s := univ) (fun u _ =>
    label (marks u) hA hH hx hy (hg u) (hz u) (p u) (m u))
  rw [← mul_sum,sum_sub_distrib] at bound
  have regroup : ∑ u, (A:ℝ)*g u*(∑ i ∈ marks u, diff (x i) (y i)) =
      (A:ℝ)*(∑ u, g u)*(∑ i, y i * diff (x i) (y i)) := by
    have expand (u : α) : (A:ℝ)*g u*(∑ i ∈ marks u, diff (x i) (y i)) =
        ∑ i, (A:ℝ)*(if i ∈ marks u then g u else 0)*diff (x i) (y i) := by
      simp [mul_ite,ite_mul,mul_sum]
    simp_rw [expand]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← sum_mul,← mul_sum,hits]
    ring
  rw [regroup] at bound
  have nonpos : ∑ i, y i * diff (x i) (y i) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < (A:ℝ)*(∑ u, g u))
    exact bound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr maximal))
  have eq : ∑ i, (2*y i*diff (x i) (y i) - (y i-x i)) = 0 := by
    apply le_antisymm _ (sum_nonneg fun i _ => sub_nonneg.mpr (square (hx i) (hy i)).1)
    simp_rw [mul_assoc]
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,total,sub_self,sub_zero]
    linarith
  funext i
  apply (square (hx i) (hy i)).2
  exact sub_nonpos.mp (le_of_eq ((sum_eq_zero_iff_of_nonneg
    (fun j _ => sub_nonneg.mpr (square (hx j) (hy j)).1)).mp eq i (mem_univ i)))

end
end RadiusMidpoint
#print axioms RadiusMidpoint.fixed

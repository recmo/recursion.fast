import RadiusQuadratic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace RadiusHistory
open Finset Filter Topology
noncomputable section
variable {α ι : Type} [Fintype α] [Fintype ι]

/-- Restrict to the positive support of the maximizing law.
The maximum is relative to the simplex, so the neighborhood itself
need not impose normalization or nonnegativity. -/
structure Maximum (α ι : Type) [Fintype α] [Fintype ι] where
  s : α → Finset ι
  w : α → ℝ
  m : ℕ
  A : ℕ
  B : ℕ
  Z : ℝ
  pos : ∀ a, 0 < w a
  mass : ∑ u, w u = 1
  size : ∀ u, (s u).card = m
  hm : 0 < m
  hA : 0 < A
  hB : 0 < B
  hZ : 0 < Z
  graph : ∀ u, (w u * Z)^(m*B) = (∏ j ∈ s u, frequency w s j)^A
  maximal : ∀ᶠ x in 𝓝 (frequency w s), (∀ j, 0 ≤ x j) → (∑ j, x j) = (m:ℝ) →
    ∀ z : α → ℝ, (∀ u, 0 ≤ z u) →
      (∀ u, (z u)^(m*B) = (∏ j ∈ s u, x j)^A) → (∑ u, z u) ≤ Z

namespace Maximum
variable (P : Maximum α ι)

def y := frequency P.w P.s
def p := siteLaw P.w P.s P.m

theorem nonneg (j : ι) : 0 ≤ P.y j := by
  apply sum_nonneg
  intro u _
  apply mul_nonneg (P.pos u).le
  unfold mark
  dsimp only
  split <;> simp

theorem total : ∑ j, P.y j = (P.m:ℝ) := by
  unfold y frequency avg
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h (u) : ∑ j, mark P.s u j = (P.m:ℝ) := by
    classical
    simp [mark,P.size]
  simp_rw [h]
  rw [← sum_mul,P.mass,one_mul]

def scale (h : ι → ℝ) := avg P.p (fun j => (h j)^(P.m*P.B))
def adjust (h : ι → ℝ) := fun j => P.y j * (h j)^(P.m*P.B) / P.scale h
def product (h : ι → ℝ) := fun u => ∏ j ∈ P.s u, (h j)^P.A

theorem normal (h : ι → ℝ) (hc : 0 < P.scale h) :
    ∑ j, P.adjust h j = (P.m:ℝ) := by
  have hm : (0:ℝ) < P.m := by exact_mod_cast P.hm
  unfold adjust
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,div_eq_iff hc.ne']
  unfold scale avg
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change P.y j * _ = P.m * (P.y j / P.m * _)
  rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']

theorem candidate (h : ι → ℝ) (D : ℝ) (hd : D^P.B = (P.scale h)^P.A) (u : α) :
    (P.w u * P.Z * P.product h u / D)^(P.m*P.B) =
      (∏ j ∈ P.s u, P.adjust h j)^P.A := by
  unfold adjust product
  rw [div_pow,mul_pow,P.graph,prod_div_distrib,prod_mul_distrib,prod_const,P.size,
    div_pow,mul_pow,← prod_pow,← prod_pow,← prod_pow]
  congr 1
  · apply congrArg (_ * ·)
    rw [← prod_pow]
    apply prod_congr rfl
    intro j _
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  · rw [← pow_mul,Nat.mul_comm,pow_mul,hd,← pow_mul,Nat.mul_comm,pow_mul]

theorem perturb (h : ι → ℝ) (hh : ∀ j, 0 ≤ h j) (hc : 0 < P.scale h)
    (ok : ∀ z : α → ℝ, (∀ u, 0 ≤ z u) →
      (∀ u, (z u)^(P.m*P.B) = (∏ j ∈ P.s u, P.adjust h j)^P.A) →
      (∑ u, z u) ≤ P.Z) :
    avg P.w (P.product h) ^ P.B ≤ P.scale h ^ P.A := by
  let D := (P.scale h ^ P.A) ^ ((P.B:ℝ)⁻¹)
  have pd : 0 < D := Real.rpow_pos_of_pos (pow_pos hc _) _
  have eq : D^P.B = P.scale h^P.A :=
    Real.rpow_inv_natCast_pow (pow_pos hc _).le P.hB.ne'
  have pp (u) : 0 ≤ P.product h u :=
    prod_nonneg (fun j _ => pow_nonneg (hh j) _)
  have paid := ok _ (fun u =>
    div_nonneg (mul_nonneg (mul_nonneg (P.pos u).le P.hZ.le) (pp u)) pd.le) (P.candidate h D eq)
  have he : avg P.w (P.product h) * P.Z / D ≤ P.Z := by
    unfold avg
    rw [div_eq_mul_inv,sum_mul,sum_mul]
    apply le_trans _ paid
    apply sum_le_sum
    intro u _
    rw [div_eq_mul_inv,mul_right_comm (P.w u)]
  rw [div_le_iff₀ pd,mul_comm P.Z] at he
  rw [← eq]
  exact pow_le_pow_left₀ (sum_nonneg (fun u _ => mul_nonneg (P.pos u).le (pp u)))
    (le_of_mul_le_mul_right he P.hZ) _

theorem local_test (g : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), avg P.w (P.product (fun j => 1+t*g j)) ^ P.B ≤
      P.scale (fun j => 1+t*g j) ^ P.A := by
  let h := fun (t : ℝ) (j : ι) => 1+t*g j
  have one : P.scale (h 0) = 1 := by
    have hm : (0:ℝ) < P.m := by exact_mod_cast P.hm
    change (∑ j, P.y j / P.m * (h 0 j)^(P.m*P.B)) = 1
    simp only [h,zero_mul,add_zero,one_pow,mul_one,div_eq_mul_inv,← sum_mul,P.total]
    exact mul_inv_cancel₀ hm.ne'
  have cs : Continuous (fun t => P.scale (h t)) := by
    unfold scale avg h
    fun_prop
  have cx : ContinuousAt (fun t => P.adjust (h t)) 0 := by
    apply continuousAt_pi.mpr
    intro j
    have top : Continuous (fun t => P.y j * (h t j)^(P.m*P.B)) := by unfold h; fun_prop
    exact top.continuousAt.div cs.continuousAt (by change P.scale (h 0) ≠ 0; rw [one]; exact one_ne_zero)
  have at0 : P.adjust (h 0) = P.y := by
    funext j
    unfold adjust
    rw [one]
    simp [h]
  have localMax := P.maximal
  change ∀ᶠ x in 𝓝 P.y, _ at localMax
  rw [← at0] at localMax
  have small : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, 0 ≤ h t j := by
    apply eventually_all.mpr
    intro j
    have cont : Continuous (fun t => h t j) := by unfold h; fun_prop
    exact (cont.continuousAt.eventually (le_mem_nhds (by simp [h] : (0:ℝ) < h 0 j)))
  have good : ∀ᶠ t in 𝓝 (0:ℝ), 0 < P.scale (h t) :=
    cs.continuousAt.eventually (lt_mem_nhds (by simp [one] : (0:ℝ) < P.scale (h 0)))
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [small,good,cx.eventually localMax] with t ht hc hmax
  apply P.perturb (h t) ht hc
  exact hmax (fun j => div_nonneg (mul_nonneg (P.nonneg j) (pow_nonneg (ht j) _)) hc.le)
    (P.normal _ hc)

def polynomial : PolynomialLaw α ι :=
  ⟨P.s,P.w,P.m,P.A,P.B,P.pos,P.mass,P.size,P.hm,P.hA,P.hB,P.local_test⟩

/-- The two history moments from a local maximum on the simplex. -/
theorem moments (n t : ℕ) :
    let L := P.polynomial.law
    let u := L.tail n t
    L.draws n (Law.threshold t) (avg P.p) = avg P.p u ∧
    L.draws n (Law.threshold t) (fun h => (avg P.p h - avg P.p u)^2) ≤
      (P.B:ℝ)/P.A * avg P.p (fun j => P.y j / (1 - P.y j) * spread (u j)) := by
  exact ⟨P.polynomial.law.expected n (Law.threshold t),
    P.polynomial.law.threshold_variance n t⟩

end Maximum
end
end RadiusHistory
#print axioms RadiusHistory.Maximum.polynomial
#print axioms RadiusHistory.Maximum.moments

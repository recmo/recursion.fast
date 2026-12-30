import RadiusCaps
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace RadiusHistory
open Finset
open scoped Classical
noncomputable section
variable {α ι : Type} [Fintype α] [Fintype ι]
variable {s : α → Finset ι} {m A B : ℕ}

namespace Peak
variable (P : Peak s m A B Set.univ)

theorem atom {T c r : ℝ} (hd : B ≤ A) (ht : 0 < T)
    (margin : r + ((m:ℝ)-r)*c ≤ m*T)
    (small : base A B T < c*P.Z) (large : 1 < P.Z)
    (u : α) (pairs : ∀ v, v ≠ u → ((s u ∩ s v).card:ℝ) ≤ r) :
    P.w u < c := by
  by_contra! lower
  have wu : P.w u ≤ 1 :=
    (single_le_sum (fun v _ => P.w0 v) (mem_univ u)).trans_eq P.mass
  have member : P.w u ∈ segment ℝ c 1 := by
    rw [segment_eq_Icc (lower.trans wu)]
    exact ⟨lower,wu⟩
  obtain ⟨a,b,ha,hb,ab,eq⟩ := member
  simp only [smul_eq_mul,mul_one] at eq
  have pos : 0 < a*T+b := by
    rcases ha.eq_or_lt with h|h
    · rw [← h] at ab ⊢
      simpa using (by linarith : 0 < b)
    exact add_pos_of_pos_of_nonneg (mul_pos h ht) hb
  have average : ∑ i ∈ s u, P.x i ≤ m*(a*T+b) := by
    rw [P.fixed (Set.mem_univ _)]
    apply (P.overlap u pairs).trans
    rw [← eq]
    linarith [mul_le_mul_of_nonneg_left margin ha,congrArg (fun z => r*z) ab]
  have bound := P.upper u pos average
  have d : 1 ≤ (A:ℝ)*(B:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div (Nat.cast_pos.mpr P.hB)).mpr (Nat.cast_le.mpr hd)
  have convex := (convexOn_rpow d).2 (show T ∈ Set.Ici (0:ℝ) from ht.le)
    (show (1:ℝ) ∈ Set.Ici 0 from (zero_le_one : (0:ℝ) ≤ 1)) ha hb ab
  simp only [smul_eq_mul,mul_one,Real.one_rpow,Real.rpow_natCast_mul ht.le,
    Real.rpow_natCast_mul pos.le] at convex
  have upper : P.g u ≤ a*base A B T+b := bound.trans convex
  have strict : a*base A B T+b < a*(c*P.Z)+b*P.Z := by
    rcases ha.eq_or_lt with h|h
    · have h' : 0 < b := by linarith
      rw [← h,zero_mul,zero_mul,zero_add,zero_add]
      simpa using mul_lt_mul_of_pos_left large h'
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left small h)
      (by simpa using mul_le_mul_of_nonneg_left large.le hb)
  have id : P.w u * P.Z = P.g u := div_mul_cancel₀ _ P.Z0.ne'
  rw [← eq,add_mul,mul_assoc] at id
  exact (upper.trans_lt strict).ne id.symm

end Peak
end
end RadiusHistory
#print axioms RadiusHistory.Peak.atom

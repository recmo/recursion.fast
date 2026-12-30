import RadiusGroup

namespace RadiusHistory.AuxDebit
open Finset
noncomputable section

/-- A fixed positive product floor survives averaging both factors. -/
theorem product {ι : Type} [Fintype ι] {w : ι → ℝ}
    (mass : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (A B : ι → ℝ) (ha : ∀ i, 0 < A i) {V : ℝ} (hv : 0 < V)
    (h : ∀ i, V ≤ A i * B i) : V ≤ avg w A * avg w B := by
  let m := avg w A
  have hm : 0 < m := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
      by_contra! no
      have := sum_nonpos (s := Finset.univ) (fun i _ => no i)
      linarith
    exact sum_pos' (fun j _ => mul_nonneg (pos j) (ha j).le)
      ⟨i, mem_univ _, mul_pos hi (ha i)⟩
  have each (i : ι) : -V * A i + 2*V*m ≤ m^2 * B i := by
    apply le_of_mul_le_mul_left _ (ha i)
    nlinarith only [mul_nonneg hv.le (sq_nonneg (A i-m)),
      mul_nonneg (sub_nonneg.mpr (h i)) (sq_nonneg m)]
  have av : avg w (fun i => -V * A i + 2*V*m) ≤ avg w (fun i => m^2 * B i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (each i) (pos i)
  rw [affine mass,Law.avg_mul] at av
  apply le_of_mul_le_mul_left _ hm
  dsimp [m] at *
  nlinarith only [av]

/-- Pay the extra variance at one common rate for all slots. -/
theorem charge {z d V r e : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (he : 0 ≤ e) (price : 1 ≤ 16*r^2*V)
    (base : V ≤ 4*d*(z+d)) : z^2+V+e ≤ (z+2*d+2*r*e)^2 := by
  have b : z^2+V ≤ (z+2*d)^2 := by nlinarith
  have slope : 1 ≤ 4*r*(z+2*d) := by
    have nonneg := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hr)
      (show 0 ≤ z+2*d by linarith)
    have h : 1 ≤ (4*r*(z+2*d))^2 := by
      nlinarith only [price, mul_le_mul_of_nonneg_left
        (show V ≤ (z+2*d)^2 by nlinarith) (sq_nonneg r)]
    nlinarith only [nonneg,h]
  nlinarith only [b,mul_le_mul_of_nonneg_right slope he,sq_nonneg (r*e)]

end
end RadiusHistory.AuxDebit

#print axioms RadiusHistory.AuxDebit.product
#print axioms RadiusHistory.AuxDebit.charge

import RadiusGroupFields

namespace RadiusCollect
open Finset
noncomputable section

/-- Sufficient inequalities using a rounded block instead of true tail values. -/
structure Fields.Pays (s : Fields) (p : Projection) (r : ℕ) (L U k : ℝ) : Prop where
  low : p.low ≤ r-units s.high-r*L
  high : r-units s.low+r*U ≤ p.high
  scatter : (r*(1-units s.last+U)-p.low)*(p.high-r*(1-units s.first-L))/r ≤ p.variation
  hist : k*p.high ≤ p.history

theorem outward {p : Projection} {s : Fields} {u : ℕ → ℝ → ℝ} {x : ℝ}
    {j r : ℕ} {l h k L H K : ℝ} (pos : 0 < r)
    (valid : s.Valid u x j r) (pay : s.Pays p r L H K)
    (lo : l ≤ L) (hi : h ≤ H) (rate : k ≤ K) (hp : 0 ≤ p.high)
    (nn : 0 ≤ l+h) (mono : Monotone (fun i => u i x)) :
    Frame p u x (j+1) r l h k := by
  have a := pay.low.trans (sub_le_sub valid.low (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg r)))
  have b := (add_le_add valid.high (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg r))).trans pay.high
  have endIdx : j+1+r-1 = j+r := by omega
  refine ⟨a,b,?_,(mul_le_mul_of_nonneg_right rate hp).trans pay.hist⟩
  rw [endIdx]
  have low : (r:ℝ)*u (j+1) x ≤ ∑ i : Fin r, u (j+1+i.val) x := by
    simpa using sum_le_sum (s:=univ) (fun i : Fin r => fun _ => mono (Nat.le_add_right (j+1) i.val))
  have high : (∑ i : Fin r, u (j+1+i.val) x) ≤ (r:ℝ)*u (j+r) x := by
    simpa using sum_le_sum (s:=univ) (fun i : Fin r => fun _ =>
      mono (by omega : j+1+i.val ≤ j+r))
  have e := mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) nn
  have m := sub_le_sub_right (mul_le_mul_of_nonneg_left
    (add_le_add valid.last hi) (Nat.cast_nonneg r)) p.low
  have n := sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub valid.first lo) (Nat.cast_nonneg r)) p.high
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul m n ?_ ?_) (Nat.cast_nonneg r)) pay.scatter
  · linarith only [e,low,b]
  · exact le_trans (by linarith only [e,high,a]) m

end
end RadiusCollect
#print axioms RadiusCollect.outward

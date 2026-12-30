import RadiusGroupPrice

namespace RadiusCollect
open RadiusShorten RadiusShorten.Grouped RadiusChord
noncomputable section

def fee (n m k f rank t empty N : ℕ) (cap : Limits) : ℤ :=
  n*((empty:ℤ)-Grouped.bias) - ((Grouped.bias-rank)*k+7*U)*(t-1:ℕ) - 280*U +
    (-(cap.span+clipPrice rank f+cap.clip)*m*t.choose 2)/N

theorem fee_le (n m k f rank t empty N : ℕ) (cap : Limits) (hn : 0 < N) :
    (fee n m k f rank t empty N cap:ℝ) ≤
    U * Data.fixed n m k f rank t empty cap (1/N) := by
  let c := -(cap.span+clipPrice rank f+cap.clip)*m*t.choose 2
  have a : ((c/N:ℤ):ℝ) ≤ (c:ℝ)/N := by
    apply (le_div_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    exact_mod_cast Int.ediv_mul_le c (by positivity : (N:ℤ) ≠ 0)
  rw [fee,Int.cast_add]
  apply (add_le_add (le_refl _) a).trans
  unfold c Data.fixed clipPrice money biasedLog scaledLog
  norm_num [U,Grouped.bias]
  exact le_of_eq (by ring)

def payment (w den : ℤ) (n m k f rank t empty N : ℕ) (cap : Limits) :=
  w * fee n m k f rank t empty N cap / den

theorem payment_le (w den : ℤ) (n m k f rank t empty N : ℕ) (cap : Limits)
    (hw : 0 ≤ w) (hd : 0 < den) (hn : 0 < N) :
    (payment w den n m k f rank t empty N cap:ℝ)*den ≤
      w * (U * Data.fixed n m k f rank t empty cap (1/N)) := by
  have h := floor_mul (w * fee n m k f rank t empty N cap) den hd (zero_le_one' ℝ)
  rw [mul_one,mul_one,Int.cast_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (fee_le _ _ _ _ _ _ _ _ _ hn) (by exact_mod_cast hw))

end
end RadiusCollect
#print axioms RadiusCollect.payment_le

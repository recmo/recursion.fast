import RadiusL2Offer

namespace RadiusL2.Numeric
open RadiusShorten
noncomputable section

def scale (w t : ℕ) := (w:ℝ)/((t-1:ℕ)*101:ℝ)
theorem scale_nn (w t : ℕ) : 0 ≤ scale w t := by unfold scale; positivity

def net (t N rate : ℕ) (base : ℤ) :=
  base-280*U+(-(rate:ℤ)*590*pairs t*U)/N

def reward (t N rate w : ℕ) (base pay : ℤ) :=
  (w:ℤ)*(net t N rate base*S+590*pay)/(((t-1)*101:ℕ):ℤ)

theorem net_le (t rate : ℕ) {N : ℕ} (hn : 0 < N) (base : ℤ) :
    val (net t N rate base) ≤ val base-(280+rate*590*t.choose 2/(N:ℝ)) := by
  have hu : (0:ℝ) < U := by norm_num [U]
  have low : val ((-(rate:ℤ)*590*pairs t*U)/N) ≤ -((rate:ℝ)*590*t.choose 2/N) := by
    apply (div_le_iff₀ hu).mpr
    apply floor_le hn
    rw [pairs_eq]
    push_cast
    apply le_of_eq
    field_simp
  rw [net,val_add,val_sub,val_U,Int.cast_ofNat]
  linarith only [low]

theorem amount_base (b : ℤ) : amount (b*S) = val b := by
  rw [mul_unit,unit,div_self sp.ne',mul_one]

theorem amount_scale (m : ℕ) (a : ℤ) : amount (m*a) = m*amount a := by
  rw [amount,Int.cast_mul,Int.cast_natCast,mul_div_assoc]; rfl

theorem amount_div (a : ℤ) {b : ℕ} (hb : 0 < b) :
    amount (a/(b:ℤ)) ≤ amount a/b := by
  rw [amount,amount,div_le_iff₀ su]
  apply floor_le hb
  have hp := su
  have hs := sp
  have hu : (0:ℝ) < U := by norm_num [U]
  apply le_of_eq
  field_simp

theorem reward_le {t N : ℕ} (ht : 2 ≤ t) (hn : 0 < N) (rate w : ℕ)
    {base pay : ℤ} {B z p : ℝ} {a b : ℝ → ℝ} (hb : val base ≤ B)
    (hp : amount pay ≤ mix p (a z) (b z)/z) :
    amount (reward t N rate w base pay) ≤
      score (B-(280+rate*590*t.choose 2/(N:ℝ))) (scale w t) a b z p := by
  have hk : 0 < (t-1)*101 := by omega
  apply (amount_div _ hk).trans
  rw [amount_scale,amount_add,amount_base,show (590:ℤ) = ↑(590:ℕ) by rfl,amount_scale,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,score,scale]
  rw [mul_div_right_comm,mul_div_assoc 590]
  exact mul_le_mul_of_nonneg_left (add_le_add ((net_le t rate hn base).trans
    (sub_le_sub hb le_rfl)) (mul_le_mul_of_nonneg_left hp (by norm_num))) (scale_nn _ _)

end
end RadiusL2.Numeric

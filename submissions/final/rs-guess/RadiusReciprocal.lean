/- Exact reciprocal division for the packed arithmetic in RadiusBatch.md.
   No project imports are required. -/
namespace RadiusReciprocal

theorem exact_div (n q J : Nat) (hq : 0 < q) (h : n * q < J) :
    n * ((J + q - 1) / q) / J = n / q := by
  let d := (J + q - 1) / q
  have hJ : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have lo : J ≤ d * q := by
    have hu := Nat.lt_mul_div_succ (J + q - 1) hq
    change J + q - 1 < q * (d + 1) at hu
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm q d] at hu
    omega
  have hi : d * q ≤ J + q :=
    Nat.le_trans (Nat.div_mul_le_self (J + q - 1) q) (Nat.sub_le _ _)
  have lower : n / q ≤ n * d / J := by
    apply (Nat.le_div_iff_mul_le hJ).mpr
    calc
      n / q * J ≤ n / q * (d * q) := Nat.mul_le_mul_left _ lo
      _ = n / q * q * d := by ac_rfl
      _ ≤ n * d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self n q)
  have upper : n * d / J < n / q + 1 := by
    apply (Nat.div_lt_iff_lt_mul hJ).mpr
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    calc
      n * d * q = n * (d * q) := Nat.mul_assoc _ _ _
      _ ≤ n * (J + q) := Nat.mul_le_mul_left _ hi
      _ = n * J + n * q := Nat.mul_add _ _ _
      _ < n * J + J := Nat.add_lt_add_left h _
      _ = (n + 1) * J := (Nat.succ_mul _ _).symm
      _ ≤ (q * (n / q + 1)) * J :=
        Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ n hq)
      _ = (n / q + 1) * J * q := by ac_rfl
  exact Nat.le_antisymm (Nat.le_of_lt_succ upper) lower

theorem product_fits (n q J B : Nat) (hq : 0 < q) (h : n * q < J)
    (hB : n < B * q) : n * ((J + q - 1) / q) < B * J := by
  apply (Nat.div_lt_iff_lt_mul (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).mp
  rw [exact_div n q J hq h]
  exact (Nat.div_lt_iff_lt_mul hq).mpr hB

theorem shift_exact (n q bits : Nat) (hq : 0 < q) (h : n * q < 2 ^ bits) :
    (n * ((2 ^ bits + q - 1) / q)) >>> bits = n / q := by
  rw [Nat.shiftRight_eq_div_pow, exact_div n q _ hq h]

theorem direct_floor (n z d : Nat) (hd : 0 < d) :
    n*d / z / d = n / z := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ hd]

def ceil (n z : Nat) := (n+z-1)/z

theorem ceil_le (n z m : Nat) (hz : 0 < z) : ceil n z ≤ m ↔ n ≤ m*z := by
  rw [← Nat.lt_succ_iff, ceil]
  rw [Nat.div_lt_iff_lt_mul hz, Nat.succ_mul]
  omega

theorem direct_ceil (n z d : Nat) (hz : 0 < z) (hd : 0 < d) :
    ceil (ceil (n*d) z) d = ceil n z := by
  have same (m : Nat) : ceil (ceil (n*d) z) d ≤ m ↔ ceil n z ≤ m := by
    rw [ceil_le _ _ _ hd, ceil_le _ _ _ hz, ceil_le _ _ _ hz, Nat.mul_right_comm m d z]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h hd, Nat.mul_le_mul_right d⟩
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))

theorem direct_history (n : Nat) : ceil (n*10000000) 500 = n*20000 := by
  rw [show n*10000000 = n*20000*500 by rw [Nat.mul_assoc]]
  apply Nat.le_antisymm
  · exact (ceil_le _ _ _ (by decide)).mpr (Nat.le_refl _)
  · exact Nat.le_of_mul_le_mul_right
      ((ceil_le _ _ _ (by decide : 0 < 500)).mp (Nat.le_refl _)) (by decide)

end RadiusReciprocal

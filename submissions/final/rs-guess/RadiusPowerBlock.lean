import RadiusAuxPower

namespace RadiusHistory.AuxDebit.Block
noncomputable section

def base (M z : ℕ) :=
  Nat.div (Nat.mul M (Nat.pow (Nat.sub M z) 64)) (Nat.pow M 64)

def lower (M z n : ℕ) :=
  let q := Nat.div n 64
  let r := Nat.mod n 64
  Nat.div (Nat.mul (Nat.mul M (Nat.pow (base M z) q)) (Nat.pow (Nat.sub M z) r))
    (Nat.pow M (Nat.add q r))

theorem rounding (a m : ℕ) (hm : 0 < m) :
    (↑(a / m : ℕ) : ℝ) ≤ (a:ℝ)/m ∧ (a:ℝ)/m ≤ ↑(a / m : ℕ) + (1:ℝ) := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a m
  · exact_mod_cast (Nat.lt_mul_div_succ a hm).le.trans_eq (Nat.mul_comm _ _)

theorem loss {u v : ℝ} (hv : 0 ≤ v) (le : v ≤ u) (hu : u ≤ 1) (q : ℕ) :
    u^q-v^q ≤ q*(u-v) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := pow_le_pow_left₀ hv le q
    have e := pow_le_one₀ hv (le.trans hu) (n:=q)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linarith only [ih,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr e)]

theorem estimate {M x v B : ℝ} (pm : 0 < M) (hx : 0 ≤ x) (cap : x ≤ 1)
    (hv : 0 ≤ v) (lo : v ≤ x^64) (hi : M*(x^64-v) ≤ 1)
    (q r : ℕ) (bl : B ≤ M*v^q*x^r) (bh : M*v^q*x^r ≤ B+1) :
    B ≤ M*x^(64*q+r) ∧ M*x^(64*q+r) ≤ B+q+1 := by
  rw [pow_add,pow_mul,← mul_assoc]
  have h := pow_le_pow_left₀ hv lo q
  refine ⟨bl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h pm.le)
    (pow_nonneg hx _)),?_⟩
  have e := (mul_le_of_le_one_right (sub_nonneg.mpr h)
    (pow_le_one₀ hx cap (n:=r))).trans (loss hv lo (pow_le_one₀ hx cap) q)
  linarith only [bh,mul_le_mul_of_nonneg_left e pm.le,
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg q)]

theorem enclosure {M z : ℕ} (hm : 0 < M) (hz : z ≤ M) (n : ℕ) :
    (lower M z n:ℝ) ≤ M * power n ((z:ℝ)/M) ∧
    M * power n ((z:ℝ)/M) ≤ (↑(min M (lower M z n + n/64 + 1)):ℝ) := by
  let q := n/64
  let r := n%64
  let x := ((M-z:ℕ):ℝ)/M
  let v := (base M z:ℝ)/M
  have pm : 0 < (M:ℝ) := by exact_mod_cast hm
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) pm.le
  have cap : x ≤ 1 := (div_le_one pm).mpr (by exact_mod_cast Nat.sub_le M z)
  have he : 1 - (z:ℝ)/M = x := by
    unfold x
    rw [Nat.cast_sub hz,sub_div,div_self pm.ne']
  have a := rounding (M*(M-z)^64) (M^64) (pow_pos hm _)
  have b := rounding (M*(base M z)^q*(M-z)^r) (M^(q+r)) (pow_pos hm _)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,mul_div_assoc,← div_pow] at a
  change (base M z:ℝ) ≤ M*x^64 ∧ M*x^64 ≤ (base M z:ℝ)+1 at a
  have lo : v ≤ x^64 := (div_le_iff₀ pm).mpr (by rw [mul_comm]; exact a.1)
  have hi : (M:ℝ)*(x^64-v) ≤ 1 := by
    rw [mul_sub,show (M:ℝ)*v = base M z from mul_div_cancel₀ _ pm.ne']
    linarith only [a.2]
  have eq : (↑(M*(base M z)^q*(M-z)^r:ℕ):ℝ)/↑(M^(q+r):ℕ) = M*v^q*x^r := by
    simp only [x,v,Nat.cast_mul,Nat.cast_pow,pow_add,div_pow]
    ring
  rw [eq] at b
  have h := estimate pm hx cap (show 0 ≤ v by unfold v; positivity) lo hi q r b.1 b.2
  rw [show 64*q+r = n from Nat.div_add_mod n 64] at h
  rw [power,he,Nat.cast_min,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact ⟨h.1,le_min (mul_le_of_le_one_right pm.le (pow_le_one₀ hx cap)) h.2⟩

end
end RadiusHistory.AuxDebit.Block
#print axioms RadiusHistory.AuxDebit.Block.enclosure

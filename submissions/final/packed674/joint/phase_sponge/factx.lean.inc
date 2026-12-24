/-- For the 448-row window the input starts 28 lanes later modulo 32.
    Split once at the carry. The low sums are shared by all 14 blocks. -/
private def xChunkFactorB (r y : List FE2) (copyBit : ℕ) : FE2 :=
  if copyBit = 1 then
    m2B (eqAtFB r 3200) (eqAtFB y 507) + m2B (eqAtFB r 3201) (eqAtFB y 508)
  else if r.length = 12 ∧ y.length = 9 then
    let rLo := eqKernelAFB (r.take 5)
    let yLo := eqKernelAFB (y.take 5)
    let lo := sumRangeFE2 4 fun b => m2B (rLo.getD b 0) (yLo.getD (28 + b) 0)
    let carry := sumRangeFE2 28 fun b => m2B (rLo.getD (4 + b) 0) (yLo.getD b 0)
    let rHi := r.drop 5
    let yHi := eqKernelAFB (y.drop 5)
    sumRangeFE2 14 fun a => m2B (eqAtFB rHi (86 + a))
      (m2B lo (yHi.getD (1 + a) 0) + m2B carry (yHi.getD (2 + a) 0))
  else xChunkFactor r y copyBit

private theorem xChunkFactorB_eq (r y : List FE2) (copyBit : ℕ) :
    xChunkFactorB r y copyBit = xChunkFactor r y copyBit := by
  unfold xChunkFactorB
  split_ifs with hc hlen
  · rw [xChunkFactor, ite_eq_left hc, jointXWindow, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [eqAtFB_eq, m2B_mul, Nat.add_zero]
  · obtain ⟨hr, hy⟩ := hlen
    rw [xChunkFactor, ite_eq_right hc, jointXWindow, show (448 : ℕ) = 14 * 32 from rfl, sum_range_mulK]
    have split5 (p : List FE2) (hp : 5 ≤ p.length) (a b : ℕ) (hb : b < 32) :
        eqAtF p (32 * a + b) = eqAtF (p.take 5) b * eqAtF (p.drop 5) a := by
      conv_lhs => rw [← List.take_append_drop 5 p]
      have ht : (p.take 5).length = 5 := by simp [Nat.min_eq_left hp]
      rw [eqAtF_append, ht, eqAtF_mod (p.take 5), ht, show (2 : ℕ) ^ 5 = 32 from rfl,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mul_add_div (by decide : 0 < 32), Nat.div_eq_of_lt hb, add_zero]
    dsimp only
    simp only [sumRangeFE2_eq, eqAtFB_eq, m2B_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    rw [eqKernelAFB_getD_lt0 (y.drop 5) (1 + a) (by simp [hy]; omega),
        eqKernelAFB_getD_lt0 (y.drop 5) (2 + a) (by simp [hy]; omega)]
    conv_rhs => arg 1; rw [show (32 : ℕ) = 4 + 28 from rfl]
    rw [Finset.sum_range_add, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := Finset.mem_range.mp hb
      rw [eqKernelAFB_getD_lt0 (r.take 5) b (by simp [hr]; omega),
          eqKernelAFB_getD_lt0 (y.take 5) (28 + b) (by simp [hy]; omega),
          show 2752 + (32 * a + b) = 32 * (86 + a) + b by omega,
          show 60 + (32 * a + b) = 32 * (1 + a) + (28 + b) by omega,
          split5 r (by omega) _ _ (by omega), split5 y (by omega) _ _ (by omega)]
      ring
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' := Finset.mem_range.mp hb
      rw [eqKernelAFB_getD_lt0 (r.take 5) (4 + b) (by simp [hr]; omega),
          eqKernelAFB_getD_lt0 (y.take 5) b (by simp [hy]; omega),
          show 2752 + (32 * a + (4 + b)) = 32 * (86 + a) + (4 + b) by omega,
          show 60 + (32 * a + (4 + b)) = 32 * (2 + a) + b by omega,
          split5 r (by omega) _ _ (by omega), split5 y (by omega) _ _ (by omega)]
      ring
  · rfl

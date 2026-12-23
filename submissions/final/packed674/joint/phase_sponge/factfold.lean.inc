/-- Four blocks share a single vector of row weights. Prepare it once
    and reduce each block after accumulating its products. -/
private def jointFold (n : ℕ) (f : ℕ → FE2) (s : Array FE2) (extra : ℕ → FE2 → FE2) :
    Array FE2 :=
  let weights := prepareGather n f
  let data := prepareGather 128 fun i => s.getD i 0
  Array.ofFn (n := 4) fun i => extra (32*i.1) (dotGFArr weights data 0 (32*i.1) n)

private theorem jointFold_eq (n : ℕ) (hn : n ≤ 32) (f : ℕ → FE2) (s : Array FE2)
    (extra : ℕ → FE2 → FE2) :
    jointFold n f s extra = Array.ofFn (n := 4) fun i =>
      extra (32*i.1) (sumRangeFE2 n fun u => m2B (f u) (s.getD (32*i.1+u) 0)) := by
  unfold jointFold
  dsimp only
  apply congrArg (Array.ofFn (n := 4))
  funext i
  apply congrArg (extra (32*i.1))
  rw [dotGFArr_eq, sumU_range_finset, Nat.sub_zero, sumRangeFE2_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [gf0_eq_defaultGF, Nat.zero_add, Nat.zero_add, prepareGather_getD n _ _ hj',
    prepareGather_getD 128 _ _ (by omega), multiplyGatherFactors_eq, fin_m2U_eq, m2B_mul]

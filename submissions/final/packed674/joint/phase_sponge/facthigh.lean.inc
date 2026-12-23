/-- A row of 18 consecutive addresses crosses at most one 128-word
    boundary. Precompute both possible high weights for each row and
    reduce each column only after summing all of its products. -/
private def jointColumns (r hi : Array FE2) (sp : Array GatherFactor)
    (base start n : ℕ) : Array FE2 :=
  let weights := prepareGather (2*n) fun k =>
    let h := start + k/2
    m2B (r.getD h 0) (hi.getD (((base + 17*h)/128 + k%2)%64) 0)
  Array.ofFn (n := 18) fun q =>
    sumU (fun j =>
      let b := base + 17*(start+j)
      let k := 2*j + (b%128 + q.1)/128
      multiplyGatherFactors (weights.getD k defaultGF) (sp.getD ((b+q.1)%128) defaultGF)) 0 n

private theorem jointColumns_eq (r hi s : Array FE2) (base start n : ℕ) :
    jointColumns r hi (prepareGather 128 fun i => s.getD i 0) base start n =
      jointTable r hi s base start n := by
  apply Array.ext
  · simp [jointColumns, jointTable]
  intro q h _
  have hq : q < 18 := by simpa [jointColumns] using h
  simp only [jointColumns, jointTable, Array.getElem_ofFn, sumU_range_finset,
    Nat.sub_zero, Nat.zero_add, sumRangeFE2_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  generalize hb : base + 17*(start+j) = b
  let k := 2*j + (b%128 + q)/128
  have hk : k < 2*n := by unfold k; omega
  rw [prepareGather_getD (2*n) _ k hk, prepareGather_getD 128 _ _ (by omega),
    multiplyGatherFactors_eq, fin_m2U_eq, m2B_mul, m2B_mul, m2B_mul,
    show k / 2 = j by unfold k; omega, mul_assoc]
  rw [show (base + 17*(start+j))/128 + k%2 = (b+q)/128 by unfold k; omega]

/-- Consecutive lanes in an eight-word block have consecutive low weights.
    Intersect the block with the 17 lanes before taking the dot product. -/
private def jointCells (low enc : Array FE2) : Array GatherFactor :=
  let a := prepareGather 17 fun j => enc.getD j 0
  let b := prepareGather 8 fun j => low.getD j 0
  prepareGather 24 fun i =>
    let r := i / 3
    let t := i % 3
    let start := 8*t - r
    let stop := min 17 (8*(t+1) - r)
    dotGFArr a b start ((r + start)%8) (stop-start)

private theorem jointCells_eq (low enc : Array FE2) :
    jointCells low enc = prepareGather 24 (streamCell low enc) := by
  unfold jointCells
  dsimp only
  apply congrArg (prepareGather 24)
  funext i
  unfold streamCell
  dsimp only
  set r := i / 3
  set t := i % 3
  set start := 8*t - r
  set stop := min 17 (8*(t+1) - r)
  have ht : t < 3 := Nat.mod_lt _ (by decide)
  rw [dotGFArr_eq, sumU_range_finset, Nat.sub_zero, sumRangeFE2_eq]
  have sub : Ico start stop ⊆ range 17 := by
    intro j hj
    rw [mem_Ico] at hj
    rw [mem_range]
    omega
  rw [← Finset.sum_subset sub (by
    intro j hj hn
    rw [mem_range] at hj
    rw [mem_Ico] at hn
    rw [ite_eq_right (by omega)])]
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [gf0_eq_defaultGF, Nat.zero_add, prepareGather_getD 17 _ _ (by omega),
    prepareGather_getD 8 _ _ (by omega), multiplyGatherFactors_eq, fin_m2U_eq,
    ite_eq_left (by omega), m2B_mul, show (r+start)%8+j = (r+(start+j))%8 by omega]

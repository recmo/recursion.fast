/-- Share the common interior of the high-row sums. Only the two
    endpoints differ between adjacent intervals. -/
private def jointExtend (r hi s : Array FE2) (base h : ℕ) (prior : Array FE2) : Array FE2 :=
  let rh := r.getD h 0
  let start := base + 17*h
  Array.ofFn (n := 18) fun q =>
    let b := start + q.1
    prior.getD q.1 0 + m2B rh (m2B (hi.getD (b/128%64) 0) (s.getD (b%128) 0))

private theorem jointExtend_right (r hi s : Array FE2) (base start n : ℕ) :
    jointExtend r hi s base (start+n) (jointTable r hi s base start n) =
    jointTable r hi s base start (n+1) := by
  apply Array.ext
  · simp [jointExtend, jointTable]
  intro q h _
  have hq : q < 18 := by simpa [jointExtend] using h
  simp only [jointExtend, jointTable, Array.getElem_ofFn]
  rw [getD_ofFn 18 _ 0 _ hq]
  simp only [
    sumRangeFE2_eq, Finset.sum_range_succ]

private theorem jointExtend_left (r hi s : Array FE2) (base start n : ℕ) :
    jointExtend r hi s base start (jointTable r hi s base (start+1) n) =
    jointTable r hi s base start (n+1) := by
  apply Array.ext
  · simp [jointExtend, jointTable]
  intro q h _
  have hq : q < 18 := by simpa [jointExtend] using h
  simp only [jointExtend, jointTable, Array.getElem_ofFn]
  rw [getD_ofFn 18 _ 0 _ hq]
  simp only [
    sumRangeFE2_eq, Finset.sum_range_succ', Nat.add_zero]
  simp only [Nat.add_assoc start 1, Nat.add_comm 1]

private def jointShared (r hi s : Array FE2) : JointTables :=
  let sp := prepareGather 128 fun i => s.getD i 0
  let a := jointColumns r hi sp 7424 0 9
  let b := jointColumns r hi sp 7525 10 11
  let b12 := jointExtend r hi s 7525 21 b
  ⟨jointExtend r hi s 7424 9 a, a, b12, jointExtend r hi s 7525 9 b12,
    jointExtend r hi s 7525 9 b⟩

private theorem jointShared_eq (r hi s : Array FE2) :
    jointShared r hi s = prepareJoint r hi s := by
  unfold jointShared prepareJoint
  dsimp only
  rw [jointColumns_eq, jointColumns_eq, jointExtend_right r hi s 7424 0 9, jointExtend_right r hi s 7525 10 11,
      jointExtend_left r hi s 7525 9 12, jointExtend_left r hi s 7525 9 11]

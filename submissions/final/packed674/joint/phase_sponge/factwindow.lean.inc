/-- Cache the two low-word sums and the fixed row weights across the four
    suffixes of the signature window. -/
private def jointWindow (r t : List FE2) : ℕ → ℕ → FE2 :=
  let rLo := eqKernelAFB (r.take 5)
  let yLo := eqKernelAFB (t.take 5)
  let lo := sumRangeFE2 4 fun b => m2B (rLo.getD b 0) (yLo.getD (28 + b) 0)
  let carry := sumRangeFE2 28 fun b => m2B (rLo.getD (4 + b) 0) (yLo.getD b 0)
  let rows := Array.ofFn (n := 14) fun a => eqAtFB (r.drop 5) (86 + a.1)
  let r0 := eqAtFB r 3200
  let r1 := eqAtFB r 3201
  fun j copyBit =>
    let y := t ++ bitsF j 2
    if copyBit = 1 then
      m2B r0 (eqAtFB y 507) + m2B r1 (eqAtFB y 508)
    else if r.length = 12 ∧ t.length = 7 then
      let yHi := eqKernelAFB (y.drop 5)
      sumRangeFE2 14 fun a => m2B (rows.getD a 0)
        (m2B lo (yHi.getD (1 + a) 0) + m2B carry (yHi.getD (2 + a) 0))
    else xChunkFactor r y copyBit

private theorem jointWindow_eq (r t : List FE2) (j copyBit : ℕ) :
    jointWindow r t j copyBit = xChunkFactorB r (t ++ bitsF j 2) copyBit := by
  unfold jointWindow xChunkFactorB
  dsimp only
  have hlen : (t ++ (bitsF j 2 : List FE2)).length = 9 ↔ t.length = 7 := by
    simp only [List.length_append, bitsF_length]
    omega
  simp only [hlen]
  split
  · rfl
  split
  · rename_i h
    rw [List.take_append_of_le_length (by omega : 5 ≤ t.length)]
    simp only [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [getD_ofFn 14 _ 0 _ (Finset.mem_range.mp ha)]
  · rfl

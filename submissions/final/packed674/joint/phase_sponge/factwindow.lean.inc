/-- Cache the two low-word sums and the fixed row weights across the four
    suffixes of the signature window. -/
private structure JointWindow where
  r : List FE2
  t : List FE2
  lo : FE2
  carry : FE2
  rows : Array FE2
  r0 : FE2
  r1 : FE2

private def jointWindow (r t : List FE2) : JointWindow :=
  let rLo := eqKernelAFB (r.take 5)
  let yLo := eqKernelAFB (t.take 5)
  let lo := sumRangeFE2 4 fun b => m2B (rLo.getD b 0) (yLo.getD (28 + b) 0)
  let carry := sumRangeFE2 28 fun b => m2B (rLo.getD (4 + b) 0) (yLo.getD b 0)
  let rows := Array.ofFn (n := 14) fun a => eqAtFB (r.drop 5) (86 + a.1)
  let r0 := eqAtFB r 3200
  let r1 := eqAtFB r 3201
  ⟨r, t, lo, carry, rows, r0, r1⟩

private def windowAt (cache : JointWindow) (j copyBit : ℕ) : FE2 :=
    let r := cache.r
    let t := cache.t
    let y := t ++ bitsF j 2
    if copyBit = 1 then
      if j < 3 ∧ t.length = 7 then 0
      else m2B cache.r0 (eqAtFB y 507) + m2B cache.r1 (eqAtFB y 508)
    else if r.length = 12 ∧ t.length = 7 then
      let yHi := eqKernelAFB (y.drop 5)
      sumRangeFE2 14 fun a => m2B (cache.rows.getD a 0)
        (m2B cache.lo (yHi.getD (1 + a) 0) + m2B cache.carry (yHi.getD (2 + a) 0))
    else xChunkFactor r y copyBit

private theorem jointWindow_eq (r t : List FE2) (j copyBit : ℕ) :
    windowAt (jointWindow r t) j copyBit = xChunkFactorB r (t ++ bitsF j 2) copyBit := by
  unfold windowAt jointWindow xChunkFactorB
  dsimp only
  have hlen : (t ++ (bitsF j 2 : List FE2)).length = 9 ↔ t.length = 7 := by
    simp only [List.length_append, bitsF_length]
    omega
  simp only [hlen]
  split
  · split
    · rename_i h
      have vanish (w : ℕ) (hw : w / 128 = 3) : eqAtFB (t ++ bitsF j 2) w = 0 := by
        rw [eqAtFB_eq, eqAtF_append, h.2, show 2 ^ 7 = (128 : ℕ) by decide, hw,
          eqAtF_bitsF_lt (m := 2) (by omega) (by decide), ite_eq_right (by omega), mul_zero]
      rw [vanish 507 (by decide), vanish 508 (by decide), m2B_mul, m2B_mul, mul_zero, mul_zero, add_zero]
    · rfl
  split
  · rename_i h
    rw [List.take_append_of_le_length (by omega : 5 ≤ t.length)]
    simp only [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [getD_ofFn 14 _ 0 _ (Finset.mem_range.mp ha)]
  · rfl

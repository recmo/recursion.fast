/-- For every low row except 10 and 63, all 17 lanes share one pair of
    high-part tables. Each lane interval then touches at most three 8-word
    blocks. The two boundary rows still use the per-lane formula. -/
private def jointPacked (r12 lo : List FE2) (m0 : FE2) (wt sig : Array GatherFactor)
    (low high s a : Array FE2) : FE2 :=
  let r := eqKernelAFB (r12.drop 7)
  let tab := jointShared r high s
  let row := eqKernelAFB (r12.take 7)
  let b := Array.ofFn (n := 17) fun l => jointProj wt sig l.1 false
  let c := Array.ofFn (n := 17) fun l => jointProj wt sig l.1 true
  let e3 := eqKernelAFB (lo.take 3)
  let e4 := eqKernelAFB (lo.drop 3)
  let hg := prepareGather 16 fun i => e4.getD i 0
  let ag := prepareGather 24 (streamCell e3 a)
  let bg := prepareGather 24 (streamCell e3 b)
  let cg := prepareGather 24 (streamCell e3 c)
  m2B m0 (sumRangeFE2 128 fun i =>
    let v := if i = 10 ∨ i = 63 then
        sumRangeFE2 17 fun l => jointSlices tab r low high s (a.getD l 0) (b.getD l 0) (c.getD l 0) (17*i+l)
      else
        let ta := if i < 10 then tab.a10 else tab.a9
        let tb := if i < 10 then tab.b12 else if i < 63 then tab.b13 else tab.bLast
        streamDot ag hg ta (17*i) + (streamDot bg hg tb (82+17*i) + streamDot cg hg tb (83+17*i))
    m2B (row.getD i 0) v)

private theorem jointPacked_eq (r12 lo : List FE2) (hr12 : r12.length = 12) (hlo : lo.length = 7)
    (m0 : FE2) (wt sig : Array GatherFactor) (high s a : Array FE2) :
    jointPacked r12 lo m0 wt sig (eqKernelAFB lo) high s a =
      spBotStreamJoint r12 m0 wt sig (eqKernelAFB lo) high s a := by
  rw [← spBotStreamJointFast_eq r12 hr12]
  unfold jointPacked spBotStreamJointFast
  dsimp only
  rw [jointShared_eq]
  simp only [m2B_mul, sumRangeFE2_eq]
  conv_rhs => rw [Finset.sum_comm]
  refine congrArg (m0 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.mul_sum]
  apply congrArg (fun x : FE2 => (eqKernelAFB (r12.take 7)).getD i 0 * x)
  split
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := mem_range.mp hl
    rw [getD_ofFn 17 _ 0 _ hl', getD_ofFn 17 _ 0 _ hl']
  · rename_i h
    rw [streamRow_eq lo hlo, streamRow_eq lo hlo, streamRow_eq lo hlo, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := mem_range.mp hl
    rw [getD_ofFn 17 _ 0 _ hl', getD_ofFn 17 _ 0 _ hl']
    unfold jointSlices jointCell
    simp only [m2B_mul, Nat.add_assoc, ite_eq_right (show ¬ (1086 ≤ 17*i+l ∧ 17*i+l < 1088) by omega)]
    have ha : 17*i+l < 174 ↔ i < 10 := by omega
    have hb : 17*i+l < 1086 ↔ i < 63 := by omega
    simp only [ha,hb]

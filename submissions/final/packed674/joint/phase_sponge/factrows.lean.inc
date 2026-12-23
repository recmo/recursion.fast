/-- For x = 128*h + i, a source address has high part base + 17*h + q.
    The same 18 high-part dot products serve every lane and low row. -/
private def jointTable (r hi s : Array FE2) (base start n : ℕ) : Array FE2 :=
  Array.ofFn (n := 18) fun q => sumRangeFE2 n fun j =>
    let h := start + j
    let b := base + 17*h + q.1
    m2B (r.getD h 0) (m2B (hi.getD (b/128%64) 0) (s.getD (b%128) 0))

private def jointCell (low table : Array FE2) (t : ℕ) : FE2 :=
  m2B (low.getD (t%128) 0) (table.getD (t/128) 0)

private theorem jointCell_eq (r low hi s : Array FE2) (base start n t : ℕ) (ht : t < 2304) :
    jointCell low (jointTable r hi s base start n) t =
    ∑ j ∈ range n, r.getD (start+j) 0 *
      jointLookup low hi s (128*(base + 17*(start+j)) + t) := by
  rw [jointCell, jointTable, getD_ofFn 18 _ 0 _ (by omega)]
  dsimp only
  rw [m2B_mul, sumRangeFE2_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold jointLookup
  simp only [Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < 128), m2B_mul]
  split
  · rename_i h
    rw [getD_ofFn 512 _ 0 _ (by omega)]
    dsimp only
    rw [Nat.add_sub_of_le h.1]
    ring
  · ring

private def jointPad (low hi s : Array FE2) (w : ℕ) : FE2 :=
  m2B (low.getD (w%128) 0) (m2B (hi.getD (w/128/128%64) 0) (s.getD (w/128%128) 0))

private theorem jointPad_eq (low hi s : Array FE2) (w : ℕ) :
    jointPad low hi s w = jointLookup low hi s w := by
  unfold jointPad jointLookup
  split
  · rename_i h
    rw [getD_ofFn 512 _ 0 _ (by omega)]
    dsimp only
    rw [Nat.add_sub_of_le h.1]
  · rfl

private structure JointTables where
  a10 : Array FE2
  a9 : Array FE2
  b12 : Array FE2
  b13 : Array FE2
  bLast : Array FE2

private def prepareJoint (r hi s : Array FE2) : JointTables :=
  ⟨jointTable r hi s 7424 0 10, jointTable r hi s 7424 0 9,
   jointTable r hi s 7525 10 12, jointTable r hi s 7525 9 13,
   jointTable r hi s 7525 9 12⟩

private def jointSlices (tab : JointTables) (r low hi s : Array FE2) (a b c : FE2) (u : ℕ) : FE2 :=
    let ta := if u < 174 then tab.a10 else tab.a9
    let tb := if u < 174 then tab.b12 else if u < 1086 then tab.b13 else tab.bLast
    let v := m2B a (jointCell low ta u) +
        (m2B b (jointCell low tb (82+u)) + m2B c (jointCell low tb (83+u)))
    if 1086 ≤ u ∧ u < 1088 then
      v + m2B (r.getD 21 0) (m2B a (jointPad low hi s (968955+u)))
    else v

private theorem jointSlices_eq (r low hi s : Array FE2) (a b c : FE2) (u : ℕ) (hu : u < 2176) :
    jointSlices (prepareJoint r hi s) r low hi s a b c u =
    ∑ h ∈ range (if u < 1088 then 22 else 21), r.getD h 0 *
      jointMix a b c (jointLookup low hi s) (2176*h + u) := by
  let f := fun h => r.getD h 0 * jointMix a b c (jointLookup low hi s) (2176*h + u)
  have ha (n : ℕ) (hn : 2176*n + u < 21934) :
      a * jointCell low (jointTable r hi s 7424 0 n) u = ∑ h ∈ range n, f h := by
    rw [jointCell_eq _ _ _ _ _ _ _ _ (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have := Finset.mem_range.mp hh
    dsimp only [f, jointMix]
    rw [ite_eq_left (by omega), Nat.zero_add, m2B_mul,
        show 128*(7424+17*h)+u = 29*2^15+(2176*h+u) by omega]
    ring
  have hb (p n : ℕ) (hp : 19758 ≤ 2176*p + u) (hn : 2176*(p+n) + u < 48958) :
      b * jointCell low (jointTable r hi s 7525 p n) (82+u) +
      c * jointCell low (jointTable r hi s 7525 p n) (83+u) = ∑ j ∈ range n, f (p+j) := by
    rw [jointCell_eq _ _ _ _ _ _ _ _ (by omega), jointCell_eq _ _ _ _ _ _ _ _ (by omega),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    dsimp only [f, jointMix]
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show 128*(7525+17*(p+j))+(82+u) = 30*2^15+(2176*(p+j)+u-19758) by omega,
        show 128*(7525+17*(p+j))+(83+u) = 30*2^15+(2176*(p+j)+u-19758)+1 by omega]
    simp only [m2B_mul]
    ring
  unfold jointSlices prepareJoint
  dsimp only
  simp only [jointPad_eq, m2B_mul]
  change _ = ∑ h ∈ range (if u < 1088 then 22 else 21), f h
  by_cases h : u < 174
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega),
        ha 10 (by omega), hb 10 12 (by omega) (by omega)]
    exact (Finset.sum_range_add f 10 12).symm
  rw [ite_eq_right h, ite_eq_right h, ha 9 (by omega)]
  by_cases h' : u < 1086
  · rw [ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), hb 9 13 (by omega) (by omega)]
    exact (Finset.sum_range_add f 9 13).symm
  rw [ite_eq_right h', hb 9 12 (by omega) (by omega), ← Finset.sum_range_add]
  by_cases h'' : u < 1088
  · rw [ite_eq_left (by omega), ite_eq_left h'']
    conv_rhs => rw [Finset.sum_range_succ]
    refine congrArg₂ (· + ·) rfl ?_
    dsimp only [f, jointMix]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), m2B_mul,
      show 968955+u = 29*2^15+(2176*21+u-27013) by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h'']

private theorem jointReindex (f : ℕ → FE2) :
    ∑ x ∈ range 2752, f x =
      ∑ i ∈ range 128, ∑ h ∈ range (if i < 64 then 22 else 21), f (128*h+i) := by
  rw [show (2752 : ℕ) = 21*128+64 from rfl, Finset.sum_range_add, sum_range_mulK, Finset.sum_comm]
  have tail : ∑ i ∈ range 64, f (21*128+i) =
      ∑ i ∈ range 128, if i < 64 then f (128*21+i) else 0 := by
    conv_rhs => rw [show (128 : ℕ) = 64+64 from rfl, Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := range 64) (f := fun i =>
      if 64+i < 64 then f ((64+64)*21+(64+i)) else 0) (fun i _ => ite_eq_right (by omega)), add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (Finset.mem_range.mp hi)]
  rw [tail, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Finset.sum_range_succ (n := 21)]
  · rw [add_zero]

private def spBotStreamJointFast (r12 : List FE2) (m0 : FE2) (wt1P sigKP : Array GatherFactor)
    (eqLo7K hiTabK sKA encArr : Array FE2) : FE2 :=
  let high := eqKernelAFB (r12.drop 7)
  let slices := jointSlices (prepareJoint high hiTabK sKA) high eqLo7K hiTabK sKA
  let row := eqKernelAFB (r12.take 7)
  m2B m0 (sumRangeFE2 17 fun l =>
    let a := encArr.getD l 0
    let b := jointProj wt1P sigKP l false
    let c := jointProj wt1P sigKP l true
    sumRangeFE2 128 fun i => m2B (row.getD i 0) (slices a b c (17*i+l)))

private theorem spBotStreamJointFast_eq (r12 : List FE2) (hr12 : r12.length = 12)
    (m0 : FE2) (wt1P sigKP : Array GatherFactor) (low high s enc : Array FE2) :
    spBotStreamJointFast r12 m0 wt1P sigKP low high s enc =
      spBotStreamJoint r12 m0 wt1P sigKP low high s enc := by
  unfold spBotStreamJointFast spBotStreamJoint
  simp only [m2B_mul, sumRangeFE2_eq]
  refine congrArg (m0 * ·) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' := Finset.mem_range.mp hl
  rw [jointReindex]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [jointSlices_eq _ _ _ _ _ _ _ _ (by omega),
    show (if 17*i+l < 1088 then 22 else 21 : ℕ) = (if i < 64 then 22 else 21) by split_ifs <;> omega,
    Finset.mul_sum, eqKernelAFB_getD_lt0 _ i (by simp [hr12]; omega)]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' := Finset.mem_range.mp hh
  have hh22 : h < 22 := by split at hh' <;> omega
  rw [eqKernelAFB_getD_lt0 _ h (by simp [hr12]; omega),
      eqKernelAFB_getD_lt0 r12 _ (by rw [hr12]; omega),
      eqAtF_r12_75 r12 hr12 h i hi',
      show 17*(128*h+i)+l = 2176*h+(17*i+l) by omega, mul_assoc]

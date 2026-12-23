  · -- Joint stream. Sum the seven-bit cube once per source address.
    unfold spBotStreamJoint spBotWtStreamF
    simp only [eqAtFB_eq, m2B_mul, sumR_eq_sum', sumRangeFE2_eq, Finset.sum_mul, frobFE2_sum]
    rw [Finset.mul_sum, Finset.sum_comm (s := range 128)]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [Finset.mul_sum, Finset.sum_comm (s := range 128)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    rw [eqKernelAFB_getD_lt0 _ x (by rw [hr12]; omega),
      jointMix_eq lo hi s hlo hhi ⟨k,hk⟩ sp.weights l (17*x+l) hl' (encArr.getD l 0)
        (hencArr l (by omega)), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc (invFrobFE2 _ _), frobFE2_mul k (invFrobFE2 _ _), frobFE2_invFrobFE2, mul_assoc]

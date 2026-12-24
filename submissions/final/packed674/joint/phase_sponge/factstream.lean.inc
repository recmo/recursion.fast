/-- A shifted word uses 56 bits from this source and eight from its successor.
    Both contiguous products can accumulate unreduced before one reduction. -/
private def jointProj (wt sig : Array GatherFactor) (l : ℕ) (next : Bool) : FE2 :=
  if next then dotGFArr wt sig (64*l+56) 0 8 else dotGFArr wt sig (64*l) 8 56

private theorem jointProj_eq (w sig : Array FE2) (l : ℕ) (hl : l < 17) (next : Bool) :
    jointProj (prepareGather 1600 fun i => w.getD i 0) (prepareGather 64 fun z => sig.getD z 0) l next =
      ∑ z ∈ range 64, (streamProjF w.toList l next).toArray.getD z 0 * sig.getD z 0 := by
  have term (z : ℕ) (hz : z < 64) :
      (streamProjF w.toList l next).toArray.getD z 0 =
      if next then (if z < 8 then w.getD (64*l+(56+z)) 0 else 0)
      else (if 8 ≤ z then w.getD (64*l+(z-8)) 0 else 0) := by
    rw [getD_toArray, streamProjF, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [hz]), Option.getD_some, List.getElem_map, List.getElem_range]
    split_ifs <;> first | rfl | rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  conv_rhs => rw [show (64 : ℕ) = 8+56 from rfl, Finset.sum_range_add]
  cases next
  · have hzero : (∑ z ∈ range 8, (streamProjF w.toList l false).toArray.getD z 0 * sig.getD z 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hz' := Finset.mem_range.mp hz
      simp [term z (by omega), Nat.not_le.mpr hz']
    rw [hzero, zero_add, jointProj, ite_eq_right (by decide), dotGFArr_eq,
      sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := Finset.mem_range.mp hz
    rw [gf0_eq_defaultGF, prepareGather_getD 1600 _ _ (by omega), prepareGather_getD 64 _ _ (by omega),
      multiplyGatherFactors_eq, fin_m2U_eq, term (8+z) (by omega)]
    simp
  · have hzero : (∑ z ∈ range 56, (streamProjF w.toList l true).toArray.getD (8+z) 0 * sig.getD (8+z) 0) = 0 := by
      refine Finset.sum_eq_zero fun z hz => ?_
      have hz' := Finset.mem_range.mp hz
      simp [term (8+z) (by omega)]
    rw [hzero, add_zero, jointProj, ite_eq_left rfl, dotGFArr_eq,
      sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := Finset.mem_range.mp hz
    rw [gf0_eq_defaultGF, prepareGather_getD 1600 _ _ (by omega), prepareGather_getD 64 _ _ (by omega),
      multiplyGatherFactors_eq, fin_m2U_eq, term z (by omega)]
    simp [hz', Nat.add_assoc]

private theorem jointScale_eq (w : Array FE2) (lo t : List FE2) (hlo : lo.length = 8) (k : Fin 32) (l : ℕ) :
    frobFE2 k.1 (streamScaleF w.toList l k (lo ++ t)) =
      ∑ z ∈ range 64, w.getD (64*l + z) 0 * ((sigArr0 (lo.headD 0)).map (frobFE2 k.1)).getD z 0 := by
  rw [← encK_frob_comb w lo hlo k.1 l, streamScaleF, List.take_append_of_le_length (by omega)]
  have he (c : ℕ) : eqAtF (lo.take 1) c = eqPtF (bitsF c 1) (lo.take 1) := by
    rw [eqAtF_eq_eqPtFB_bitsF', List.length_take, hlo, eqPtFB_eq]; rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, he, mul_comm]

/-- Addresses on pages 29 and 30 use 512 possible high words. Cache the high
    equality weight times the selected cube entry once for each of those words. -/
private def jointLookup (low high s : Array FE2) : ℕ → FE2 :=
  let v := fun q => m2B (high.getD (q / 128 % 64) 0) (s.getD (q % 128) 0)
  let tab := Array.ofFn (n := 512) fun i => v (7424+i.1)
  fun w => m2B (low.getD (w%128) 0)
    (if 7424 ≤ w/128 ∧ w/128 < 7936 then tab.getD (w/128-7424) 0 else v (w/128))

private theorem jointLookup_eq (lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6)
    (k w : ℕ) :
    jointLookup (eqKernelAFB (lo.map (frobFE2 k)).tail) (eqKernelAFB (hi.map (frobFE2 k)))
      (s.map (frobFE2 k)).toArray w =
    ∑ j ∈ range 128, frobFE2 k
      (eqAtF (((lo ++ cubePtF 7 j ++ hi).drop 1).take 20) w * s.getD j 0) := by
  have hj : ∀ j ∈ range 128, frobFE2 k
      (eqAtF (((lo ++ cubePtF 7 j ++ hi).drop 1).take 20) w * s.getD j 0) =
      eqAtF (lo.map (frobFE2 k)).tail (w%128) * (if j = w/128%128 then 1 else 0) *
        eqAtF (hi.map (frobFE2 k)) (w/128/128%64) * (s.map (frobFE2 k)).getD j 0 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hlen : (lo.map (frobFE2 k)).tail.length = 7 := by simp [hlo]
    rw [frobFE2_mul, frobFE2_getD, frobFE2_eqAtF,
      List.take_of_length_le (by simp [hlo, hhi, cubePtF_length]), List.map_drop,
      List.map_append, List.map_append, frobFE2_cubePtF, List.append_assoc,
      List.drop_append_of_le_length (by simp [hlo]), List.drop_one, eqAtF_append, hlen,
      eqAtF_append, cubePtF_length, show (2 : ℕ)^7 = 128 from rfl, cubePtF_eq_bitsF,
      eqAtF_mod (bitsF j 7) (w/128), bitsF_length, eqAtF_bitsF_lt (m:=7) hj' (by omega),
      eqAtF_mod (lo.map (frobFE2 k)).tail w, hlen,
      eqAtF_mod (hi.map (frobFE2 k)) (w/128/128), List.length_map, hhi]
    simp only [show (2 : ℕ)^7 = 128 from rfl, show (2 : ℕ)^6 = 64 from rfl,
      show w/128%128 = j ↔ j = w/128%128 from eq_comm, mul_assoc]
  rw [Finset.sum_congr rfl hj, Finset.sum_eq_single (w/128%128)]
  · unfold jointLookup
    simp only [m2B_mul, eqKernelAFB_getD_lt0 (lo.map (frobFE2 k)).tail (w%128) (by simp [hlo]; omega),
      eqKernelAFB_getD_lt0 (hi.map (frobFE2 k)) (w/128/128%64) (by simp [hhi]; omega), getD_toArray, ↓reduceIte, mul_one]
    split
    · rename_i h
      rw [getD_ofFn 512 _ 0 _ (by omega)]
      dsimp only
      rw [Nat.add_sub_of_le h.1, eqKernelAFB_getD_lt0 (hi.map (frobFE2 k)) (w/128/128%64) (by simp [hhi]; omega)]
      ring
    · ring
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) h

private def jointMix (a b c : FE2) (lookup : ℕ → FE2) (i : ℕ) : FE2 :=
  if i < 19758 then m2B a (lookup (29*2^15+i))
  else if i < 46782 then
    let j := 30*2^15+(i-19758)
    m2B b (lookup j) + m2B c (lookup (j+1))
  else m2B a (lookup (29*2^15+(i-27013)))

private def spBotStreamJoint (r12 : List FE2) (m0 : FE2) (wt1P sigKP : Array GatherFactor)
    (eqLo7K hiTabK sKA encArr : Array FE2) : FE2 :=
  let lookup := jointLookup eqLo7K hiTabK sKA
  let row := eqKernelAFB r12
  m2B m0 (sumRangeFE2 17 fun l =>
    let a := encArr.getD l 0
    let b := jointProj wt1P sigKP l false
    let c := jointProj wt1P sigKP l true
    sumRangeFE2 2752 fun x => m2B (row.getD x 0) (jointMix a b c lookup (17*x+l)))

private theorem jointMix_eq (lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6)
    (k : Fin 32) (w : Array FE2) (l i : ℕ) (hl : l < 17) (a : FE2)
    (ha : a = ∑ z ∈ range 64, w.getD (64*l+z) 0 *
      ((sigArr0 (lo.headD 0)).map (frobFE2 k.1)).getD z 0) :
    let wt := prepareGather 1600 fun i => w.getD i 0
    let sig := prepareGather 64 fun z => ((sigArr0 (lo.headD 0)).map (frobFE2 k.1)).getD z 0
    jointMix a (jointProj wt sig l false) (jointProj wt sig l true)
      (jointLookup (eqKernelAFB (lo.map (frobFE2 k.1)).tail) (eqKernelAFB (hi.map (frobFE2 k.1)))
        (s.map (frobFE2 k.1)).toArray) i =
    ∑ j ∈ range 128,
      let pt := lo ++ cubePtF 7 j ++ hi
      frobFE2 k.1 (streamMixF (streamScaleF w.toList l k pt)
        (streamScaleF (streamProjF w.toList l false) 0 k pt)
        (streamScaleF (streamProjF w.toList l true) 0 k pt)
        (streamLookupF ((pt.drop 1).take 20)) i * s.getD j 0) := by
  dsimp only
  have lane (v : List FE2) (u y : ℕ) :
      (∑ z ∈ range 64, v.toArray.getD (64*u+z) 0 *
        ((sigArr0 (lo.headD 0)).map (frobFE2 k.1)).getD z 0) *
        jointLookup (eqKernelAFB (lo.map (frobFE2 k.1)).tail) (eqKernelAFB (hi.map (frobFE2 k.1)))
          (s.map (frobFE2 k.1)).toArray y =
      ∑ j ∈ range 128, frobFE2 k.1 (streamScaleF v u k (lo ++ cubePtF 7 j ++ hi) *
        streamLookupF (((lo ++ cubePtF 7 j ++ hi).drop 1).take 20) y * s.getD j 0) := by
    rw [jointLookup_eq lo hi s hlo hhi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← jointScale_eq v.toArray lo (cubePtF 7 j ++ hi) hlo k u, List.toList_toArray,
      ← List.append_assoc, streamLookupF_eq, mul_assoc (streamScaleF _ _ _ _), frobFE2_mul k.1 (streamScaleF _ _ _ _)]
  rw [ha, jointProj_eq _ _ l hl, jointProj_eq _ _ l hl]
  unfold jointMix streamMixF
  split_ifs
  · simpa only [m2B_mul, Array.toArray_toList] using lane w.toList l (29*2^15+i)
  · simp only [m2B_mul, add_mul, frobFE2_add, Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · simpa only [Nat.mul_zero, Nat.zero_add] using lane (streamProjF w.toList l false) 0 (30*2^15+(i-19758))
    · simpa only [Nat.mul_zero, Nat.zero_add] using lane (streamProjF w.toList l true) 0 (30*2^15+(i-19758)+1)
  · simpa only [m2B_mul, Array.toArray_toList] using lane w.toList l (29*2^15+(i-27013))

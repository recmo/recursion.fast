/-- The two source words of a one-byte shift need different lane weights. -/
def streamProjF (weights : List FE2) (l : ℕ) (next : Bool) : List FE2 :=
  (List.range 64).map fun z =>
    if next then (if z < 8 then weights.getD (64*l + (56+z)) 0 else 0)
    else (if 8 ≤ z then weights.getD (64*l + (z-8)) 0 else 0)

theorem streamProjF_dec (w : List FE2) (l : ℕ) (next : Bool) :
    (streamProjF w l next).map FE2.toE2 = SPB.streamProj (w.map FE2.toE2) l next := by
  unfold streamProjF SPB.streamProj
  rw [List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply]
  split_ifs <;> first | exact toE2_getD _ _ | exact toE2_zero'

/-- The two limb weights of one lane. They are invariant across rows. -/
def streamScaleF (w : List FE2) (l : ℕ) (k : Fin 32) (pt : List FE2) : FE2 :=
  let wt := w.map (invFrobFE2 k.1)
  ∑ c ∈ range 2, encKF wt l c * eqAtF (pt.take 1) c

theorem streamScaleF_dec (w : List FE2) (l j : ℕ) (k : Fin 32) (pt : List E2) (coeff : E2) :
    invFrobE2 k.1 coeff * (FE2.toE2 (streamScaleF w l k (pt.map FE2.ofE2)) *
      eqAtF ((pt.drop 1).take 20) j) =
    SPB.streamLane (w.map FE2.toE2) l j coeff k pt := by
  have hw : (w.map (invFrobFE2 k.1)).map FE2.toE2 = (w.map FE2.toE2).map (invFrobE2 k.1) := by
    simp only [List.map_map]
    exact List.map_congr_left fun x _ => toE2_invFrobFE2 k.1 x
  unfold streamScaleF SPB.streamLane
  dsimp only
  rw [← coe_tE, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, coe_tE, toE2_encKF, hw, toE2_eqAtF, List.map_take, map_toE2_ofE2,
    eqPt_appendB, bitsF_length, C44.eqPt_bitsF', C44.eqPt_bitsF', List.take_take, min_self]
  ring

/-- Two ten-coordinate tables cover all 20-bit word addresses. -/
def streamLookupF (p : List FE2) : ℕ → FE2 :=
  let lo := eqKernelAF (p.take 10)
  let hi := eqKernelAF (p.drop 10)
  if p.length = 20 then fun w =>
    lo.getD (w%1024) 0 * hi.getD (w/1024%1024) 0
  else eqAtF p

theorem streamLookupF_eq (p : List FE2) : streamLookupF p = eqAtF p := by
  funext w
  unfold streamLookupF
  split
  · rename_i h
    dsimp only
    have hl : (p.take 10).length = 10 := by simp [h]
    have hh : (p.drop 10).length = 10 := by simp [h]
    rw [eqKernelAF_getD, eqKernelAF_getD, hl, hh, show (2 : ℕ)^10 = 1024 from rfl, ite_eq_left (Nat.mod_lt _ (show (0 : ℕ) < 1024 by decide)),
        ite_eq_left (Nat.mod_lt _ (show (0 : ℕ) < 1024 by decide))]
    conv_rhs => rw [← List.take_append_drop 10 p, eqAtF_append, hl]
    rw [eqAtF_mod (p.take 10) w, hl, eqAtF_mod (p.drop 10) (w/2^10), hh]
    rfl
  · rfl

def streamMixF (plain shifted carry : FE2) (lookup : ℕ → FE2) (i : ℕ) : FE2 :=
  if i < 19758 then plain * lookup (29*2^15+i)
  else if i < 46782 then
    let j := 30*2^15+(i-19758)
    shifted * lookup j + carry * lookup (j+1)
  else plain * lookup (29*2^15+(i-27013))

def spBotWtStreamF (claim : KClaimF) (k : Fin 32) (pt : List FE2) : FE2 :=
  let w := claim.weights.toList
  let lookup := streamLookupF ((pt.drop 1).take 20)
  ∑ l ∈ range 17,
    let plain := streamScaleF w l k pt
    let shifted := streamScaleF (streamProjF w l false) 0 k pt
    let carry := streamScaleF (streamProjF w l true) 0 k pt
    ∑ x ∈ range 2752, invFrobFE2 k.1
      (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) x) *
      streamMixF plain shifted carry lookup (17*x+l)

theorem toE2_spBotWtStreamF (claim : KClaimF) (k : Fin 32) (pt : List E2) :
    FE2.toE2 (spBotWtStreamF claim k (pt.map FE2.ofE2)) = SPB.spBotWtStream claim.dec k pt := by
  unfold spBotWtStreamF SPB.spBotWtStream
  dsimp only
  simp only [← coe_tE, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, coe_tE, toE2_invFrobFE2, ← coe_tE, map_mul, coe_tE, toE2_eqAtF,
    toE2_eqAtF, List.map_drop, List.map_take, streamLookupF_eq]
  unfold streamMixF SPB.streamTerm
  split_ifs <;> simp only [← coe_tE, map_add, map_mul] <;> simp only [coe_tE, toE2_eqAtF, List.map_take, List.map_drop,
    map_toE2_ofE2, mul_add, streamScaleF_dec, streamProjF_dec, KClaimF.dec]

/- The top sponge endpoint is typically an outer product of 64 bit weights
   and 25 lane weights. Verify the proposed factors on all 1600 entries
   before sharing one pair of lane sums. No shape assumption is needed. -/
private def rankBits (w : Array FE2) := Array.ofFn (n := 64) fun z => w.getD z.val 0

private def rankScale (w : Array FE2) :=
  let u := (w.getD 0 0)⁻¹
  Array.ofFn (n := 25) fun l => m2B (w.getD (64*l.val) 0) u

private def rankCheck (w bits scale : Array FE2) :=
  (List.range 25).all fun l => (List.range 64).all fun z =>
    decide (w.getD (64*l+z) 0 = m2B (bits.getD z 0) (scale.getD l 0))

private def rankLanes (bits scale : Array FE2) (c : Nat) :=
  let s := sumU (fun z => m2UK (sigma32FK c z).val (bits.getD z 0)) 0 64
  Array.ofFn (n := 25) fun l => m2B s (scale.getD l.val 0)

private theorem rankLanes_eq (k : Fin 32) (w bits scale : Array FE2) (c : Nat)
    (h : rankCheck w bits scale = true) :
    rankLanes (bits.map (invFrobFE2 k.val)) (scale.map (invFrobFE2 k.val)) c =
      bankLanes (w.map (invFrobFE2 k.val)) c := by
  have h0 : invFrobFE2 k.val 0 = 0 := by
    apply FE2.toE2_injective
    rw [toE2_invFrobFE2,FE2.toE2_zero,invFrobE2_zero]
  have hm (a b : FE2) : invFrobFE2 k.val (a*b) = invFrobFE2 k.val a * invFrobFE2 k.val b := by
    apply FE2.toE2_injective
    rw [toE2_invFrobFE2,FE2.fe2_mul_eq,invFrobE2_mul,FE2.fe2_mul_eq,
      toE2_invFrobFE2,toE2_invFrobFE2]
  have hg (a : Array FE2) (i : Nat) :
      (a.map (invFrobFE2 k.val)).getD i 0 = invFrobFE2 k.val (a.getD i 0) := by
    rw [Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,Array.getElem?_map]
    cases a[i]? <;> simp [h0]
  have he (s : FK) (x : FE2) : (m2UK s.val x).fin = FE2.mulK x s := by
    rw [fin_m2UK_eq,fe2MulK_eq,mul_comm]
    rfl
  simp only [rankCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq,m2B_mul] at h
  simp only [rankLanes,sum64,bankLanes_eq,he,hg,fe2MulK_eq,sumRangeFE2_eq,m2B_mul]
  congr 1
  funext l
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [h l.val l.isLt z (Finset.mem_range.mp hz),hm,mul_right_comm]

private def rankRows (claim : KClaimF) (bits scale : Array FE2) : BankRows :=
  let pt := powerRows (claim.point.drop 12).toArray
  let bs := powerRows bits
  let sc := powerRows scale
  Array.ofFn fun k : Fin 32 =>
    let p := (pt.getD k.val #[]).toList
    let seg := Array.ofFn (n := 6) fun i => eqAtFB p i.val
    let b := bs.getD k.val #[]
    let s := sc.getD k.val #[]
    (bankExpand seg (rankLanes b s 0), bankExpand seg (rankLanes b s 1))

private def checkedRows (claim : KClaimF) : BankRows :=
  let b := rankBits claim.weights
  let s := rankScale claim.weights
  if rankCheck claim.weights b s then rankRows claim b s else bankRows claim

private theorem checkedRow_eq (claim : KClaimF) (k : Fin 32) :
    (checkedRows claim).getD k.val (#[],#[]) = makeRow (claim.weights.map (invFrobFE2 k.val))
      ((claim.point.drop 12).map (invFrobFE2 k.val)) := by
  unfold checkedRows
  dsimp only
  split
  · rename_i h
    rw [rankRows,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left k.isLt,Option.getD_some]
    simp only [powerRows_eq _ k,rankLanes_eq k _ _ _ _ h,Array.toList_map,
      makeRow_eq]
  · exact row_eq _ _

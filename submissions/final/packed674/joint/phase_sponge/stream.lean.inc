private theorem streamLane_sum (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (weights : List E2) (w l : ℕ) (hw : w < 2^20) (coeff : E2) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), streamLane weights l w coeff k (boolPt 21 idx) * ofK2 (q32 idx)) =
    coeff * ∑ z ∈ range 64, weights.getD (64*l+z) 0 *
      bitF ((unpackStack32 q32 w).toBitVec.getLsbD z) := by
  rw [← Lvm6.SPB.frob32_single_word q32 hlow ⟨0,[],[],weights⟩ w l hw coeff]
  refine Finset.sum_congr rfl fun k _ => congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ => congrArg (· * ofK2 (q32 idx)) ?_)
  refine Finset.sum_congr rfl fun c hc => ?_
  have eq := Lvm6.SPB.eqPt_bits3_boolPt (d₁ := 1) (d₂ := 20) (d₃ := 0)
    rfl (Finset.mem_range.mp hc) hw (by decide : 0 < 2^0) idx.2
  simp only [show (bitsF 0 0 : List E2) = [] from rfl, List.append_nil, mul_zero, add_zero,
    show c + 2^1*w = 2*w+c by omega] at eq
  rw [eq]

private theorem joined_bit (a b : K) (z : ℕ) (hz : z < 64) :
    (K.ofLane ((K.lane a >>> 8) ^^^ (K.lane b <<< 56))).toBitVec.getLsbD z =
      if z < 56 then a.toBitVec.getLsbD (8+z) else b.toBitVec.getLsbD (z-56) := by
  change ((a.toBitVec >>> (8 : ℕ)) ^^^ (b.toBitVec <<< (56 : ℕ))).getLsbD z = _
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  split
  · simp only [show z < 56 by omega,decide_true,Bool.not_true,Bool.and_false,Bool.false_and,Bool.xor_false]
  · simp only [show ¬ z < 56 by omega,decide_false,Bool.not_false,hz,decide_true,Bool.true_and,
      BitVec.getLsbD_of_ge _ (8+z) (by omega : 64 ≤ 8+z),Bool.false_xor]

private theorem proj_get (ws : List E2) (l : ℕ) (next : Bool) (z : ℕ) (hz : z < 64) :
    (streamProj ws l next).getD z 0 =
      if next then (if z < 8 then ws.getD (64*l + (56+z)) 0 else 0)
      else (if 8 ≤ z then ws.getD (64*l + (z-8)) 0 else 0) := by
  simp [streamProj,List.getD_eq_getElem?_getD,hz]

private theorem joined_dot (ws : List E2) (l : ℕ) (a b : K) :
    (∑ z ∈ range 64, (streamProj ws l false).getD z 0 * bitF (a.toBitVec.getLsbD z)) +
    (∑ z ∈ range 64, (streamProj ws l true).getD z 0 * bitF (b.toBitVec.getLsbD z)) =
    ∑ z ∈ range 64, ws.getD (64*l+z) 0 *
      bitF ((K.ofLane ((K.lane a >>> 8) ^^^ (K.lane b <<< 56))).toBitVec.getLsbD z) := by
  conv => lhs; rw [show range 64 = range (8+56) from rfl,Finset.sum_range_add,Finset.sum_range_add]
  conv => rhs; rw [show range 64 = range (56+8) from rfl]
  rw [Finset.sum_range_add]
  have first : (∑ z ∈ range 8, (streamProj ws l false).getD z 0 * bitF (a.toBitVec.getLsbD z)) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [proj_get _ _ _ _ (by omega),ite_eq_right (by decide),ite_eq_right (by omega),zero_mul]
  have last : (∑ z ∈ range 56, (streamProj ws l true).getD (8+z) 0 *
      bitF (b.toBitVec.getLsbD (8+z))) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have := Finset.mem_range.mp hz
    rw [proj_get _ _ _ _ (by omega),ite_eq_left rfl,ite_eq_right (by omega),zero_mul]
  rw [first,last,zero_add,add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun z hz => ?_
    have h := Finset.mem_range.mp hz
    rw [proj_get _ _ _ _ (by omega),ite_eq_right (by decide),ite_eq_left (by omega),
      Nat.add_sub_cancel_left,joined_bit _ _ _ (by omega),ite_eq_left h]
  · refine Finset.sum_congr rfl fun z hz => ?_
    have h := Finset.mem_range.mp hz
    rw [proj_get _ _ _ _ (by omega),ite_eq_left rfl,ite_eq_left h,
      joined_bit _ _ _ (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

private theorem streamTerm_sum (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (weights : List E2) (l i : ℕ) (hi : i < 46784) (coeff : E2) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), streamTerm weights l i coeff k (boolPt 21 idx) * ofK2 (q32 idx)) =
    coeff * ∑ z ∈ range 64, weights.getD (64*l+z) 0 *
      bitF ((streamWord (unpackStack32 q32) i).toBitVec.getLsbD z) := by
  by_cases a : i < 19758
  · simp only [streamTerm, streamWord, ite_eq_left a]
    exact streamLane_sum q32 hlow weights _ _ (by omega) _
  by_cases b : i < 46782
  · simp only [streamTerm,streamWord,ite_eq_right a,ite_eq_left b]
    rw [Lvm6.SPB.frob32_add_wt,streamLane_sum q32 hlow _ _ _ (by omega),
      streamLane_sum q32 hlow _ _ _ (by omega),← mul_add]
    simp only [mul_zero,zero_mul,zero_add]
    rw [joined_dot]
  · simp only [streamTerm,streamWord,ite_eq_right a,ite_eq_right b,ite_eq_left hi]
    exact streamLane_sum q32 hlow weights _ _ (by omega) _

theorem spBotWtStream_sum (q32 : Stack) (claim : KClaim E2)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtStream claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    eqAtF (claim.point.drop 12) 0 *
      ∑ x ∈ range 2752, eqAtF (claim.point.take 12) x *
        ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((streamWord (unpackStack32 q32) (17*x+l)).toBitVec.getLsbD z) := by
  unfold spBotWtStream
  rw [Lvm6.SPB.frob32_linear_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rw [Lvm6.SPB.frob32_linear_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  rw [streamTerm_sum q32 hlow _ _ _ (by omega),mul_assoc]

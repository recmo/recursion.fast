/-- A contiguous window of the shared WOTS and statement input rows. -/
noncomputable def spBotWtX (row src n : ℕ) (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  let ptK := claim.point.map (invFrobE2 k.1)
  let wtK := claim.weights.map (invFrobE2 k.1)
  ∑ c ∈ range 2, ∑ j ∈ range n, ∑ l ∈ range 17,
    (eqAtF (ptK.drop 12) 0 * eqAtF (ptK.take 12) (row + j) * encK wtK l c) *
    eqPt (bitsF c 1 ++ bitsF (src + j) 10 ++ bitsF (992 + l) 10) pt

private theorem spBotWtX_sum (row src n : ℕ) (hsrc : src + n ≤ 1024) (q32 : Stack) (claim : KClaim E2)
    (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ idx : Fin (2 ^ 21), spBotWtX row src n claim k (boolPt 21 idx) * ofK2 (q32 idx)) =
    eqAtF (claim.point.drop 12) 0 *
      ∑ j ∈ range n, eqAtF (claim.point.take 12) (row + j) *
        ∑ l ∈ range 17, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
          bitF ((xOfB (unpackStack32 q32) (src + j) l).toBitVec.getLsbD z) := by
  have hrew : ∀ (k : Fin 32) (idx : Fin (2 ^ 21)),
      spBotWtX row src n claim k (boolPt 21 idx) =
        ∑ j ∈ range n, ∑ l ∈ range 17, ∑ c ∈ range 2,
          invFrobE2 k.1 (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) (row + j)) *
            encK (claim.weights.map (invFrobE2 k.1)) l c *
            (if idx.1 = 2 * (src + j + 2 ^ 10 * (992 + l)) + c then 1 else 0) := by
    intro k idx
    unfold spBotWtX; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    have hl' := Finset.mem_range.1 hl; have hc' := Finset.mem_range.1 hc
    rw [eqPt_bits3_boolPt (d₁ := 1) (d₂ := 10) (d₃ := 10) rfl hc' (by omega) (by omega) idx.2,
      show c + 2 ^ 1 * (src + j) + 2 ^ (1 + 10) * (992 + l) =
        2 * (src + j + 2 ^ 10 * (992 + l)) + c by ring,
      invFrobE2_mul, invFrobE2_eqAtF, invFrobE2_eqAtF, List.map_drop, List.map_take]
  rw [Finset.sum_congr rfl fun k _ ↦ congrArg (frobE2 k.1)
    (Finset.sum_congr rfl fun idx _ ↦ by rw [hrew k idx]), frob32_linear_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [frob32_linear_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [frob32_single_word q32 hlow claim (src + j + 2 ^ 10 * (992 + l)) l (by omega)]
  unfold xOfB; ring

/-- Weights of a single source lane for the cross-word byte shift.
    Source bits 8..63 fill positions 0..55 and the next word supplies 56..63. -/
def streamProj (weights : List E2) (l : ℕ) (next : Bool) : List E2 :=
  (List.range 64).map fun z =>
    if next then (if z < 8 then weights.getD (64*l + (56+z)) 0 else 0)
    else (if 8 ≤ z then weights.getD (64*l + (z-8)) 0 else 0)

noncomputable def streamLane (weights : List E2) (l w : ℕ) (coeff : E2)
    (k : Fin 32) (pt : List E2) : E2 :=
  ∑ c ∈ range 2, invFrobE2 k.1 coeff * encK (weights.map (invFrobE2 k.1)) l c *
    eqPt (bitsF c 1 ++ bitsF w 20) pt

noncomputable def streamTerm (weights : List E2) (l i : ℕ) (coeff : E2)
    (k : Fin 32) (pt : List E2) : E2 :=
  if i < 19758 then streamLane weights l (29*2^15+i) coeff k pt
  else if i < 46782 then
    let j := 30*2^15+(i-19758)
    streamLane (streamProj weights l false) 0 j coeff k pt +
      streamLane (streamProj weights l true) 0 (j+1) coeff k pt
  else streamLane weights l (29*2^15+(i-27013)) coeff k pt

noncomputable def spBotWtStream (claim : KClaim E2) (k : Fin 32) (pt : List E2) : E2 :=
  ∑ x ∈ range 2752, ∑ l ∈ range 17, streamTerm claim.weights l (17*x+l)
    (eqAtF (claim.point.drop 12) 0 * eqAtF (claim.point.take 12) x) k pt

theorem isMA_spBotWtStream (claim : KClaim E2) (k : Fin 32) :
    IsMA 21 (spBotWtStream claim k) := by
  have sm (n : ℕ) (f : ℕ → List E2 → E2) (h : ∀ i, IsMA 21 (f i)) :
      IsMA 21 (fun p => ∑ i ∈ range n, f i p) := by
    induction n with
    | zero => simpa using isMA_const (0 : E2) 21
    | succ n ih => simpa only [Finset.sum_range_succ] using ih.add (h n)
  have lane (ws : List E2) (l w : ℕ) (c : E2) : IsMA 21 (streamLane ws l w c k) :=
    sm 2 _ fun _ => (isMA_eqPt _ 21).smul _
  have term (ws : List E2) (l i : ℕ) (c : E2) : IsMA 21 (streamTerm ws l i c k) := by
    unfold streamTerm
    split_ifs
    · exact lane ..
    · exact (lane ..).add (lane ..)
    · exact lane ..
  exact sm 2752 _ fun _ => sm 17 _ fun _ => term ..

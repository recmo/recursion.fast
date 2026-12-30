import RadiusL2Mask

namespace RadiusL2.Numeric.Mask
open RadiusShorten RadiusCollect
noncomputable section

variable {M : Mask}

def prior (h : M.valid) : Plain.Pricing M.t (val beta) (val M.pair) (val M.clip) where
  R := rates h
  degree := rfl
  v := M.v
  credit := credit
  late := by norm_num [v,val,beta]
  loss := rfl
  odds := op h
  z := M.z
  zp := zp h
  P := -val (log M.w Q)
  F := val M.F
  upper := rank h
  lower := lower h
  ordered := by
    refine (lower h).trans (le_trans ?_ (rank h))
    have := h.2.1
    change bits ((2:ℝ)^64/(101+M.w)) ≤ bits ((2:ℝ)^64/M.w)
    apply (bits_le (by positivity) (by positivity)).mpr
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  pair := (pair_le h).1
  clip := (pair_le h).2

theorem upper_total (h : M.valid) : (prior h).total ≤ ((M.j+M.q:ℕ):ℝ)/M.j := by
  have hp := zp h
  have hi := hit_upper (r:=M.r) h.1 h.2.2.2.2.2.2.1
  change 1 + M.z*nextHit M.t ((M.r:ℝ)/M.s/(1+(M.r:ℝ)/M.s)) ≤ _
  obtain ⟨_,_,_,_,hj,_,hs,hh,_⟩ := h
  have hS : (0:ℝ) < S := by norm_num [S]
  rw [show (M.r:ℝ)/M.s/(1+(M.r:ℝ)/M.s) = M.r/((M.s:ℝ)+M.r) by field_simp]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hi hp.le) 1).trans
  change 1 + M.z*((M.H:ℝ)/S) ≤ _
  apply le_of_eq
  unfold z
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
  field_simp

theorem fee (h : M.valid) : val (log M.j (M.j+M.q)) ≤ -bits (prior h).total := by
  have ht : 0 < (prior h).total := by
    have p := (prior h).odds
    have g := (prior h).zp
    unfold Plain.Pricing.total
    rw [← Plain.atoms p]
    have hn (i : Fin M.t) : 0 ≤ i.val*Plain.atom (prior h).v.odds i.val := by
      unfold Plain.atom
      positivity
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hn i)
    positivity
  have e := upper_total h
  obtain ⟨_,_,_,_,hj,_,_,_,_,_,hq,_⟩ := h
  have g := quote (by positivity) hq
  have le := (bits_le ht (by positivity)).mpr e
  rw [bits_div (by positivity) (by positivity)] at le g
  linarith only [le,g]

theorem fixed_quote (h : M.valid) : val M.base ≤ (prior h).base 2752512 := by
  change _ ≤ -((2752512:ℕ):ℝ)*bits (prior h).total - (-val (log M.w Q))*101*(M.t-1:ℕ)
  rw [base,val_add,val_mul,val_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [fee h]

def trial (M : Mask) (N scale : ℝ) (hn : 0 < N) (hs : 0 ≤ scale) (l u d : ℕ → ℝ) :
    Trial := ⟨M.t,N,val M.base,scale,.trimmed (val beta) (val M.pair) (val M.clip) l u d,hn,hs⟩

theorem priced (h : M.valid) (N scale : ℝ) (hn : 0 < N) (hs : 0 ≤ scale) (l u d : ℕ → ℝ) :
    Priced (M.trial N scale hn hs l u d) :=
  .trimmed (prior h) rfl (fixed_quote h)

theorem active (h : M.valid) (N scale : ℝ) (hn : 0 < N) (hs : 0 ≤ scale)
    {l z u : ℝ} (hl : 0 ≤ l) (lz : l ≤ z) (zu : z ≤ u) (hu : u ≤ 1)
    {d : ℕ → ℝ} (hd : ∀ i < M.t, 0 < d i) :
    (M.trial N scale hn hs (fun i => nextHit i l) (fun i => nextHit i u) d).active z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,c⟩ := h
  refine ⟨by norm_num [val,beta,U],by unfold val; positivity,by unfold val; positivity,?_,
    fun i _ => next_mono i hl lz (zu.trans hu),
    fun i _ => next_mono i (hl.trans lz) zu hu,hd⟩
  have e := val_mono c
  rw [val_U,Int.cast_ofNat,val_add,val_add,show 2*beta = beta+beta by ring,val_add] at e
  rw [two_mul]
  exact e

end
end RadiusL2.Numeric.Mask
#print axioms RadiusL2.Numeric.Mask.priced

import RadiusL2Inter

namespace RadiusL2.Numeric.Inter
open RadiusShorten
noncomputable section

variable {I : Inter}

theorem domain (h : I.Good) :
    val (log (100*(D-I.g)) (D*(100+I.z))) ≤ bits (1-(prior h).g)+bits (prior h).a := by
  have hd : 0 < D := by decide
  rw [← bits_mul (sub_pos.mpr (prior h).g1) (prior h).ha]
  apply (quote (by positivity) h.hb).trans
  apply le_of_eq
  refine congrArg bits ?_
  change _ = (1-(I.g:ℝ)/D)*I.empty
  rw [← diff h.hg']
  unfold empty
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp

theorem fixed_quote (h : I.Good) : val I.base ≤ (prior h).fixed 2752512 := by
  have hq : 0 < Q := by decide
  have P := quote h.hw (le_trans h.hw' (Nat.le_mul_of_pos_left Q hq))
  rw [base,val_add,val_add,val_mul,val_mul,val_mul,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_ofNat]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (domain h) (by positivity))
    (mul_le_mul_of_nonneg_left (odds_quote h) (by positivity)))
    (mul_le_mul_of_nonneg_left P (by positivity))

theorem factor (h : I.Good) :
    val (log (I.g*(100+I.z)) (100*(D-I.g))) ≤
      bits (prior h).g - bits (1-(prior h).g) - bits (prior h).a := by
  have hd : 0 < D := by decide
  have := Nat.sub_pos_of_lt h.hg'
  rw [sub_sub,← bits_mul (sub_pos.mpr (prior h).g1) (prior h).ha,
    ← bits_div (prior h).g0 (mul_pos (sub_pos.mpr (prior h).g1) (prior h).ha)]
  apply (quote (by positivity) h.hi).trans
  apply le_of_eq
  refine congrArg bits ?_
  change _ = (I.g:ℝ)/D/((1-(I.g:ℝ)/D)*I.empty)
  rw [← diff h.hg']
  unfold empty
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp

theorem cost_quote (h : I.Good) : val I.inside ≤ (prior h).cost := by
  have hd : 0 < D := by decide
  have hq : 0 < Q := by decide
  have e := quote hd (le_trans (by decide : D ≤ Q)
    (Nat.le_mul_of_pos_left Q (Nat.sub_pos_of_lt h.hq')))
  rw [diff h.hq'] at e
  have f := quote hq (Nat.le_mul_of_pos_left Q h.hw)
  rw [bits_div (by have := h.hw; positivity) (by positivity)] at f
  have g : val (log I.w Q) ≤ -bits (prior h).ρ := by
    change _ ≤ -bits ((Q:ℝ)/I.w)
    rw [bits_div (by positivity) (by have := h.hw; positivity),neg_sub]
    exact f
  rw [inside,val_add,val_add,val_mul,Interpolation.cost,sub_eq_add_neg
    (_+_ : ℝ) (bits _)]
  exact add_le_add (add_le_add (factor h) (mul_le_mul_of_nonneg_left e
    (Nat.cast_nonneg I.t))) g

def trial (I : Inter) (N scale : ℝ) (hn : 0 < N) (hs : 0 ≤ scale) : Trial :=
  ⟨I.t,N,val I.base,scale,.interpolate (val I.inside) (val I.price),hn,hs⟩

theorem priced (h : I.valid) (N scale : ℝ) (hn : 0 < N) (hs : 0 ≤ scale) :
    Priced (I.trial N scale hn hs) := by
  have ok := good h
  refine .interpolate (prior ok) rfl ?_ (fixed_quote ok) (cost_quote ok) (pair_quote ok)
  change (2:ℝ)^64 = (I.w:ℝ)*((Q:ℝ)/I.w)
  rw [mul_div_cancel₀ _ (by have := ok.hw; positivity : (I.w:ℝ) ≠ 0),
    Q,Nat.cast_pow,Nat.cast_ofNat]

end
end RadiusL2.Numeric.Inter
#print axioms RadiusL2.Numeric.Inter.priced

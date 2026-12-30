import RadiusL2CloudPrior

namespace RadiusL2.Numeric.Cloud
open RadiusShorten Finset
noncomputable section

variable {C : Cloud}

theorem active (h : C.valid) :
    0 ≤ val C.price ∧ val C.price + bits (C.t.choose 2) ≤ 83 := by
  refine ⟨by have := h.2.2.2.2.2.1; unfold val; positivity,?_⟩
  have hp := pp h
  have hz : (0:ℝ) < Z := by norm_num [Z]
  have hw := fp
  have hf : (C.f:ℝ) ≤ 2^19*Z := by exact_mod_cast h.2.2.2.1
  have hf' : (C.f:ℝ) ≤ 2^19*Z*(101+fee) :=
    hf.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have g := priced_pair h
  rw [cancel_price _ fp (op h) rfl] at g
  rw [← pairs_eq]
  have ho := op h
  apply (add_le_add_left g _).trans
  rw [← bits_mul (by positivity) (by positivity)]
  have e : bits ((2:ℝ)^83) = 83 := by rw [bits_pow,bits_two]; norm_num
  apply le_trans _ e.le
  apply (bits_le (by positivity) (by positivity)).mpr
  unfold odds
  rw [show (2:ℝ)^83 = 2^64*2^19 by norm_num]
  field_simp
  linarith only [hf']

def options (h : C.valid) := List.ofFn (fun i => Part.rate (h.2.2.2.2.2.2 i))

def trial (h : C.valid) (N scale : ℝ) (hn : 0 < N) (hs : 0 ≤ scale) : Trial :=
  ⟨C.t,N,val C.base,scale,.stars (val X) (val C.price) (options h),hn,hs⟩

theorem priced (h : C.valid) (N scale : ℝ) (hn : 0 < N) (hs : 0 ≤ scale) :
    Priced (trial h N scale hn hs) := by
  refine .stars (prior h) R fee (by norm_num [R]) fp (comps h) (cap h).le rfl
    equality ?_ upper (priced_pair h) ?_
  · change val C.base ≤ (2752512:ℕ)*bits C.a - ((C.t-1:ℕ):ℝ)*101*bits R
    rw [base,val_sub,val_mul,val_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (quote C.tp h.2.2.1) (by positivity))
      (mul_le_mul_of_nonneg_left upper (by positivity))
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨i,Part.covers _ _ _⟩

theorem usable (h : C.valid) (N scale : ℝ) (hn : 0 < N) (hs : 0 ≤ scale) (z : ℝ) :
    (trial h N scale hn hs).active z :=
  ⟨by norm_num [val,X,U],active h⟩

end
end RadiusL2.Numeric.Cloud
#print axioms RadiusL2.Numeric.Cloud.priced

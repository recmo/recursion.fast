import RadiusL2Quote

namespace RadiusL2.Numeric
open RadiusShorten
noncomputable section

structure Inter where
  t : ℕ
  w : ℕ
  g : ℕ
  q : ℕ
  z : ℕ

namespace Inter
variable (I : Inter)

def price := log (Q*I.z) ((101+I.w)*100*pairs I.t)
def inside := log (I.g*(100+I.z)) (100*(D-I.g)) + (I.t:ℤ)*log (D-I.q) D + log I.w Q
def base := (2752512:ℕ)*log (100*(D-I.g)) (D*(100+I.z)) +
  (I.t*101:ℕ)*log I.q (D-I.q) + (101:ℕ)*log Q I.w

def valid : Prop :=
  2 ≤ I.t ∧ 0 < I.w ∧ I.w ≤ Q ∧ 0 < I.g ∧ I.g < D ∧ 0 < I.q ∧ I.q < D ∧
  0 < I.z ∧ I.z ≤ 100*(101+I.w) ∧ 0 ≤ I.price ∧
  (101+I.w)*100*pairs I.t ≤ Q*I.z*Q ∧ 100*(D-I.g) ≤ I.g*(100+I.z)*Q ∧
  D*(100+I.z) ≤ 100*(D-I.g)*Q

instance : Decidable I.valid := by unfold valid; infer_instance

structure Good : Prop where
  ht : 2 ≤ I.t
  hw : 0 < I.w
  hw' : I.w ≤ Q
  hg : 0 < I.g
  hg' : I.g < D
  hq : 0 < I.q
  hq' : I.q < D
  hz : 0 < I.z
  hz' : I.z ≤ 100*(101+I.w)
  hp : 0 ≤ I.price
  hp' : (101+I.w)*100*pairs I.t ≤ Q*I.z*Q
  hi : 100*(D-I.g) ≤ I.g*(100+I.z)*Q
  hb : D*(100+I.z) ≤ 100*(D-I.g)*Q

variable {I}

theorem good (h : I.valid) : I.Good := by
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n⟩ := h
  exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n⟩

theorem Good.pair (h : I.Good) : 0 < pairs I.t := by
  rw [pairs_eq]; exact Nat.choose_pos h.ht

def odds (I : Inter) := (I.z:ℝ)/(100*pairs I.t)
def empty (I : Inter) := 100/(100+(I.z:ℝ))

theorem Good.op (h : I.Good) : 0 < I.odds := by
  have := h.pair
  have := h.hz
  unfold odds
  positivity

theorem ep (I : Inter) : 0 < I.empty := by unfold empty; positivity

def prior (h : I.Good) : Interpolation I.t where
  ht := lt_of_lt_of_le (by decide : 0 < 2) h.ht
  a := I.empty
  b := I.empty*I.odds
  ha := I.ep
  hb := mul_pos I.ep h.op
  cap := by
    have := h.pair
    rw [← pairs_eq]
    unfold empty odds
    apply le_of_eq
    field_simp
  q := (I.q:ℝ)/D
  g := (I.g:ℝ)/D
  q0 := by have := h.hq; unfold D; positivity
  q1 := (div_lt_one (by norm_num [D] : (0:ℝ) < D)).mpr (by exact_mod_cast h.hq')
  g0 := by have := h.hg; unfold D; positivity
  g1 := (div_lt_one (by norm_num [D] : (0:ℝ) < D)).mpr (by exact_mod_cast h.hg')
  ρ := (Q:ℝ)/I.w
  fee := I.w
  one := (one_le_div (by have := h.hw; positivity : (0:ℝ) < I.w)).mpr (by exact_mod_cast h.hw')
  positive := by exact_mod_cast h.hw

theorem pair_quote (h : I.Good) :
    val I.price ≤ pairPrice (prior h).toPairPrior (prior h).fee := by
  have := h.pair
  have := h.hw
  rw [cancel_price _ (prior h).positive h.op rfl]
  apply (quote (by positivity) h.hp').trans
  apply le_of_eq
  refine congrArg bits ?_
  change _ = (2:ℝ)^64/(101+I.w)*I.odds
  unfold odds
  rw [Nat.cast_mul,show (Q:ℝ) = 2^64 by rw [Q,Nat.cast_pow,Nat.cast_ofNat]]
  push_cast
  field_simp

theorem active (h : I.Good) : 0 ≤ val I.price ∧ val I.price + bits (I.t.choose 2) ≤ 64 := by
  refine ⟨by unfold val; have := h.hp; positivity,?_⟩
  have hp := h.pair
  have hw := h.hw
  have hz : (I.z:ℝ) ≤ 100*(101+I.w) := by exact_mod_cast h.hz'
  have := h.hz
  rw [← pairs_eq]
  apply (add_le_add_left (quote (by positivity) h.hp') _).trans
  push_cast
  have q : (Q:ℝ) = 2^64 := by rw [Q,Nat.cast_pow,Nat.cast_ofNat]
  rw [q,← bits_mul (by positivity) (by positivity)]
  have e : bits ((2:ℝ)^64) = 64 := by rw [bits_pow,bits_two]; norm_num
  apply le_trans _ e.le
  apply (bits_le (by positivity) (by positivity)).mpr
  field_simp
  linarith only [hz]

theorem diff {x : ℕ} (h : x < D) : ((D-x:ℕ):ℝ)/D = 1-(x:ℝ)/D := by
  have : (0:ℝ) < D := by norm_num [D]
  rw [Nat.cast_sub h.le]
  field_simp

theorem odds_quote (h : I.Good) :
    val (log I.q (D-I.q)) ≤ bits (prior h).q - bits (1-(prior h).q) := by
  have hD : (0:ℝ) < D := by norm_num [D]
  have hb : 0 < D-I.q := Nat.sub_pos_of_lt h.hq'
  have e : D-I.q ≤ I.q*Q := le_trans (Nat.sub_le _ _) (le_trans (by decide : D ≤ Q)
    (Nat.le_mul_of_pos_left Q h.hq))
  rw [← bits_div (prior h).q0 (sub_pos.mpr (prior h).q1)]
  apply (quote hb e).trans
  apply le_of_eq
  refine congrArg bits ?_
  change _ = (I.q:ℝ)/D/(1-(I.q:ℝ)/D)
  rw [← diff h.hq']
  field_simp

end Inter
end
end RadiusL2.Numeric

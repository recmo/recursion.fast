import RadiusL2Quote

namespace RadiusL2.Numeric
open RadiusShorten Finset
noncomputable section

def R : ℕ := 82772439736412144
def X : ℤ := 942879540
def Z : ℕ := 27525120000

theorem upper : bits (R:ℝ) ≤ val X := by
  have e := quote (by decide : 0 < R) (by decide : R ≤ 1*Q)
  rw [Nat.cast_one,bits_div (by norm_num) (by norm_num [R]),bits_one,zero_sub] at e
  have g : log 1 R = -X := by decide +kernel
  rw [g,val,Int.cast_neg,neg_div,neg_le_neg_iff] at e
  exact e

theorem limit {v : ℤ} (h : v ≤ 83*(U:ℤ)) : val v ≤ 83 := by
  have q := val_mono h
  rw [val_U,Int.cast_ofNat] at q
  exact q

structure Part where
  w : ℕ
  r : ℕ
  s : ℕ

namespace Part
variable (p : Part) (t : ℕ)

def hit := log (R*p.r) p.s
def offset := log p.w Z + (t:ℤ)*log p.s (p.s+p.r) - X

-- The two last inequalities control deleting a hit and deleting a pair.
def valid : Prop := 0 < p.w ∧ 0 < p.r ∧ 0 < p.s ∧ p.s ≤ R*p.r*Q ∧
  Z ≤ p.w*Q ∧ p.s+p.r ≤ p.s*Q ∧ p.hit ≤ 83*(U:ℤ) ∧
  2*p.hit+p.offset t ≤ 83*(U:ℤ)

instance : Decidable (p.valid t) := by unfold valid; infer_instance

variable {p t}

def rate (h : p.valid t) : OptionRate where
  a := val p.hit
  b := val (p.offset t)
  step := limit h.2.2.2.2.2.2.1
  last := by
    have e := limit h.2.2.2.2.2.2.2
    rw [val_add,show (2:ℤ)*p.hit = p.hit+p.hit by ring,val_add] at e
    rw [two_mul]
    exact e

def component (h : p.valid t) (a : ℝ) (ha : 0 < a) : Component where
  w := a*((p.w:ℝ)/Z)
  o := (p.r:ℝ)/p.s
  hw := by have := h.1; unfold Z; positivity
  ho := by have := h.2.1; have := h.2.2.1; positivity

theorem covers (h : p.valid t) (a : ℝ) (ha : 0 < a) :
    (component h a ha).covers t a R (rate h) := by
  obtain ⟨hw,hr,hs,hh,hz,hm,_⟩ := h
  have hR : (0:ℝ) < R := by norm_num [R]
  have hZ : 0 < Z := by decide
  constructor
  · have e := quote hs hh
    rw [Nat.cast_mul,mul_div_assoc,bits_mul hR (by positivity)] at e
    exact e
  · have miss := quote (by positivity) hm
    rw [show (p.s:ℝ)/↑(p.s+p.r) = 1/(1+(p.r:ℝ)/p.s) by rw [Nat.cast_add]; field_simp,
      bits_div (by norm_num) (by positivity),bits_one,zero_sub] at miss
    change val (p.offset t) ≤ bits (a*((p.w:ℝ)/Z)) - bits a -
      t*bits (1+(p.r:ℝ)/p.s) - bits R
    rw [offset,val_sub,val_add,val_mul,bits_mul ha (by positivity)]
    linarith only [quote hZ hz,mul_le_mul_of_nonneg_left miss (Nat.cast_nonneg (α:=ℝ) t),upper]

end Part
end
end RadiusL2.Numeric

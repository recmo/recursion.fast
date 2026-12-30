import RadiusL2Cloud

namespace RadiusL2.Numeric
open RadiusShorten Finset
noncomputable section

structure Cloud where
  t : ℕ
  f : ℕ
  ps : Fin 3 → Part

namespace Cloud
variable (C : Cloud)

def total := Z+C.f+(C.ps 0).w+(C.ps 1).w+(C.ps 2).w
def denom := (101*R+Q)*Z*pairs C.t
def price := log (Q*R*C.f) C.denom
def base := (2752512:ℕ)*log Z C.total - ((C.t-1)*101:ℕ)*X

def valid : Prop :=
  2 ≤ C.t ∧ 0 < C.f ∧ C.total ≤ Z*Q ∧ C.f ≤ 2^19*Z ∧
  C.denom ≤ Q*R*C.f*Q ∧ 0 ≤ C.price ∧ ∀ i, (C.ps i).valid C.t

instance : Decidable C.valid := by unfold valid; infer_instance

def a := (Z:ℝ)/C.total
def odds := (C.f:ℝ)/((Z:ℝ)*pairs C.t)

theorem tp : 0 < C.total := by unfold total Z; omega
theorem ap : 0 < C.a := by have := C.tp; unfold a Z; positivity
variable {C}

theorem pp (h : C.valid) : 0 < pairs C.t := by rw [pairs_eq]; exact Nat.choose_pos h.1
theorem op (h : C.valid) : 0 < C.odds := by
  have := pp h
  have := h.2.1
  unfold odds Z
  positivity

def comps (h : C.valid) (i : Fin 3) := Part.component (h.2.2.2.2.2.2 i) C.a C.ap

theorem cap (h : C.valid) :
    C.a+C.t.choose 2*(C.a*C.odds) + ∑ i, (comps h i).w = 1 := by
  have hp := pp h
  have ht := C.tp
  have hz : (0:ℝ) < Z := by norm_num [Z]
  rw [← pairs_eq,Fin.sum_univ_three]
  simp only [comps,Part.component,a,odds]
  field_simp
  unfold total
  push_cast
  ring

def prior (h : C.valid) : PairPrior C.t where
  ht := lt_of_lt_of_le (by decide : 0 < 2) h.1
  a := C.a
  b := C.a*C.odds
  ha := C.ap
  hb := mul_pos C.ap (op h)
  cap := by
    rw [← cap h]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => (comps h i).hw.le)

def fee := (Q:ℝ)/R
theorem fp : 0 < fee := by norm_num [fee,Q,R]
theorem equality : (2:ℝ)^64 = fee*R := by
  rw [fee,div_mul_cancel₀ _ (by norm_num [R] : (R:ℝ) ≠ 0),Q,Nat.cast_pow,Nat.cast_ofNat]

theorem priced_pair (h : C.valid) :
    val C.price ≤ pairPrice (prior h) fee := by
  have hp := pp h
  have hz : (0:ℝ) < Z := by norm_num [Z]
  have hr : (0:ℝ) < R := by norm_num [R]
  have hq : (0:ℝ) < Q := by norm_num [Q]
  have hd : 0 < C.denom := by unfold denom Z Q; positivity
  rw [cancel_price _ fp (op h) rfl]
  apply (quote hd h.2.2.2.2.1).trans
  apply le_of_eq
  refine congrArg bits ?_
  unfold denom odds fee
  rw [← show (Q:ℝ) = 2^64 by rw [Q,Nat.cast_pow,Nat.cast_ofNat]]
  push_cast
  field_simp

end Cloud
end
end RadiusL2.Numeric

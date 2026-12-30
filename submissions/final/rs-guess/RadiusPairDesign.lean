import RadiusPairMask

namespace RadiusHistory.AuxDebit.PairCheck
open RadiusShorten Deletion
noncomputable section

/-- All indices of an auxiliary trial share the same shortening proof. -/
structure Design where
  R : Rates
  d : ℕ
  z : ℕ
  q : ℝ
  P : ℝ
  F : ℝ

namespace Design
variable (D : Design) (r : Raw)

def term : Terms := ⟨D.d,D.z,r.β,0⟩
def odds := (D.z:ℝ)/D.d

structure Valid : Prop where
  ho : 0 < D.odds
  hq : 0 < D.q
  cap : D.q < 1
  norm : 0 < Mask.normal D.odds r.t
  rank : bits D.R.rho ≤ D.P
  factor : D.F ≤ bits D.R.factor
  low : 0 ≤ D.P-D.F
  high : D.P-D.F ≤ r.C/(S:ℝ)
  pair : r.A/(S:ℝ) ≤ D.F + bits (D.q*D.odds^2/((1-D.q)*Mask.normal D.odds r.t))
  late : r.C/(S:ℝ)+r.β/(S:ℝ) ≤ D.P + bits D.odds
  rate : r.A+r.β+r.C ≤ 160*S
  upper : (D.term r).upper D.R
  lower : (D.term r).lower D.R

variable {D r} (h : D.Valid r)
include h

theorem quote (i : ℕ) (hi : i < r.t) :
    Quote D.R (D.term r) (r.price (D.P-D.F)) D.P D.F (1-D.q)
      (Mask.weight D.q D.odds r.t i) (Mask.suffix D.odds r.t i)
      (Mask.suffix D.odds r.t (i+1)) := by
  have ho := h.ho
  have hq := h.hq
  have hz := h.norm
  have late : (r.price (D.P-D.F)).secondClip + (r.price (D.P-D.F)).late ≤
      D.F + bits (D.term r).odds := by
    change (r.C/(S:ℝ)-(D.P-D.F)) + r.β/(S:ℝ) ≤ D.F + bits D.odds
    linarith only [h.late]
  refine ⟨ho,by unfold Mask.weight; positivity,h.rank,h.factor,
    (Mask.step D.odds r.t hi).le,?_,rfl,le_rfl,late,?_⟩
  · rw [add_assoc,Mask.pair _ _ _ hq h.cap ho hz]
    exact h.pair
  · change (↑(0:ℕ):ℝ) ≤ _
    rw [Nat.cast_zero]
    exact mul_nonneg (by linarith only [late]) (Nat.cast_nonneg _)

def ceiling (h : D.Valid r) : Cap :=
  ⟨r.A/(S:ℝ),r.A/(S:ℝ)+r.β/(S:ℝ),D.P-D.F,r.C/(S:ℝ)-(D.P-D.F),
    le_add_of_nonneg_right (by positivity),by positivity,h.low,sub_nonneg.mpr h.high⟩

def protocol (h : D.Valid r) : Protocol where
  R := D.R
  t := r.t
  v _ := D.term r
  p _ := r.price (D.P-D.F)
  e := 1-D.q
  q := Mask.weight D.q D.odds r.t
  σ := Mask.suffix D.odds r.t
  P := D.P
  F := D.F
  c := ceiling h
  upper _ _ _ := h.upper
  lower _ _ _ := h.lower
  positive := sub_pos.mpr h.cap
  mass := Mask.mass _ _ _ h.norm
  nonnegative _ _ := by
    have := h.ho
    have := h.hq
    have := h.norm
    unfold Mask.weight
    positivity
  last := by simp [Mask.suffix]
  prices i hi _ := quote h i hi
  cap _ _ := by
    refine ⟨le_rfl,?_,h.low,le_rfl,sub_nonneg.mpr h.high,le_rfl⟩
    simp only [ceiling,Raw.price]
    linarith only [show 0 ≤ r.A/(S:ℝ) by positivity]

theorem priced {n m : ℕ} (size : m ≤ D.R.p.k+D.R.excess)
    (fee : (m:ℝ)/S*((r.fee:ℝ)*r.t/M) ≤
      n*bits (1-D.q) - (D.P*D.R.p.k+7)*(r.t-1:ℕ) - 280 -
      160*m*r.t.choose 2*(1/2^48)) :
    Priced r (protocol h) n D.R.p.k m := by
  refine ⟨rfl,size,rfl,fun _ _ => ⟨_,h.low,rfl⟩,fee.trans (sub_le_sub_left ?_ _)⟩
  have le : (ceiling h).rate ≤ 160 := by
    have sp : 0 < (S:ℝ) := by norm_num [S]
    have bound : ((r.A:ℝ)+r.β+r.C)/S ≤ 160 := (div_le_iff₀ sp).mpr (by exact_mod_cast h.rate)
    simp only [ceiling,Cap.rate]
    rw [add_div,add_div] at bound
    linarith only [bound]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by norm_num)

end Design
end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.Design.priced

import RadiusPairOdds

namespace RadiusHistory.AuxDebit.PairCheck
open RadiusShorten
noncomputable section

structure Batch where
  p : Params
  n : ℕ
  gap : ℕ
  tilt : ℕ
  rank : ℕ
  factor : ℕ

namespace Batch
variable (B : Batch)

def m := B.p.k+B.gap

def Checks : Prop :=
  0 < B.p.k ∧ B.p.k ≤ 2^64 ∧ 1+2*B.p.rows.length ≤ 64 ∧ B.tilt ≤ U ∧
  B.rank+B.factor ≤ 64*U ∧
  B.p.check (2^64) B.p.k (15*U+49*B.tilt) = true ∧
  B.p.check (2^64) (B.p.k+B.p.k) B.factor = true ∧
  B.p.check (Nat.shiftLeft B.p.k 64) (2^64) B.rank = true

instance : Decidable B.Checks := by unfold Checks; infer_instance

def rates (h : B.Checks) : Rates :=
  ⟨B.p,h.2.2.1,B.p.k,B.tilt,B.gap,h.1,h.2.1⟩
end Batch

structure Ticket where
  r : Raw
  u : ℕ
  v : ℕ
  d : ℕ
  a : ℕ
  void : ℕ
  pair : ℕ
  odds : ℕ
  inv : ℕ
  path : RadiusShorten.Route

namespace Ticket
variable (B : Batch) (w : Ticket)

def design (h : B.Checks) : Design :=
  ⟨B.rates h,w.d,w.a,w.u/(↑(w.u+w.v:ℕ):ℝ),-biasedLog B.rank,scaledLog B.factor⟩

def feeOK : Prop :=
  (B.m:ℤ)*w.r.fee*w.r.t*2^48 ≤ (M:ℤ)*
    (((B.n:ℤ)*((w.void:ℤ)-64*U) - ((64*(U:ℤ)-B.rank)*B.p.k+7*U)*(w.r.t-1:ℕ) -
      280*U)*2^48 - 160*U*B.m*w.r.t.choose 2)

def Checks : Prop :=
  0 < w.u ∧ 0 < w.v ∧ 0 < w.d ∧ 0 < w.a ∧ 2 ≤ w.r.t ∧
  0 < Mask.z w.d w.a w.r.t ∧
  64*U ≤ B.rank+B.factor+w.r.C ∧
  w.r.A+64*U ≤ B.factor+w.pair ∧
  w.r.C+w.r.β+B.rank ≤ w.odds ∧
  w.r.A+w.r.β+w.r.C ≤ 160*S ∧
  B.p.check (Nat.shiftLeft w.v 64) (w.u+w.v) w.void = true ∧
  B.p.check (Nat.shiftLeft (Mask.numerator w.u w.d w.a w.r.t) 64)
    (w.v*Mask.z w.d w.a w.r.t) w.pair = true ∧
  B.p.check (Nat.shiftLeft w.a 64) w.d w.odds = true ∧
  B.p.check (Nat.shiftLeft w.d 64) w.a w.inv = true ∧
  B.gap ≤ w.path.stop ∧ routeOK B.p B.tilt w.inv 0 w.r.β w.path = true ∧
  w.feeOK B

instance : Decidable (w.Checks B) := by unfold Checks feeOK; infer_instance

theorem slots (sound : Sound B.p) (h : B.Checks) (ok : w.Checks B) :
    ((w.design B h).term w.r).upper (B.rates h) ∧
    ((w.design B h).term w.r).lower (B.rates h) := by
  obtain ⟨_,_,hd,ha,_,_,_,_,_,_,_,_,_,inv,stop,route,_⟩ := ok
  have rank := sound _ _ _ h.2.2.2.2.2.1
  refine ⟨certified_upper h.2.2.1 h.1 rank,
    certified_lower h.2.2.1 h.2.2.2.1 ha hd h.1 rank ?_⟩
  intro x hx
  have p : RadiusShorten.Priced (biased w.d w.a) w.inv := sound _ _ _ inv
  apply unbias h.2.2.2.1
  apply route_sound sound h.2.2.2.1 _ ha p w.path route x (hx.trans stop)
  change 0 < w.d <<< 64
  rw [Nat.shiftLeft_eq]
  exact Nat.mul_pos hd (Nat.two_pow_pos _)

end Ticket
end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.Ticket.slots

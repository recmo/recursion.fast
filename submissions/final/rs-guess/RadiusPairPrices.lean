import RadiusPairReward

namespace RadiusHistory.AuxDebit
open Finset
noncomputable section

namespace Trial
variable (q : Trial) (a δ e s d : ℝ) (S c b : ℕ)

def pairCash :=
  q.fee-q.J*δ + if q.t = c then 0 else
    q.J*(((q.t:ℝ)-c-(Crossing.ticks S c b:ℝ)/S)*a-((q.t:ℝ)-c)*d)

def bonus := if q.t = c then 0 else q.J*((Crossing.ticks S c b:ℝ)/S)

def lateHit := q.J*((q.t:ℝ)-b)*q.r

theorem pair_identity {V : ℝ} (g : Blocks V) (h : ℕ → ℝ) (pair : ℕ → ℝ)
    (lt : c < b) (ok : q.Valid c b)
    (ec : g.early.c = e) (es : g.early.s = s)
    (lc : g.late.c = d) (ls : g.late.s = q.r) (zero : g.zero = d) :
    q.fee + q.R*pair q.t + q.V*tailSum h q.t +
      q.J*(Crossing.estimate h a S c b q.t + g.gain h c b q.t - δ) =
    q.pairCash a δ d S c b - q.J*(c*e) + (q.bonus S c b + q.J*(c*s))*h c -
      q.lateHit b * h b + q.J*(1-s)*tailSum h c - q.J*q.r*tailSum h b +
      (q.R*pair q.t + q.rate*tailSum h q.t) := by
  rcases ok.1 with hq|hq
  · have off := ok.2.2.2.2.2.2 (by omega)
    simp only [Crossing.estimate,Blocks.gain,pairCash,bonus,lateHit,rate,hq,le_refl,
      min_self,ite_true,ec,es,off]
    ring
  · have ne : q.t ≠ c := by omega
    have le : c ≤ q.t := by omega
    simp only [Crossing.estimate,Blocks.gain,pairCash,bonus,lateHit,rate,ne,
      ite_eq_right (show ¬ q.t ≤ c by omega),min_eq_right le,ite_false,ec,es,lc,ls,zero]
    ring
end Trial

variable {ι : Type} (I : Finset ι) (q : ι → Trial) (a δ e s d : ℝ) (S c b : ℕ)

def pairColumns (H B Dc Db : ℝ) (pair mark : ℕ → ℝ) :=
  let J := ∑ i ∈ I, (q i).J
  (∑ i ∈ I, (q i).pairCash a δ d S c b) - J*(c*e) +
    ((∑ i ∈ I, (q i).bonus S c b) + J*(c*s))*H -
    (∑ i ∈ I, (q i).lateHit b)*B + J*(1-s)*Dc -
    (∑ i ∈ I, (q i).J*(q i).r)*Db +
    ∑ i ∈ I, ((q i).R*pair (q i).t + (q i).rate*mark (q i).t)

theorem pair_collected {V : ℝ} (g : ι → Blocks V) (h : ℕ → ℝ) (pair : ℕ → ℝ)
    (lt : c < b) (ok : ∀ i ∈ I, (q i).Valid c b)
    (ec : ∀ i ∈ I, (g i).early.c = e) (es : ∀ i ∈ I, (g i).early.s = s)
    (lc : ∀ i ∈ I, (g i).late.c = d) (ls : ∀ i ∈ I, (g i).late.s = (q i).r)
    (zero : ∀ i ∈ I, (g i).zero = d) :
    (∑ i ∈ I, ((q i).fee + (q i).R*pair (q i).t + (q i).V*tailSum h (q i).t +
      (q i).J*(Crossing.estimate h a S c b (q i).t + (g i).gain h c b (q i).t - δ))) =
    pairColumns I q a δ e s d S c b (h c) (h b) (tailSum h c) (tailSum h b) pair (tailSum h) := by
  unfold pairColumns
  simp only [sum_mul,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => (q i).pair_identity a δ e s d S c b (g i) h pair lt
    (ok i hi) (ec i hi) (es i hi) (lc i hi) (ls i hi) (zero i hi)

end
end RadiusHistory.AuxDebit
#print axioms RadiusHistory.AuxDebit.pair_collected

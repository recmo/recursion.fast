import RadiusPairSite

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

def Offer.agrees (o : Offer) (q : Trial) : Prop :=
  q.t = o.t ∧ q.R = ↑(o.r*S:ℕ) ∧ q.V = ↑(o.v*S:ℕ) ∧ q.J = ↑(o.j*S:ℕ)

theorem totals (tab l h b low : ℕ) (os : List Offer) :
    let a := total tab l h b low os
    (a.marks:ℝ) = (os.map fun o => (extra tab l h b low o:ℝ)).sum ∧
    (a.hit:ℝ) = (os.map fun o => (↑(o.t-b:ℕ):ℝ)*extra tab l h b low o).sum := by
  induction os with
  | nil => simp [total]
  | cons o os ih =>
    let a := total tab l h b low os
    let s := extra tab l h b low o
    simp only [List.map_cons,List.sum_cons,← ih.1,← ih.2]
    change (↑(a.marks+s:ℕ):ℝ) = ↑s+a.marks ∧
      (↑(a.hit+(o.t-b)*s:ℕ):ℝ) = (↑(o.t-b:ℕ):ℝ)*s+a.hit
    simp only [Nat.cast_add,Nat.cast_mul]
    constructor <;> ring

variable {V : ℝ} (T : Floor.Table V) (w : Row) (l h : ℕ)

def low (w : Row) (l : ℕ) := M^3-(point w.b l).highDef

theorem single (o : Offer) (q : Trial) (x : ℝ)
    (lh : l ≤ h) (hm : h ≤ M) (hb : 2 ≤ w.b)
    (ht : 2 ≤ o.t) (ok : o.agrees q) :
    let e := extra T.word l h w.b (low w l) o
    let z := prices T w l h q
    (e:ℝ) = z.J*z.r ∧ (↑(o.t-w.b:ℕ):ℝ)*e = z.lateHit w.b ∧
    revenue T.word l h w.b (low w l) x o =
      z.R*pairs (z.t-1) x + z.rate*marks (z.t-1) x := by
  obtain ⟨len,r,v,j⟩ := ok
  have eq := extra_eq T o lh hm hb ht
  simp only [low,prices,Trial.lateHit,Trial.rate,revenue,len,r,v,j,eq,Nat.cast_add,
    Nat.cast_mul]
  refine ⟨trivial,?_,trivial⟩
  rcases le_total w.b o.t with le|le
  · rw [Nat.cast_sub le]
    ring
  · have off : (T.secant 0 (back w.b o.t l h)).s = 0 := by
      simp [back,not_lt.mpr le,Floor.Table.secant,line,slope,slopeWord]
    simp [off]

variable {β : Type} (I : Finset β) (o : β → Offer) (q : β → Trial)

structure Matches (v : Cell.Dual) (ρ a δ d : ℝ) : Prop where
  order : 2 ≤ w.c ∧ 2 ≤ w.b
  entries : ∀ i ∈ I, 2 ≤ (o i).t ∧ (o i).agrees (q i)
  catalog : ∀ f : Offer → ℝ, (w.offers.map f).sum = ∑ i ∈ I, f (o i)
  pay : w.pay*(S:ℝ) = ∑ i ∈ I, (q i).J
  early : (w.early:ℝ) = v.h + ∑ i ∈ I, (q i).bonus S w.c w.b
  late : (w.late:ℝ) = v.l
  support : (w.support:ℝ) ≤ (M:ℝ)^4*v.p*ρ
  slope : (w.y:ℝ) = v.y
  constant : (w.p:ℝ) = v.p
  cash : ((w.cash:ℝ)-w.debt)/M ≤
    (∑ i ∈ I, (q i).pairCash a δ d S w.c w.b) + (v.l-v.y-v.h)*a

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.single

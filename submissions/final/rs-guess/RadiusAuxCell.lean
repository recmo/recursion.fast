import RadiusAuxCheck
import RadiusAuxCover

namespace RadiusHistory.AuxDebit.Floor
open Finset
noncomputable section

def code (word i j : ℕ) :=
  let a := min i (min j 1024)
  let b := min j 1024
  let r := slopeWord (a*unit) (b*unit) (entry word a) (entry word b)
  (S*entry word a+r*(a*unit), r)

def startCode (word c l h : ℕ) :=
  if l = 0 then (S*entry word 0,0) else code word (first c l h) (last c l h)

def priceAt (word b l h : ℕ) (o : Offer) :=
  {o with r := if l = 0 ∨ o.t ≤ b then 0 else (code word 0 (late b o.t l h)).2}

namespace Table
variable {V : ℝ} (T : Table V)

theorem code_ok (i j : ℕ) :
    Floor.intercept (code T.word i j).1 = (T.secant i j).c ∧
    slopeReal (code T.word i j).2 = (T.secant i j).s := by
  constructor
  · have hs := sp
    have hm := mp
    simp only [code,secant,line,Floor.intercept,Nat.cast_add,Nat.cast_mul]
    unfold S M slope
    norm_num
    ring
  · simp [code,secant,line,slopeReal,slope,S]

theorem start_ok (c l h : ℕ) :
    Floor.intercept (startCode T.word c l h).1 = (T.early c l h).c ∧
    slopeReal (startCode T.word c l h).2 = (T.early c l h).s := by
  unfold early startCode
  split
  · simp [flat,zero,x,Floor.intercept,slopeReal,S,M]
    ring
  · exact T.code_ok _ _

theorem price_ok (o : Offer) (b l h : ℕ) :
    (priceAt T.word b l h o).real = {o.real with r := (T.later b o.t l h).s} := by
  unfold priceAt later
  split
  · simp [Offer.real,flat]
  · have e := (T.code_ok 0 (late b o.t l h)).2
    unfold slopeReal at e
    simp only [Offer.real,e]

end Table

variable {ι : Type} (I : Finset ι) (q : ι → Offer) (v : Prices)
    (k m n c b δ l h : ℕ)

def checkCell (word : ℕ) :=
  let line := startCode word c l h
  check I (fun i => priceAt word b l h (q i)) v k m n c b δ (entry word 0) line.1 line.2 l h

theorem valid_cell {α κ : Type} [Fintype α] [Fintype κ] (P : Maximum α κ)
    (T : Table (P.polynomial.law.eta/4)) (hm : 0 < m) (hn : 0 < n)
    (lh : l < h) (top : h ≤ M) (bracket : c < b ∨ I = ∅)
    (hc : c ≤ 32768) (hb : b ≤ 32768)
    (metadata : ∀ i ∈ I, (q i).t ≤ 32768 ∧ ((q i).t = c ∨ b ≤ (q i).t))
    (ok : checkCell I q v k m n c b δ l h T.word = true) :
    RadiusAuxCover.ValidCell P v.real (m/(n:ℝ)) (k/(m:ℝ)) c b I
      (fun i => (q i).real) (x δ) T.zero l h := by
  apply RadiusAuxCover.of_scores _ _ _ _ _ _ _ _ _ T lh top bracket hc hb
  · intro i hi
    exact ⟨(metadata i hi).1,(metadata i hi).2,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have good := check_sound I (fun i => priceAt T.word b l h (q i)) v k m n c b δ
    (entry T.word 0) (startCode T.word c l h).1 (startCode T.word c l h).2 l h hm hn lh ok
  simp only [T.price_ok,(T.start_ok c l h).1,(T.start_ok c l h).2] at good
  exact good

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.valid_cell

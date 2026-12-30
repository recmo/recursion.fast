import RadiusPairWinner
import RadiusPairPrices

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

def prices {V : ℝ} (T : Floor.Table V) (w : Row) (l h : ℕ) (q : Trial) :=
  {q with r := (T.secant 0 (back w.b q.t l h)).s}

theorem valid_prices {V : ℝ} (T : Floor.Table V) (w : Row) (l h : ℕ) (q : Trial)
    (side : q.t = w.c ∨ w.b ≤ q.t) (nn : 0 ≤ q.R ∧ 0 ≤ q.V ∧ 0 ≤ q.J) :
    (prices T w l h q).Valid w.c w.b := by
  refine ⟨side,nn.1,nn.2.1,nn.2.2,(T.secant _ _).slope,T.cap_s _ _,?_⟩
  intro le
  change q.t ≤ w.b at le
  simp [prices,back,not_lt.mpr le,Floor.Table.secant,line,slope,slopeWord]

def columnsAt {V : ℝ} {β : Type} (T : Floor.Table V) (w : Row) (l h : ℕ)
    (I : Finset β) (q : β → Trial) (a δ x : ℝ) :=
  let line := T.secant (first w.c l h) (last w.c h)
  pairColumns I (fun i => prices T w l h (q i)) a δ line.c line.s T.zero S w.c w.b
    (hit (w.c-1) x) (hit (w.b-1) x) (marks (w.c-1) x) (marks (w.b-1) x)
    (fun t => pairs (t-1) x) (fun t => marks (t-1) x)

variable {α ι β : Type} [Fintype α] [Fintype ι]
    (P : Maximum α ι) (w : Row) (T : Floor.Table (P.polynomial.law.eta/4))
    (A : Allocation P w T.word) (a δ : ℝ) (I : Finset β) (q : β → Trial)

theorem expand (j : ι) (hj : 0 < P.polynomial.law.y j)
    (pc : 2 ≤ w.c) (bracket : w.c < w.b ∨ I = ∅)
    (dataOK : ∀ i ∈ I, ((q i).t = w.c ∨ w.b ≤ (q i).t) ∧
        0 ≤ (q i).R ∧ 0 ≤ (q i).V ∧ 0 ≤ (q i).J) :
    (∑ i ∈ I, sitePay P w T A a δ (q i) j) =
      columnsAt T w (A.l j) (A.h j) I q a δ (P.polynomial.law.y j) := by
  rcases bracket with lt|rfl
  · let L := P.polynomial.law
    let l := A.l j
    let h := A.h j
    let line := T.secant (first w.c l h) (last w.c h)
    let r := fun i => prices T w l h (q i)
    let g := fun i => blocks T w.c w.b (q i).t l h
    have H (n : ℕ) : hit (n-1) (L.y j) = L.tail n 2 j := (tail_all L j n).symm
    have D (n : ℕ) (hn : 0 < n) :
        marks (n-1) (L.y j) = tailSum (fun i => L.tail i 2 j) n := by
      rw [marks_eq,Nat.sub_add_cancel hn]
    have ok (i) (hi : i ∈ I) : (r i).Valid w.c w.b :=
      valid_prices T w l h _ (dataOK i hi).1 (dataOK i hi).2
    refine (pair_collected I r a δ line.c line.s T.zero S w.c w.b g
      (fun i => L.tail i 2 j) (fun i => L.tail i 2 j/L.y j) lt ok
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => T.intercept _)
      (fun _ _ => rfl) (fun _ _ => rfl)).trans ?_
    unfold columnsAt
    dsimp only
    rw [H,H,D _ (by omega),D _ (by omega)]
    unfold pairColumns
    dsimp only
    refine congrArg₂ (· + ·) rfl ?_
    apply sum_congr rfl
    intro i hi
    have ht : 0 < (q i).t := by
      have side := (dataOK i hi).1
      omega
    rw [pair_eq _ _ hj,H,D (prices T w (A.l j) (A.h j) (q i)).t ht]
  · simp [columnsAt,pairColumns]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.expand

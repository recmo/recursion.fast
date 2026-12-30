import RadiusPairMatching

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

variable {V : ℝ} (T : Floor.Table V) (w : Row) (l h : ℕ)
    {β : Type} (I : Finset β) (o : β → Offer) (q : β → Trial)
    (v : Cell.Dual) (ρ a δ x : ℝ)

theorem compare_income (lh : l ≤ h) (hm : h ≤ M) (px : 0 < x)
    (ok : Matches w I o q v ρ a δ T.zero) :
    w.income T.word l h x ≤ Cell.atSite v ρ a w.c w.b x +
      columnsAt T w l h I q a δ x := by
  let i := first w.c l h
  let j := last w.c h
  let s := rate T.word i j
  let e := S*entry T.word i+s*i*step
  let B := total T.word l h w.b (low w l) w.offers
  let z := fun k => prices T w l h (q k)
  have one k hk := single T w l h (o k) (q k) x lh hm ok.order.2
    (ok.entries k hk).1 (ok.entries k hk).2
  have t := totals T.word l h w.b (low w l) w.offers
  have marksEq : (B.marks:ℝ) = ∑ k ∈ I, (z k).J*(z k).r :=
    t.1.trans ((ok.catalog _).trans (sum_congr rfl fun k hk => (one k hk).1))
  have hitEq : (B.hit:ℝ) = ∑ k ∈ I, (z k).lateHit w.b :=
    t.2.trans ((ok.catalog _).trans (sum_congr rfl fun k hk => (one k hk).2.1))
  have revEq : (w.offers.map (revenue T.word l h w.b (low w l) x)).sum =
      ∑ k ∈ I, ((z k).R*pairs ((z k).t-1) x + (z k).rate*marks ((z k).t-1) x) :=
    (ok.catalog _).trans (sum_congr rfl fun k hk => (one k hk).2.2)
  have ord := early_order lh hm ok.order.1
  have sec := secant_eq T ord.1 ord.2
  have pm := pos
  have sp : 0 < (S:ℝ) := by norm_num [S]
  have sup : (w.support:ℝ)/((M:ℝ)^4*x) ≤ v.p*(ρ/x) := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact ok.support.trans_eq (by field_simp)
  have pay : w.pay*(S:ℝ) = ∑ k ∈ I, (z k).J := ok.pay
  have early : (w.early:ℝ) = v.h + ∑ k ∈ I, (z k).bonus S w.c w.b := ok.early
  have cash : ((w.cash:ℝ)-w.debt)/M ≤
      (∑ k ∈ I, (z k).pairCash a δ T.zero S w.c w.b) + (v.l-v.y-v.h)*a := ok.cash
  change (w.support:ℝ)/((M:ℝ)^4*x) +
    ((w.cash:ℝ)-↑(w.debt+w.pay*w.c*e+w.p*M:ℕ))/M + w.y*x +
    (w.offers.map (revenue T.word l h w.b (low w l) x)).sum +
    ↑(w.pay*(S-s):ℕ)*marks (w.c-1) x - B.marks*marks (w.b-1) x +
    ↑(w.early+w.pay*w.c*s:ℕ)*hit (w.c-1) x - ↑(w.late+B.hit:ℕ)*hit (w.b-1) x ≤ _
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show s ≤ S from min_le_left _ _),
    revEq,marksEq,hitEq,early,ok.late,ok.slope,ok.constant,Cell.atSite,columnsAt,
    pairColumns,sec.1,sec.2]
  unfold z at pay cash ⊢
  rw [← pay]
  unfold e s i j
  norm_num [S,M] at sup cash ⊢
  linarith only [sup,cash]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.compare_income

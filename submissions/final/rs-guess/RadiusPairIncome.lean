import RadiusPairRow

namespace RadiusHistory.AuxDebit.PairCheck
noncomputable section

def revenue (tab l h b low : ℕ) (x : ℝ) (o : Offer) :=
  (↑(o.r*S:ℕ):ℝ)*pairs (o.t-1) x +
    (↑(o.v*S+extra tab l h b low o:ℕ):ℝ)*marks (o.t-1) x

theorem revenues (tab l h b low : ℕ) (x : ℝ) (px : 0 < x) (os : List Offer) :
    (os.map (payment tab l h b low x)).sum =
      (M:ℝ)^3*x*(os.map (revenue tab l h b low x)).sum := by
  induction os with
  | nil => simp
  | cons o os ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,payment,revenue]
    have eq := Cell.scaled_pairs (o.t-1) px
    rw [← eq,Cell.scaled,Cell.scaled]
    ring

def Row.income (w : Row) (tab l h : ℕ) (x : ℝ) :=
  let a := column l h w.c false
  let b := column l h w.b true
  let i := (M^3-a.l.highDef-a.h.prior)/grid
  let j := index (M^3-a.h.lowDef)
  let s := rate tab i j
  let e := S*entry tab i+s*i*step
  let low := M^3-b.l.highDef
  let sums := total tab l h w.b low w.offers
  let debt := w.debt+w.pay*w.c*e+w.p*M
  (w.support:ℝ)/((M:ℝ)^4*x) + ((w.cash:ℝ)-debt)/M + w.y*x +
    (w.offers.map (revenue tab l h w.b low x)).sum +
    ↑(w.pay*(S-s):ℕ)*marks (w.c-1) x - sums.marks*marks (w.b-1) x +
    ↑(w.early+w.pay*w.c*s:ℕ)*hit (w.c-1) x - ↑(w.late+sums.hit:ℕ)*hit (w.b-1) x

theorem undo (w : Row) (tab l h : ℕ) (x : ℝ) (px : 0 < x) :
    w.law tab l h x = (M:ℝ)^4*x*w.income tab l h x := by
  have pm := pos
  simp only [Row.law,score,base,Cell.scaled,revenues _ _ _ _ _ _ px,Row.income]
  field_simp
  ring

theorem site_income {w : Row} {tab : ℕ} (ok : w.Passes tab)
    (x : ℝ) (px : 0 < x) (cap : x ≤ 1) :
    ∃ l h : ℕ, l < h ∧ h ≤ M ∧ coord l ≤ x ∧ x ≤ coord h ∧ 0 < w.income tab l h x := by
  obtain ⟨l,h,lh,hm,lo,hi,positive⟩ := ok x px.le cap
  rw [undo w tab l h x px] at positive
  exact ⟨l,h,lh,hm,lo,hi,pos_of_mul_pos_right positive (by positivity)⟩

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.site_income

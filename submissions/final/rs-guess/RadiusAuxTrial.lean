import RadiusAuxHistory

namespace RadiusHistory.AuxDebit
open Finset RadiusChord
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem averaged {w : ι → ℝ} (mass : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    {V z : ℝ} (hv : 0 < V) (x d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (test : ∀ i, V ≤ 4*d i*(x i+d i)) (hx : avg w x ≤ z) :
    V ≤ 4*avg w d*(z+avg w d) := by
  have positive (i) : 0 < 2*d i := by
    have hh := hd i
    have h := test i
    rcases hh.eq_or_lt with he|he
    · rw [← he] at h
      linarith
    · linarith
  have h := product mass pos (fun i => 2*d i) (fun i => 2*(x i+d i)) positive hv
    (by intro i; nlinarith only [test i])
  rw [Law.avg_mul,Law.avg_mul] at h
  have add : avg w (fun i => x i+d i) = avg w x + avg w d := by
    simp only [avg,mul_add,sum_add_distrib]
  rw [add] at h
  have nn : 0 ≤ avg w d := sum_nonneg fun i _ => mul_nonneg (pos i) (hd i)
  nlinarith only [h,mul_le_mul_of_nonneg_left hx nn]

def reward (P : Maximum α ι) (a : ℝ) (i : ℕ) :=
  P.polynomial.law.draws i (Law.threshold 2)
    (fun f => avg P.w (fun u => min (P.fraction f u) a))

theorem slot (P : Maximum α ι) (a r : ℝ) (i : ℕ)
    (hr : 0 ≤ r) (price : 1 ≤ 16*r^2*(P.polynomial.law.eta/4))
    (x d : ι → ℝ) (hd : ∀ j, 0 ≤ d j)
    (test : ∀ j, P.polynomial.law.eta/4 ≤ 4*d j*(x j+d j))
    (hx : avg P.p x ≤ |avg P.p (P.polynomial.law.tail i 2)-a|) :
    let L := P.polynomial.law
    min (avg P.p (L.tail i 2)) a - avg P.p d - r*(L.eta*L.reserve (L.tail i 2))
      ≤ reward P a i := by
  let L := P.polynomial.law
  let μ := avg P.p (L.tail i 2)
  let e := L.eta*L.reserve (L.tail i 2)
  let b := |μ-a|+2*avg P.p d+2*r*e
  have he : 0 < L.eta := div_pos (by exact_mod_cast P.hB) (by exact_mod_cast P.hA)
  have hv : 0 < L.eta/4 := by positivity
  have nn : 0 ≤ avg P.p d := sum_nonneg fun j _ => mul_nonneg (P.ppos j) (hd j)
  have en : 0 ≤ e := mul_nonneg he.le (reserve_pos P i)
  have test' := averaged P.pmass P.ppos hv x d hd test hx
  have sq : (μ-a)^2+L.eta/4+e ≤ b^2 := by
    simpa only [sq_abs] using charge (abs_nonneg (μ-a)) nn hr en price test'
  have hb : 0 < b := by
    have hn : 0 ≤ b := by unfold b; positivity
    nlinarith only [hn,hv,en,sq,sq_nonneg (μ-a)]
  have history := clip_history L (quad a (L.eta/4) b)
    (fun f => avg P.w (fun u => min (P.fraction f u) a))
    (show 0 ≤ 1/(4*b) by positivity) (conditional P a b hb) i 2
  apply le_trans _ history
  change min μ a - avg P.p d - r*e ≤
    (quad a (L.eta/4) b).eval μ - 1/(4*b)*L.eta*L.reserve (L.tail i 2)
  rw [formula _ _ _ _ hb]
  have eq : min μ a - avg P.p d - r*e = (μ+a-b)/2 := by
    unfold b
    rcases le_total μ a with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [eq]
  dsimp only [e] at sq
  field_simp
  linarith only [sq]

/-- A single debit δ pays for history variance over the entire trial. -/
theorem trial (P : Maximum α ι) (a δ : ℝ) (t : ℕ)
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2)
    (x d : ℕ → ι → ℝ) (hd : ∀ i ∈ range t, ∀ j, 0 ≤ d i j)
    (test : ∀ i ∈ range t, ∀ j, P.polynomial.law.eta/4 ≤ 4*d i j*(x i j+d i j))
    (hx : ∀ i ∈ range t, avg P.p (x i) ≤ |avg P.p (P.polynomial.law.tail i 2)-a|) :
    (∑ i ∈ range t, (min (avg P.p (P.polynomial.law.tail i 2)) a - avg P.p (d i))) - δ
      ≤ ∑ i ∈ range t, reward P a i := by
  let L := P.polynomial.law
  have he : 0 < L.eta := div_pos (by exact_mod_cast P.hB) (by exact_mod_cast P.hA)
  let r := δ/(2*L.eta)
  have hr : 0 ≤ r := by unfold r; positivity
  have price : 1 ≤ 16*r^2*(L.eta/4) := by
    unfold r
    field_simp
    linarith only [show L.eta ≤ δ^2 from cost]
  have h := sum_le_sum (s := range t) (fun i hi =>
    slot P a r i hr price (x i) (d i) (hd i hi) (test i hi) (hx i hi))
  simp only [sum_sub_distrib,← mul_sum] at h ⊢
  apply le_trans _ h
  apply sub_le_sub_left
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (total P t) he.le) hr).trans
  unfold r
  field_simp
  exact le_rfl

end
end RadiusHistory.AuxDebit

#print axioms RadiusHistory.AuxDebit.trial

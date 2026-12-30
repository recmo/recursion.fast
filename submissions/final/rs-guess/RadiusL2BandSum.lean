import RadiusL2CoverCells

namespace RadiusL2.Numeric
open Finset
noncomputable section

theorem sum_amount {ι : Type} (f : ι → ℤ) (U : Finset ι) :
    amount (∑ i ∈ U, f i) = ∑ i ∈ U, amount (f i) := by
  simp only [amount,Int.cast_sum,Selection.sum_div]

theorem total_list {α : Type} (xs : List α) (f : α → ℤ) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  rw [← List.sum_ofFn,← Function.comp_def (f:=f) (g:=xs.get),← List.map_ofFn,List.ofFn_get]

namespace Sheet
variable {s : Sheet}

def Family (s : Sheet) (T : Fin s.terms.length → Trial) :=
  ∀ i, (s.terms.get i).sound s.N s.l s.h (T i)

theorem terms_ok (ok : s.valid = true) :
    0 < s.N ∧ s.l ≤ s.h ∧ s.h ≤ D ∧
    ∀ e ∈ s.terms, (e.valid = true ∧ e.extra) ∧ (∀ w I, e = .interp w I → 0 < s.l) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨ok.1.1,ok.1.2.1,ok.1.2.2,fun e he => ⟨(ok.2 e he).1,?_⟩⟩
  rintro w I rfl
  exact of_decide_eq_true (ok.2 _ he).2

theorem family (ok : s.valid = true) : ∃ T, s.Family T ∧
    ∀ i, Bounded (T i).payoff (fun a b => Entry.loss a b (s.terms.get i)) := by
  obtain ⟨hn,lh,hh,h⟩ := terms_ok ok
  obtain ⟨T,ht⟩ := Classical.axiomOfChoice (fun i : Fin s.terms.length =>
    Entry.exists_trial hn (lh.trans hh) hh (h _ (List.get_mem s.terms i)).1.1)
  exact ⟨T,fun i => (ht i).1,fun i => (ht i).2 (h _ (List.get_mem s.terms i)).1.2⟩

theorem pointwise {T : Fin s.terms.length → Trial} (ok : s.valid = true) (family : s.Family T)
    {p : Bool} {x y : ℕ} {z : ℝ} (c : Cell x y z) (pos : p = true → s.l ≤ x) :
    amount (s.total p x y) ≤ blend univ (fun i => (T i).payoff) z (side p) +
      adjust s.dual s.fee 2 z (side p) := by
  rw [total,amount_add,total_list,sum_amount]
  apply add_le_add _ (s.charge p c)
  apply sum_le_sum
  intro i _
  apply (family i).2.2.2 p x y z c
  intro w I eq hp
  exact ((terms_ok ok).2.2.2 _ (List.get_mem _ i)).2 w I eq |>.trans_le (pos hp)

theorem chord_level {T : Fin s.terms.length → Trial} (ok : s.valid = true) (family : s.Family T)
    (bounds : ∀ i, Bounded (T i).payoff (fun a b => Entry.loss a b (s.terms.get i)))
    {a b : ℕ} {z : ℝ} (c : Cell a b z) (ab : a < b) (ha : 0 < a) :
    amount (min (s.total false a a) (s.total false b b) - (s.terms.map (Entry.loss a b)).sum) ≤
    blend univ (fun i => (T i).payoff) z 0 + adjust s.dual s.fee 2 z 0 := by
  have P := dp
  have x : 0 < point a := by unfold point; positivity
  have y : point a < point b := (div_lt_div_iff_of_pos_right P).mpr (by exact_mod_cast ab)
  have by1 := (point_valid c.right).2
  let u := (z-point a)/(point b-point a)
  have pu : 0 ≤ u := div_nonneg (sub_nonneg.mpr c.lo) (sub_nonneg.mpr y.le)
  have qu : u ≤ 1 := (div_le_one (sub_pos.mpr y)).mpr (by linarith only [c.hi])
  let r : Fast.Segment := ⟨point a,point b,u,x,y.le,by1,pu,qu⟩
  have eq : r.z = z := by
    change (1-u)*point a+u*point b = z
    have H : u*(point b-point a) = z-point a := div_mul_cancel₀ _ (sub_pos.mpr y).ne'
    linarith
  let F := blend univ (fun i => (T i).payoff)
  let A (w : ℝ) := adjust s.dual s.fee 2 w 0
  have H := sum_le_sum (s:=univ) (fun i _ => bounds i r a b ab.le c.right rfl rfl)
  simp only [Fast.Segment.mix,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_amount] at H
  let L := (s.terms.map (Entry.loss a b)).sum
  rw [← total_list,eq] at H
  change r.mix (r.x*F r.x 0) (r.y*F r.y 0) - z*F z 0 ≤ z*amount L at H
  have adj : r.mix (r.x*A r.x) (r.y*A r.y) = z*A z := by
    have J (v : ℝ) (hv : 0 < v) : v*A v =
        s.dual*(590/2752512-v)-v*s.fee*(2*target/590) := by
      unfold A adjust
      field_simp
      ring
    rw [J _ x,J _ (x.trans y),J _ c.pos,← eq]
    unfold Fast.Segment.z Fast.Segment.mix
    ring
  let m := min (s.total false a a) (s.total false b b)
  have X : amount m ≤ F r.x 0+A r.x := (amount_mono (min_le_left _ _)).trans
    (pointwise (p:=false) ok family ⟨c.left,c.left,le_rfl,le_rfl,x⟩ (by simp))
  have Y : amount m ≤ F r.y 0+A r.y := (amount_mono (min_le_right _ _)).trans
    (pointwise (p:=false) ok family ⟨c.right,c.right,le_rfl,le_rfl,x.trans y⟩ (by simp))
  change amount (m-L) ≤ F z 0+A z
  rw [show amount (m-L) = amount m-amount L by simp [amount,sub_div]]
  apply (mul_le_mul_iff_right₀ c.pos).mp
  have M := congrArg (fun w => w*amount m) eq
  unfold Fast.Segment.z at M
  unfold Fast.Segment.mix at M H adj
  linarith only [H,M,adj,
    mul_le_mul_of_nonneg_left X (mul_nonneg (sub_nonneg.mpr r.hv) r.hx.le),
    mul_le_mul_of_nonneg_left Y (mul_nonneg r.hu (r.hx.le.trans r.xy))]

theorem level {T : Fin s.terms.length → Trial} (ok : s.valid = true) (family : s.Family T)
    (bounds : ∀ i, Bounded (T i).payoff (fun a b => Entry.loss a b (s.terms.get i)))
    {p : Bool} {v : ℤ} {l h : ℕ} (region : s.Covers p v l h)
    (last : h ≤ D) (pos : p = true → s.l ≤ l) {z : ℝ} (hz : 0 < z)
    (zl : point l ≤ z) (zh : z ≤ point h) :
    amount v ≤ blend univ (fun i => (T i).payoff) z (side p) +
      adjust s.dual s.fee 2 z (side p) := by
  obtain ⟨x,y,lx,xy,yh,xz,zy,low⟩ := region.2 z zl zh
  have c : Cell x y z := ⟨xy.le.trans (yh.trans last),yh.trans last,xz,zy,hz⟩
  apply (amount_mono low).trans
  unfold bound
  split
  · exact pointwise ok family c (fun hp => (pos hp).trans lx)
  next h =>
    simp at h
    obtain ⟨rfl,hx⟩ := h
    exact chord_level ok family bounds c xy (by omega)

theorem complete {s : Sheet} (done : s.Done) (lt : s.l < s.h) :
    ∃ (T : Fin s.terms.length → Trial) (B : Band),
      s.Family T ∧ B.l = point s.l ∧ B.h = point s.h ∧ B.cap = 2 ∧ B.fee = s.fee ∧
      B.valid (blend univ (fun i => (T i).payoff)) := by
  obtain ⟨ok,a,b,m,lo,hi⟩ := done
  obtain ⟨T,ht,hb⟩ := family ok
  have hh := (terms_ok ok).2.2.1
  refine ⟨T,s.band a b m,ht,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro y pos hy
    exact level ok ht hb (lo.cells.2 (by omega)) hh (by simp) pos
      (by simpa [point] using pos.le) hy
  intro y l pos h
  have eq : point D = 1 := div_self dp.ne'
  exact level ok ht hb (hi.cells.2 (lt.trans_le hh)) le_rfl (fun _ => le_rfl) pos l
    (by rw [eq]; exact h)

end Sheet
end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.Sheet.complete

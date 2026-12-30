import RadiusGroupPlan

namespace RadiusCollect
open RadiusChord RadiusShorten.Grouped
noncomputable section

/-- Only the bounds vary through the interval. Evaluate the two signs once. -/
structure Cell where
  l : ℝ
  h : ℝ
  v : ℕ → ℝ
  w : ℕ → ℝ
  a : Range → Column
  b : Range → Column

structure Cell.Valid (c : Cell) (p : Plan) (cs : List ℕ) (d : ℝ → Data) (eta : ℝ) : Prop where
  left : 0 < p.endpoint eta cs c.v c.a
  right : 0 < p.endpoint eta cs c.w c.b
  bounds : ∀ t, 0 ≤ t → t ≤ 1 → 0 < mix t c.l c.h →
    let site := d (mix t c.l c.h)
    Inputs site t c.v c.w ∧
      ∀ x ∈ merge p.rows, Covers site t x.key (c.a x.key) (c.b x.key)

def Certified (p : Plan) (cs : List ℕ) (d : ℝ → Data) (eta : ℝ) :=
  (∀ x ∈ merge p.rows, Signs x) ∧
  ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ c : Cell, c.l ≤ y ∧ y ≤ c.h ∧ c.Valid p cs d eta

theorem interpolate_point {l h y : ℝ} (a : l ≤ y) (b : y ≤ h) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ y = mix t l h := by
  rcases (a.trans b).eq_or_lt with e|e
  · exact ⟨0,le_rfl,zero_le_one,by simp [mix,le_antisymm a (b.trans e.ge)]⟩
  have pos := sub_pos.mpr e
  refine ⟨(y-l)/(h-l),div_nonneg (sub_nonneg.mpr a) pos.le,
    (div_le_one pos).mpr (sub_le_sub_right b l),?_⟩
  · unfold mix
    field_simp
    ring

theorem Certified.positive {p : Plan} {cs : List ℕ} {d : ℝ → Data} {eta : ℝ}
    (cert : Certified p cs d eta) (constant : ∀ y, (d y).eta = eta)
    (y : ℝ) (hy : 0 < y) (cap : y ≤ 1) :
    0 < 100*Data.dualValue (cs.zip (d y).inputs) + p.eval (d y) := by
  obtain ⟨c,l,h,valid⟩ := cert.2 y hy cap
  obtain ⟨t,lo,hi,rfl⟩ := interpolate_point l h
  obtain ⟨inputs,cols⟩ := valid.bounds t lo hi hy
  exact p.positive _ cs t _ _ c.a c.b lo hi inputs (fun x hx => ⟨cert.1 x hx,cols x hx⟩)
    (by rw [constant]; exact valid.left) (by rw [constant]; exact valid.right)

end
end RadiusCollect
#print axioms RadiusCollect.Certified.positive

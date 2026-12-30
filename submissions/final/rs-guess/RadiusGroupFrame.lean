import RadiusGroupUniform

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped Finset
noncomputable section

/-- Scalar inequalities required of one end of a packed range. -/
structure Frame (p : Projection) (u : ℕ → ℝ → ℝ) (x : ℝ)
    (f r : ℕ) (L U k : ℝ) : Prop where
  low : p.low ≤ (∑ i : Fin r, u (f+i.val) x) - r*L
  high : (∑ i : Fin r, u (f+i.val) x) + r*U ≤ p.high
  scatter : (r*(u (f+r-1) x + U)-p.low)*(p.high-r*(u f x-L))/r ≤ p.variation
  hist : k*p.high ≤ p.history

variable {l h t L U k : ℝ} {a b : Projection} {u : ℕ → ℝ → ℝ} {f r : ℕ}

theorem Frame.shift {x : ℝ} (p : Frame a u x f r L U k) (pos : 0 < r)
    (order : Monotone (fun i => u i x))
    (est : Estimate (fun i : Fin r => u (f+i.val)) l h t L U) :
    a.Valid (shifted (fun i : Fin r => u (f+i.val)) l h t x) := by
  let v := fun i : Fin r => u (f+i.val) x
  have e : End v (u f x) (u (f+r-1) x) (∑ i, v i) (∑ i, v i) :=
    ⟨fun i => ⟨order (Nat.le_add_right f i.val),order (by omega : f+i.val ≤ f+r-1)⟩,
      le_rfl,le_rfl⟩
  have m := est.move x e
  rw [Fintype.card_fin] at m
  have z : End (shifted (fun i : Fin r => u (f+i.val)) l h t x)
      (u f x-L) (u (f+r-1) x+U) a.low a.high :=
    ⟨m.inside,p.low.trans m.lower,m.upper.trans p.high⟩
  exact z.valid (by simpa) a le_rfl le_rfl (by rw [Fintype.card_fin]; exact p.scatter)

theorem frame_encloses (w : Window l h t) (pos : 0 < r)
    (est : Estimate (fun i : Fin r => u (f+i.val)) l h t L U)
    (left : Frame a u l f r L U k) (right : Frame b u h f r L U k)
    (ml : Monotone (fun i => u i l)) (mh : Monotone (fun i => u i h))
    {eta price : ℝ} (he : 0 ≤ eta) (hk : 0 ≤ k)
    (hist : ∑ i : Fin r, price * spread (u (f+i.val) (mix t l h)) ≤
      k * ∑ i : Fin r, u (f+i.val) (mix t l h)) :
    Encloses a b t eta price (fun i : Fin r => u (f+i.val) (mix t l h)) := by
  have x := left.shift pos ml est
  have y := right.shift pos mh est
  apply project w (fun i : Fin r => u (f+i.val)) a b x y he
  apply le_trans _ (blend_mono w.lo w.hi left.hist right.hist)
  apply history_mix hk hist
  have sum := blend_mono w.lo w.hi x.2.1 y.2.1
  apply le_trans _ sum
  simp only [shift_eq (l:=l) (h:=h) (t:=t) (fun i : Fin r => u (f+i.val))]
  simp only [mix,sum_add_distrib,← mul_sum,le_refl]

end
end RadiusCollect
#print axioms RadiusCollect.frame_encloses

import RadiusGroupFrame

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped
noncomputable section

def RowOK (l h x : ℝ) (j r : ℕ) (a : Column) :=
  let f := j+1
  let e := err2 l h f (f+r-1)
  let g := 3 * err3 l h f (f+r-1)
  Frame a.first firstHit x f r 0 e (firstRate l h j) ∧
  Frame a.second nextHit x f r e g (nextRate l h j r) ∧
  a.index ≤ index f r x - g*(r*((r:ℝ)-1)/2)

theorem tail_mono {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) :
    Monotone (fun i => firstHit i x) ∧ Monotone (fun i => nextHit i x) :=
  let d : Data := ⟨x,0,[]⟩
  have ok : Admissible d := ⟨p,q,le_rfl⟩
  ⟨one_mono d ok,two_mono d ok⟩

theorem row_covers {l h t : ℝ} (w : Window l h t) (j r : ℕ) (pos : 0 < r)
    (a b : Column) (left : RowOK l h l j r a) (right : RowOK l h h j r b)
    (d : Data) (eq : d.y = mix t l h) (he : 0 ≤ d.eta) :
    Covers d t ⟨j+1,r⟩ a b := by
  have lo : l ≤ d.y := by
    rw [eq]
    simpa only [Band.same] using blend_mono w.lo w.hi (le_refl l) w.order
  have hi : d.y ≤ h := by
    rw [eq]
    simpa only [Band.same] using blend_mono w.lo w.hi w.order (le_refl h)
  have ok : Admissible d := ⟨w.left.trans lo,hi.trans w.right,he⟩
  have hp := w.left.trans w.order
  have hl := w.order.trans w.right
  have nn := sub_nonneg.mpr hl
  obtain ⟨ml,nl⟩ := tail_mono w.left hl
  obtain ⟨mh,nh⟩ := tail_mono hp w.right
  constructor
  · change Encloses a.first b.first t d.eta (rate d) (fun i : Fin r => firstHit (j+1+i.val) d.y)
    rw [eq]
    refine frame_encloses w pos (first_estimate w _ _) left.1 right.1 ml mh he
      (by unfold firstRate; positivity) ?_
    rw [← eq]
    exact uniform_one d ok lo hi j r
  · change Encloses a.second b.second t d.eta (rate d) (fun i : Fin r => nextHit (j+1+i.val) d.y)
    rw [eq]
    refine frame_encloses w pos (next_estimate w _ _) left.2.1 right.2.1 nl nh he
      (by unfold nextRate; split <;> positivity) ?_
    rw [← eq]
    exact uniform_two d ok lo hi j r
  · rw [eq]
    exact (blend_mono w.lo w.hi left.2.2 right.2.2).trans (index_bound w (j+1) r)

end
end RadiusCollect
#print axioms RadiusCollect.row_covers

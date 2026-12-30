import RadiusGroupAnalytic

namespace RadiusCollect.Telescope
open RadiusBinaryBlocks Finset
noncomputable section

theorem step (y : ℝ) (i : ℕ) :
    (term y (i+1)).miss = (1-y)*(term y i).miss ∧
    (term y (i+1)).mass = (term y i).mass - y*(term y i).one := by
  rw [term_add]
  simp [Pair.mass,Pair.mul,term]
  constructor <;> ring

theorem intervals (y : ℝ) (a r : ℕ) :
    let f := a+1
    let l := term y f
    let h := term y (f+r)
    let s := interval y a r
    y*s.miss = l.miss - h.miss ∧
    y*s.mass = l.miss - h.miss + l.mass - h.mass ∧
    y*index f r y = s.mass - l.mass - ((r:ℝ)-1)*h.mass := by
  dsimp only
  induction r with
  | zero => simp [interval,sumPair,index,Pair.mass]
  | succ r ih =>
    let f := a+1
    have first : (interval y a (r+1)).miss = (interval y a r).miss + (term y (f+r)).miss := by
      simp only [interval,sumPair,sum_range_succ,show a+r+1=f+r by unfold f; omega]
    have mass : (interval y a (r+1)).mass = (interval y a r).mass + (term y (f+r)).mass := by
      simp only [interval,sumPair,Pair.mass,sum_range_succ,show a+r+1=f+r by unfold f; omega]
      ring
    have idx : index f (r+1) y = index f r y + r*(term y (f+r)).one := by
      simp only [index,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,nextHit,
        sub_sub_cancel,term]
    obtain ⟨h₁,h₂⟩ := step y (f+r)
    rw [first,mass,idx,← Nat.add_assoc,h₁,h₂,Nat.cast_succ]
    have h₃ : (term y (f+r)).mass = (term y (f+r)).miss + (term y (f+r)).one := rfl
    refine ⟨?_,?_,?_⟩
    · linarith only [ih.1]
    · linarith only [ih.2.1,congrArg (fun z => y*z) h₃]
    · linarith only [ih.2.2]

theorem weighted (y : ℝ) (a r : ℕ) :
    let l := term y (a+1)
    let h := term y (a+1+r)
    y^2*index (a+1) r y =
      l.miss - h.miss + (1-y)*l.mass - (1+((r:ℝ)-1)*y)*h.mass := by
  obtain ⟨_,m,i⟩ := intervals y a r
  dsimp only
  linarith only [m,congrArg (fun z => y*z) i]

end
end RadiusCollect.Telescope
#print axioms RadiusCollect.Telescope.weighted

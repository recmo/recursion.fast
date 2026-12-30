import RadiusGroupEnvelope

namespace RadiusCollect
open RadiusChord Set
noncomputable section

def residual (u : ℝ → ℝ) (l h t : ℝ) :=
  u (mix t l h) - mix t (u l) (u h)

def err2 (l h : ℝ) (f b : ℕ) := (h-l)^2 * E2 l f b / 4
def err3 (l h : ℝ) (f b : ℕ) := (h-l)^2 * E3 l h f b / 4

structure Window (l h t : ℝ) : Prop where
  left : 0 ≤ l
  order : l ≤ h
  right : h ≤ 1
  lo : 0 ≤ t
  hi : t ≤ 1

variable {l h t : ℝ} {f i b : ℕ}

theorem errors (w : Window l h t) (fi : f ≤ i) (ib : i ≤ b) :
    let a := residual (firstHit i) l h t
    let c := residual (nextHit i) l h t
    let e := err2 l h f b
    let g := err3 l h f b
    (0 ≤ a ∧ a ≤ e) ∧ (-e ≤ c ∧ c ≤ 3*g) ∧ (-3*g ≤ a-c ∧ a-c ≤ 2*e) := by
  have bound (x : ℝ) (hx : x ∈ Icc l h) :=
    envelope w.left hx.1 hx.2 w.right fi ib
  obtain ⟨⟨a,b₀⟩,c,d⟩ := bound l (left_mem_Icc.mpr w.order)
  have p : 0 ≤ E2 l f b := by linarith only [a,b₀]
  have q : 0 ≤ 3*E3 l h f b := by linarith only [c,d]
  have lo := lower_chord (first_twice i) w.order w.lo w.hi (le_refl 0)
    (fun x hx => by linarith only [(bound x hx).1.1])
  have hi := upper_chord (first_twice i) w.order w.lo w.hi p
    (fun x hx => neg_le_neg (bound x hx).1.2)
  have lo' := lower_chord (next_twice i) w.order w.lo w.hi p
    (fun x hx => by linarith only [(bound x hx).1.2,(bound x hx).2.1])
  have hi' := upper_chord (next_twice i) w.order w.lo w.hi q
    (fun x hx => by linarith only [(bound x hx).1.1,(bound x hx).2.2])
  dsimp only [residual,err2,err3]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [lo,hi,lo',hi']

end
end RadiusCollect
#print axioms RadiusCollect.errors

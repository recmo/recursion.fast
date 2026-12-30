import RadiusGroupCertificate

namespace RadiusCollect
open RadiusChord RadiusShorten.Grouped

def Negative (q : Terms) := q.spread ≤ 0 ∧ q.square ≤ 0
def Correct (b : Block) :=
  0 ≤ b.coeffs.diff ∧ Negative b.coeffs.one ∧ Negative b.coeffs.two

theorem curvature (s : Shape) (rows : List Row) (z : ℕ) (shape : ℤ)
    (eta : s.eta ≤ 1000) : 0 ≤ (coefficients s rows z shape).h := by
  have v : 0 ≤ 1000-(s.eta:ℤ) := by omega
  match shape with
  | .ofNat 0 => simp [coefficients,line]
  | .ofNat (_+1) => simp only [coefficients,moment]; positivity
  | .negSucc n =>
    rw [coefficients]
    split
    · simp only [table]; positivity
    · simp [line]

theorem floor_neg {x y : ℤ} (hx : x ≤ 0) (hy : 0 < y) : x/y ≤ 0 := by
  by_contra! h
  exact (not_lt_of_ge ((Int.ediv_mul_le x hy.ne').trans hx)) (mul_pos h hy)

theorem terms_neg (s : Shape) (rows : List Row) (z r : ℕ) (w p b den : ℤ)
    (eta : s.eta ≤ 1000) (hm : 0 < s.m) (hw : 0 ≤ w) (hp : 0 ≤ p) (hd : 0 < den) :
    Negative (terms s rows z r w p b den) := by
  let slot := RadiusSlotWord.unpackSlot z
  have h := curvature s rows slot.center slot.shape eta
  have q := mul_pos hd (coefficients_ok s rows slot.center slot.shape hm).1
  constructor
  · exact floor_neg (neg_nonpos.mpr (mul_nonneg (by positivity) h)) q
  · exact floor_neg (neg_nonpos.mpr (mul_nonneg (by positivity) h)) q

variable {γ : Type} (bid : γ → Bid) (w1 w2 : γ → ℕ)
    (s : Shape) (rows : List Row) (w den : ℤ) (f rank : ℕ)

theorem blocks_ok (eta : s.eta ≤ 1000) (hm : 0 < s.m) (hw : 0 ≤ w) (hd : 0 < den)
    (start : ℕ) (gs : List γ) (c : Limits) (h : valid c s.k f rank (gs.map bid) = true) :
    ∀ x ∈ blocks bid w1 w2 s rows w den f rank start gs, Correct x := by
  induction gs generalizing start with
  | nil => simp [blocks]
  | cons g gs ih =>
    simp only [valid,List.map_cons,prices,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨e,⟨⟨⟨⟨⟨tail,miss⟩,_⟩,_⟩,hp⟩,_⟩⟩ := h
    have ha : 0 ≤ clipPrice rank f := by unfold clipPrice; omega
    rw [blocks]
    rw [List.forall_mem_cons]
    refine ⟨⟨?_,terms_neg s rows _ _ w _ _ den eta hm hw ha hd,
      terms_neg s rows _ _ w _ _ den eta hm hw hp hd⟩,ih _ ?_⟩
    · exact Int.ediv_nonneg (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (Int.natCast_nonneg _)) miss) hd.le
    · simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨e,tail⟩

end RadiusCollect
#print axioms RadiusCollect.blocks_ok

import RadiusGroupProjection

namespace RadiusCollect
open RadiusHistory RadiusChord RadiusShorten.Grouped Finset
noncomputable section

def Inputs (d : Data) (t : ℝ) (v w : ℕ → ℝ) :=
  ∀ i, mix t (v i) (w i) ≤ (d.inputs[i]?).getD 0

def dot (v : ℕ → ℝ) : List RadiusSlotWord.Correction → ℝ
  | [] => 0
  | c::cs => c.coefficient*v c.input + dot v cs

variable {κ : Type} [Fintype κ] {d : Data} {t : ℝ} {v w : ℕ → ℝ}

theorem Inputs.dot_le (h : Inputs d t v w) (cs : List RadiusSlotWord.Correction) :
    mix t (dot v cs/D) (dot w cs/D) ≤ d.dot cs/D := by
  induction cs with
  | nil => simp [dot,Data.dot,mix]
  | cons c cs ih =>
    have step := mul_le_mul_of_nonneg_left (h c.input) (Nat.cast_nonneg c.coefficient)
    have a := div_le_div_of_nonneg_right step (Nat.cast_nonneg D)
    simp only [dot,Data.dot,add_div]
    refine le_trans (le_of_eq ?_) (add_le_add a ih)
    unfold mix
    ring

def Projection.radius (a : Projection) (v : ℕ → ℝ) (word r : ℕ) :=
  let slot := RadiusSlotWord.unpackSlot word
  let z := slot.center/(D:ℝ)
  max 0 (max (a.high/r-z-dot v slot.plus/D) (z-a.low/r-dot v slot.minus/D))

theorem Encloses.arms {a b : Projection} {u : κ → ℝ}
    (bounds : Encloses a b t d.eta (rate d) u) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (inputs : Inputs d t v w) (word : ℕ) :
    (debit d u word)^2 ≤ mix t
      ((a.radius v word (Fintype.card κ))^2) ((b.radius w word (Fintype.card κ))^2) := by
  let slot := RadiusSlotWord.unpackSlot word
  let z := slot.center/(D:ℝ)
  let r := Fintype.card κ
  refine correction_sq ht ht' (le_max_left _ _) (le_max_left _ _) ?_ ?_
  · have side (p : Projection) (x : ℕ → ℝ) :
        p.high/r-z-dot x slot.plus/D ≤ p.radius x word r :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    apply le_trans _ (blend_mono ht ht' (side a v) (side b w))
    have top := div_le_div_of_nonneg_right bounds.high (Nat.cast_nonneg r)
    refine (sub_le_sub (sub_le_sub_right top z) (inputs.dot_le slot.plus)).trans ?_
    unfold mix
    exact le_of_eq (by ring)
  · have side (p : Projection) (x : ℕ → ℝ) :
        z-p.low/r-dot x slot.minus/D ≤ p.radius x word r :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    apply le_trans _ (blend_mono ht ht' (side a v) (side b w))
    have bot := div_le_div_of_nonneg_right bounds.low (Nat.cast_nonneg r)
    refine (sub_le_sub (sub_le_sub_left bot z) (inputs.dot_le slot.minus)).trans ?_
    unfold mix
    exact le_of_eq (by ring)

end
end RadiusCollect
#print axioms RadiusCollect.Encloses.arms

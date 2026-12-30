import RadiusGroupGap
import RadiusGroupExactFields

namespace RadiusCollect
open RadiusHistory.TiltFloor RadiusBinaryBlocks
noncomputable section

def probability (l : ℕ) (two : Bool) : ℕ → Telescope.Ratio
  | 0 => ⟨1,1⟩
  | a+1 => Telescope.single l a two

theorem probability_ok {l : ℕ} (p : l ≤ Y) (two : Bool) (a : ℕ) :
    (probability l two a).Exact (Telescope.take two (term (coord l) a)) := by
  cases a with
  | zero => simp [probability,Telescope.Ratio.Exact,Telescope.take,term,Pair.mass]
  | succ a => exact Telescope.single_exact p a two

def upperMiss (l a : ℕ) := (probability l false a).up

theorem miss_ok {l : ℕ} (p : l ≤ Y) (a : ℕ) :
    (1-coord l)^a ≤ units (upperMiss l a) :=
  (Telescope.Ratio.enclose (probability_ok p false a)).2

theorem one_rate {l h r : ℕ} (fit : l ≤ Y) (a : ℕ)
    (test : upperMiss l a*h ≤ r*Y) : firstRate (coord l) (coord h) a ≤ units r := by
  have pos : 0 ≤ coord h := by unfold coord RadiusHistory.TiltFloor.coord Y; positivity
  apply (mul_le_mul_of_nonneg_left (miss_ok fit a) pos).trans
  have t := Nat.cast_le (α:=ℝ) |>.mpr test
  unfold units decimalScale coord RadiusHistory.TiltFloor.coord Y
  unfold Y at t
  push_cast at t ⊢
  linarith only [t]

theorem two_rate {l h j n r : ℕ} (fit : l ≤ Y) (a : ℕ)
    (idx : a = j-1)
    (test : j+n < 2 ∨ upperMiss l a*h*(Y+((j-1)+1)*h) ≤ r*Y^2) :
    nextRate (coord l) (coord h) j n ≤ units r := by
  unfold nextRate
  split
  · exact div_nonneg (Nat.cast_nonneg _) decimal_pos.le
  · rename_i large
    have pos : 0 ≤ coord h := by unfold coord RadiusHistory.TiltFloor.coord Y; positivity
    have p := miss_ok fit a
    rw [idx] at p test
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p pos) (by positivity)).trans ?_
    have t := Nat.cast_le (α:=ℝ) |>.mpr (test.resolve_left large)
    unfold units decimalScale coord RadiusHistory.TiltFloor.coord Y
    unfold Y at t
    push_cast at t ⊢
    linarith only [t]

theorem error_pos {l h : ℕ} (lh : l ≤ h) (fit : h ≤ Y) (i b : ℕ) :
    0 ≤ err2 (coord l) (coord h) i b ∧ 0 ≤ err3 (coord l) (coord h) i b := by
  have p := RadiusHistory.Band.coord_mono (lh.trans fit)
  have a : 0 ≤ 1-coord l := sub_nonneg.mpr (p.trans (by norm_num [RadiusHistory.TiltFloor.coord,Y]))
  have q : 0 ≤ coord h := by unfold coord RadiusHistory.TiltFloor.coord Y; positivity
  unfold err2 err3 E2 E3 capped pairs
  split <;> constructor <;> positivity

theorem round_ticks {e z : ℕ} {a : ℝ} (h : a ≤ units e) (test : e ≤ z*10000) :
    a ≤ ticks z := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr test
  apply h.trans
  unfold ticks units decimalScale
  push_cast at t ⊢
  linarith only [t]

end
end RadiusCollect
#print axioms RadiusCollect.two_rate

import RadiusPairWeighted
import RadiusPairMargin

namespace RadiusHistory.AuxDebit.PairCheck
open RadiusChord
noncomputable section

/-- Two lower endpoint scores and one signed upper error coefficient. -/
structure Lower (C : Cell) (F : ℝ → ℝ) (a b w : ℝ) : Prop where
  left : a ≤ F C.l
  right : b ≤ F C.h
  error : C.err F ≤ C.u*w

namespace Lower
variable {C : Cell} {F G : ℝ → ℝ} {a b w c d z : ℝ}

theorem add (f : Lower C F a b w) (g : Lower C G c d z) :
    Lower C (fun x => F x + G x) (a+c) (b+d) (w+z) := by
  refine ⟨add_le_add f.left g.left,add_le_add f.right g.right,?_⟩
  have pair := add_le_add f.error g.error
  unfold Cell.err mix at *
  linarith only [pair]

theorem mul (f : Lower C F a b w) (t : ℕ) :
    Lower C (fun x => t * F x) (t*a) (t*b) (t*w) := by
  have nn := (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  refine ⟨mul_le_mul_of_nonneg_left f.left nn,mul_le_mul_of_nonneg_left f.right nn,?_⟩
  have bound := mul_le_mul_of_nonneg_left f.error nn
  unfold Cell.err mix at *
  linarith only [bound]

theorem positive {l r p q pad neg : ℕ}
    (f : Lower C F ((l:ℝ)-p) ((r:ℝ)-q) ((pad:ℝ)-neg))
    (ok : margins (l-p) (r-q) (pad-neg) = true) : 0 < F C.y := by
  have bound := f.error.trans (mul_le_mul_of_nonneg_left (above pad neg) C.weight.1)
  have strict := bound.trans_lt (margins_sound ok C)
  unfold Cell.err mix at strict
  linarith only [strict,mul_le_mul_of_nonneg_left f.left (sub_nonneg.mpr C.high),
    mul_le_mul_of_nonneg_left f.right C.low]

end Lower

theorem hit_points (n z : ℕ) (hz : z ≤ M) :
    let a := point (n+2) z
    (↑(M^3-a.highDef:ℕ):ℝ) ≤ (M:ℝ)^3 * hit (n+1) (coord z) ∧
    (M:ℝ)^3 * hit (n+1) (coord z) ≤ ↑(M^3-a.lowDef:ℕ) := by
  have h := enclose n z hz
  have xh : coord z ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast hz)
  constructor
  · apply clipped (mul_nonneg (by positivity) (nonnegative xh _).1)
    rw [Nat.cast_pow]
    linarith only [h.highDef]
  · apply upper_from
    rw [Nat.cast_pow]
    linarith only [h.lowDef]

variable (C : Cell) (l h : ℕ)

theorem trial_columns (hl : C.l = coord l) (hh : C.h = coord h)
    (lh : l ≤ h) (hm : h ≤ M) (n : ℕ) :
    let a := column l h (n+2) false
    let b := column l h (n+2) true
    Lower C (fun x => (M:ℝ)^3 * hit (n+1) x)
      ↑(M^3-a.l.highDef:ℕ) ↑(M^3-a.h.highDef:ℕ) ((a.hp:ℝ)-a.hn) ∧
    Lower C (fun x => (M:ℝ)^3 * Cell.scaled (marks (n+1)) x)
      a.l.marks a.h.marks ((a.mp:ℝ)-a.mn) ∧
    Lower C (fun x => -((M:ℝ)^3 * Cell.scaled (marks (n+1)) x))
      (-(b.l.upperMarks:ℝ)) (-(b.h.upperMarks:ℝ)) ((b.mp:ℝ)-b.mn) := by
  have co := columns C n l h hl hh lh hm
  have hitBound := mul_le_mul_of_nonneg_left (C.hit_error (n+1)).1
    (show (0:ℝ) ≤ (M:ℝ)^3 by positivity)
  have both := C.prefix_error (n+1) (by omega)
  have p := mul_le_mul_of_nonneg_left both.1 (show (0:ℝ) ≤ (M:ℝ)^3 by positivity)
  have q := mul_le_mul_of_nonneg_left both.2 (show (0:ℝ) ≤ (M:ℝ)^3 by positivity)
  have L := enclose n l (lh.trans hm)
  have H := enclose n h hm
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [hl]; exact (hit_points n l (lh.trans hm)).1
  · rw [hh]; exact (hit_points n h hm).1
  · unfold Cell.err mix at hitBound ⊢
    linarith only [hitBound,mul_le_mul_of_nonneg_left co.1 C.weight.1]
  · rw [hl]; exact L.lowMarks
  · rw [hh]; exact H.lowMarks
  · unfold Cell.err mix at p ⊢
    linarith only [p,mul_le_mul_of_nonneg_left co.2.2.1 C.weight.1]
  · rw [hl]; exact neg_le_neg L.highMarks
  · rw [hh]; exact neg_le_neg H.highMarks
  · unfold Cell.err mix at q ⊢
    linarith only [q,mul_le_mul_of_nonneg_left co.2.2.2 C.weight.1]

theorem hit_weighted (hl : C.l = coord l) (hh : C.h = coord h)
    (lh : l ≤ h) (hm : h ≤ M) (n : ℕ) :
    let a := column l h (n+2) false
    let b := column l h (n+2) true
    let F := fun x => (M:ℝ)^4*Cell.scaled (hit (n+1)) x
    Lower C F ↑(l*(M^3-a.l.highDef):ℕ) ↑(h*(M^3-a.h.highDef):ℕ)
      ((↑(h*(a.hp-a.hn)+(h-l)*a.l.highDef:ℕ):ℝ)-↑(l*(a.hn-a.hp)+(h-l)*a.h.lowDef:ℕ)) ∧
    Lower C (fun x => -F x) (-↑(l*(M^3-b.l.lowDef):ℕ)) (-↑(h*(M^3-b.h.lowDef):ℕ))
      ((↑(h*(b.hp-b.hn)+(h-l)*b.h.highDef:ℕ):ℝ)-↑(l*(b.hn-b.hp)+(h-l)*b.l.lowDef:ℕ)) := by
  have pair := weighted C l h hl hh lh hm n
  have bound (z : ℕ) (hz : z ≤ M) :
      let a := point (n+2) z
      let w := (M:ℝ)^4*Cell.scaled (hit (n+1)) (coord z)
      (↑(z*(M^3-a.highDef):ℕ):ℝ) ≤ w ∧ w ≤ ↑(z*(M^3-a.lowDef):ℕ) := by
    have eq : (M:ℝ)^4*Cell.scaled (hit (n+1)) (coord z) =
        z*((M:ℝ)^3 * hit (n+1) (coord z)) := by
      have ez : (M:ℝ)*coord z = z := mul_div_cancel₀ _ pos.ne'
      unfold Cell.scaled
      linarith only [congrArg (fun y => y*((M:ℝ)^3*hit (n+1) (coord z))) ez]
    dsimp only
    rw [eq,Nat.cast_mul,Nat.cast_mul]
    have h := hit_points n z hz
    exact ⟨mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg z),
      mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg z)⟩
  have left := bound l (lh.trans hm)
  have right := bound h hm
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · rw [hl]; exact left.1
  · rw [hh]; exact right.1
  · unfold Cell.err mix at pair ⊢
    linarith only [pair.1]
  · rw [hl]; exact neg_le_neg left.2
  · rw [hh]; exact neg_le_neg right.2
  · unfold Cell.err mix at pair ⊢
    linarith only [pair.2]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.trial_columns

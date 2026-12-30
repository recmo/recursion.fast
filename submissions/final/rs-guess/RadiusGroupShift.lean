import RadiusGroupSquare
import RadiusEndpointSign

namespace RadiusCollect
open RadiusSlotWord
noncomputable section

/-- The packed correction columns start at the log bands. -/
theorem shifted_dot (v : ℕ → ℤ) (u : ℕ → ℕ)
    (hu : ∀ i, (u i:ℤ) = v (i+2) + K) (cs : List Correction) :
    (RadiusSlotWord.dot cs u : ℤ) = dotInt v cs + K*(weight cs:ℤ) := by
  induction cs with
  | nil => simp [RadiusSlotWord.dot,weight,dotInt]
  | cons c cs ih =>
    change ((↑(c.coefficient*u c.index + RadiusSlotWord.dot cs u)):ℤ) =
      c.coefficient*v c.input + dotInt v cs + K*(↑(c.coefficient+weight cs):ℤ)
    push_cast
    rw [hu,ih,Correction.input]
    ring

theorem remove_guard {x y g : ℕ} {a b : ℤ}
    (hx : (x:ℤ) = g + a) (hy : (y:ℤ) = g + b) :
    ((max (x-g) (y-g) : ℕ) : ℤ) = max 0 (max a b) := by
  omega

/-- Decoding the two nonnegative arms and subtracting the guard yields
exactly the signed residual, clipped at zero. -/
theorem shifted_residual (a : Ticks) (v : ℕ → ℤ) (r word l h : ℕ) (u : ℕ → ℕ)
    (lo : (l:ℤ) = a.bot/r + K)
    (hi : (h:ℤ) = -((-(a.tip:ℤ))/r) + K)
    (hu : ∀ i, (u i:ℤ) = v (i+2) + K)
    (hl : l ≤ 2*K) (hh : h ≤ 2*K) (fit : ∀ i, u i ≤ 2*K) :
    let s := unpackSlot word
    let x := upper (10*s.center) h s.plus u
    let y := lower (10*s.center) l s.minus u
    ((max (x-G) (y-G) : ℕ) : ℤ) = residualInt a v r word := by
  let s := unpackSlot word
  let z := 10*s.center
  have guard : RadiusSlotWord.D*(K+z) ≤ G := by
    have hc := (decoded word).1
    unfold z s RadiusSlotWord.D K G
    omega
  have bounds := arms word l h u hl hh fit
  have xok : RadiusSlotWord.dot s.plus u ≤
      G-RadiusSlotWord.D*(K+z)+K*weight s.plus+RadiusSlotWord.D*h := by
    have b : G/2 ≤ upper z h s.plus u := bounds.1
    unfold upper at b
    unfold G at b ⊢
    omega
  have yok : RadiusSlotWord.D*l+RadiusSlotWord.dot s.minus u ≤
      G+RadiusSlotWord.D*(K+z)+K*weight s.minus := by
    have b : G/2 ≤ lower z l s.minus u := bounds.2.2.1
    unfold lower at b
    unfold G at b ⊢
    omega
  have xeq : (upper z h s.plus u:ℤ) = G +
      ((RadiusSlotWord.D:ℤ)*(-((-(a.tip:ℤ))/r)-10*s.center)-dotInt v s.plus) := by
    rw [upper,Int.natCast_sub xok,Int.natCast_add,Int.natCast_add,Int.natCast_sub guard]
    unfold z
    push_cast
    rw [shifted_dot v u hu,hi]
    ring
  have yeq : (lower z l s.minus u:ℤ) = G +
      ((RadiusSlotWord.D:ℤ)*(10*s.center-a.bot/r)-dotInt v s.minus) := by
    rw [lower,Int.natCast_sub yok]
    unfold z
    push_cast
    rw [shifted_dot v u hu,lo]
    ring
  change ((max (upper z h s.plus u-G) (lower z l s.minus u-G) : ℕ) : ℤ) =
    max 0 (max ((RadiusSlotWord.D:ℤ)*(-((-(a.tip:ℤ))/r)-10*s.center)-dotInt v s.plus)
      ((RadiusSlotWord.D:ℤ)*(10*s.center-a.bot/r)-dotInt v s.minus))
  exact remove_guard xeq yeq

end
end RadiusCollect
#print axioms RadiusCollect.shifted_residual

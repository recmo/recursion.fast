import RadiusChoice

namespace RadiusChord
open RadiusHistory Finset
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem average_quad (L : Law α ι) (q : Quadratic) (pay : (ι → ℝ) → ℝ)
    (bound : ∀ f, (∀ j, f j = 0 ∨ f j = 1) → q.eval (avg L.p f) ≤ pay f)
    (n : ℕ) (f : ι → ℕ → ℝ) (bit : ∀ j k, f j k = 0 ∨ f j k = 1) :
    q.c + q.b*L.draws n f (avg L.p) -
      q.h*L.draws n f (fun g => (avg L.p g)^2) ≤ L.draws n f pay := by
  induction n generalizing f with
  | zero => exact bound _ (fun j => bit j 0)
  | succ n ih =>
    simp only [Law.draws]
    let m := fun a => L.draws n (L.shift f a) (avg L.p)
    let v := fun a => L.draws n (L.shift f a) (fun g => (avg L.p g)^2)
    have h : avg L.w (fun a => q.c + q.b*m a - q.h*v a) ≤
        avg L.w (fun a => L.draws n (L.shift f a) pay) := by
      apply sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (L.pos a).le
      apply ih
      intro j k
      unfold Law.shift
      split <;> apply bit
    rw [Law.avg_sub,Law.avg_mul] at h
    have e : avg L.w (fun a => q.c + q.b*m a) = q.c + q.b*avg L.w m := by
      simpa only [add_comm q.c] using affine L.mass m q.b q.c
    rw [e] at h
    exact h

theorem clip_history (L : Law α ι) (q : Quadratic) (pay : (ι → ℝ) → ℝ)
    (pos : 0 ≤ q.h)
    (bound : ∀ f, (∀ j, f j = 0 ∨ f j = 1) → q.eval (avg L.p f) ≤ pay f)
    (n t : ℕ) :
    let u := L.tail n t
    q.eval (avg L.p u) - q.h * L.eta * L.reserve u ≤
      L.draws n (Law.threshold t) pay := by
  have bit (j : ι) (k : ℕ) : Law.threshold t j k = 0 ∨ Law.threshold t j k = 1 := by
    unfold Law.threshold
    split <;> simp
  have h := L.history n _ bit 0
  have low := average_quad L q pay bound n _ bit
  rw [Law.expected] at low
  simp only [Law.potential,sub_zero] at h
  dsimp only [Law.tail,Quadratic.eval,Q]
  unfold Law.tail
  linarith only [low,mul_le_mul_of_nonneg_left h pos]

def HistoryChoices (s : Shape) (rows : List Row) (P : Maximum α ι) :=
  ∀ (shape : ℤ) (n t : ℕ),
    let L := P.polynomial.law
    let u := L.tail n t
    let q := choosePoly rows ((s.k:ℝ)/s.m) ((s.eta:ℝ)/1000) shape
    q.eval (avg P.p u) - q.h * L.eta * L.reserve u ≤
      L.draws n (Law.threshold t)
        (fun f => avg P.w (fun a => min (P.fraction f a) ((s.k:ℝ)/s.m)))

theorem ValidChoice.history {s : Shape} {rows : List Row} {P : Maximum α ι}
    (ok : ValidChoice s rows P) : HistoryChoices s rows P := by
  intro shape n t
  exact clip_history P.polynomial.law _ _ (ok (fun _ => 0) (by simp) shape).1
    (fun f hf => (ok f hf shape).2) n t

end
end RadiusChord
#print axioms RadiusChord.ValidChoice.history

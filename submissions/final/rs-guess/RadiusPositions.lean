/- Encode binary digits as ternary digits. The diagonal of the packed
   product is isolated for every number of bits. -/
namespace RadiusPositions

def pos : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i => i % 2 + 3 * pos k (i / 2)

theorem diagonal (k i j m : Nat) (hi : i < 2 ^ k) (hj : j < 2 ^ k)
    (hm : m < 2 ^ k) (h : pos k i + pos k j = 2 * pos k m) :
    i = m ∧ j = m := by
  induction k generalizing i j m with
  | zero =>
    simp only [Nat.pow_zero] at hi hj hm
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hi hj hm
    simp only [pos] at h
    have step : pos k (i / 2) + pos k (j / 2) = 2 * pos k (m / 2) := by omega
    obtain ⟨hl,hr⟩ := ih (i/2) (j/2) (m/2) (by omega) (by omega) (by omega) step
    omega

theorem max_pos (k i : Nat) : 2 * pos k i + 1 ≤ 3 ^ k := by
  induction k generalizing i with
  | zero => simp [pos]
  | succ k ih =>
    rw [pos, Nat.pow_succ]
    have := ih (i/2)
    omega

theorem mirror (k i j m : Nat) (hi : i < 2 ^ k) (hj : j < 2 ^ k)
    (hm : m < 2 ^ k)
    (h : 2 * pos k i + ((3 ^ k - 1)/2 - pos k j) = (3 ^ k - 1)/2 + pos k m) :
    i = m ∧ j = m := by
  have := max_pos k j
  obtain ⟨h₁,h₂⟩ := diagonal k j m i hj hm hi (by omega)
  omega

end RadiusPositions

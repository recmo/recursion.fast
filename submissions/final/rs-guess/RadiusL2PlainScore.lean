import RadiusL2PlainTest

namespace RadiusL2.Plain
open Finset RadiusShorten RadiusHistory.Deletion
open scoped Classical
noncomputable section

variable {ι α F V : Type} [Fintype ι] [Field F] [Fintype F] [AddCommGroup V] [Module F V]

structure Bill (t : ℕ) where
  R : Rates
  v : ℕ → Terms
  p : ℕ → Price
  e : ℝ
  q : ℕ → ℝ
  σ : ℕ → ℝ
  P : ℝ
  F : ℝ
  credit : ∀ i < t, 0 < i → Credit R.p.k 590 (v i).beta
  positive : 0 < e
  mass : emptyMass (fun i : Fin t => q i.val) = e
  nonnegative : ∀ i < t, 0 ≤ q i
  last : σ t = 0
  prices : ∀ i < t, 0 < i → Quote R (v i) (p i) P F e (q i) (σ i) (σ (i+1))

namespace Bill
variable {t : ℕ} (T : Bill t)

def base (n : ℕ) := n*bits T.e - T.P*T.R.p.k*(t-1:ℕ)

theorem score {s : α → Finset ι} {f : α → Fin T.R.p.k → V}
    {x : ι → F} (ok : Agrees x s f) (size : ∀ a, (s a).card = 590)
    (xs : List α) (len : xs.length = t)
    (high : 280 < T.base (Fintype.card ι) + earned T.p T.R.p.k (retain s xs)) :
    ∃ pat, (2:ℝ)^280 ≤ patternWeight (fun i : Fin t => T.q i.val) pat *
      start T.R (plan T.v pat t) x := by
  have length := (retain_length s xs).trans len
  obtain ⟨pat,h⟩ := record _ length
  obtain ⟨a,bill,large,low⟩ := paid_prefix (retain s xs)
    (by rw [length]; exact T.prices) T.positive zero_lt_one
  have prep : Input T.R s T.v t := ⟨fun a => (size a).le,T.credit⟩
  have path := realize prep ok xs len h bill
  have pe := h.weight length T.positive.ne' T.mass
  have pos := pattern_pos (by rw [T.mass]; exact T.positive.le)
    (fun i => T.nonnegative i i.isLt) pat
  refine ⟨pat,le_trans ?_ (mul_le_mul_of_nonneg_left path.initial pos)⟩
  rw [Plain.length,pe,mul_left_comm]
  apply (bits_le (by positivity) (mul_pos (by positivity) large)).mp
  rw [bits_pow,bits_two,Nat.cast_ofNat,mul_one,bits_mul (by positivity) large,bits_pow,bits_128]
  simp only [prefixScore,length,T.last,mul_zero,sub_zero,bits_one,add_zero] at low
  unfold base at high
  linarith only [high,low]

end Bill
end
end RadiusL2.Plain
#print axioms RadiusL2.Plain.Bill.score

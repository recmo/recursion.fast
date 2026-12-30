import RadiusAuxSecant

namespace RadiusHistory.AuxDebit
open Finset
noncomputable section

def tailSum (h : ℕ → ℝ) (t : ℕ) := ∑ i ∈ range t, h i

def markBound (h : ℕ → ℝ) (a : ℝ) (c b t : ℕ) :=
  if t ≤ c then tailSum h t
  else tailSum h b + ((t:ℝ)-c-1)*a - ((b:ℝ)-c-1)*h b

theorem clipped (h : ℕ → ℝ) (a : ℝ) (c b t : ℕ) (mon : Monotone h)
    (hc : h c ≤ a) (hb : a ≤ h b) (lt : c < b) (side : t ≤ c ∨ b ≤ t) :
    markBound h a c b t ≤ ∑ i ∈ range t, min (h i) a := by
  have early (k : ℕ) (hk : k ≤ c+1) :
      ∑ i ∈ range k, min (h i) a = tailSum h k := by
    apply sum_congr rfl
    intro i hi
    exact min_eq_left ((mon (show i ≤ c by have := mem_range.mp hi; omega)).trans hc)
  rcases side with e|l
  · rw [markBound,ite_eq_left e,early t (by omega)]
  have mid (k : ℕ) (low : c+1 ≤ k) (high : k ≤ b) :
      tailSum h k + ((k:ℝ)-c-1)*(a-h b) ≤ ∑ i ∈ range k, min (h i) a := by
    induction k,low using Nat.le_induction with
    | base => rw [early _ le_rfl]; push_cast; exact le_of_eq (by ring)
    | succ k hk ih =>
      have aux : h k+a-h b ≤ min (h k) a :=
        le_min (by linarith) (by linarith [mon (show k ≤ b by omega)])
      specialize ih (by omega)
      unfold tailSum at *
      rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
      linarith only [ih,aux]
  rw [markBound,ite_eq_right (by omega : ¬t ≤ c)]
  induction t,l using Nat.le_induction with
  | base => linarith only [mid b lt le_rfl]
  | succ k hk ih =>
    rw [sum_range_succ,min_eq_right (hb.trans (mon hk)),Nat.cast_succ]
    linarith only [ih]

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem mean_mark {p : ι → ℝ} (mass : ∑ j, p j = 1) (h : ι → ℕ → ℝ)
    (a : ℝ) (c b t : ℕ) :
    avg p (fun j => markBound (h j) a c b t) = markBound (fun i => avg p (fun j => h j i)) a c b t := by
  have pre (n : ℕ) : avg p (fun j => tailSum (h j) n) =
      tailSum (fun i => avg p (fun j => h j i)) n := by
    simp only [tailSum,avg,mul_sum]
    rw [sum_comm]
  unfold markBound
  split
  · exact pre _
  · rw [Law.avg_sub,Law.avg_mul]
    have eq (z : ℝ) : avg p (fun j => tailSum (h j) b + z) =
        avg p (fun j => tailSum (h j) b) + z := by
      simpa only [one_mul] using affine mass (fun j => tailSum (h j) b) 1 z
    rw [eq,pre]

end
end RadiusHistory.AuxDebit

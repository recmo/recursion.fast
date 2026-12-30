import RadiusPairScalar

namespace RadiusHistory.AuxDebit.PairCheck
open Finset
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

theorem clip_le (i : ℕ) (a : ℝ) :
    reward P a i ≤ P.polynomial.law.draws i (Law.threshold 1)
      (fun f => avg P.w (fun u => min (P.fraction f u) a)) := by
  unfold reward
  rw [← Deletion.history,← Deletion.history]
  apply Deletion.iid_mono (fun u => (P.pos u).le)
  intro xs _
  apply sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (P.pos u).le
  apply min_le_min _ le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro j _
  unfold Deletion.snapshot Law.threshold
  split_ifs <;> first | norm_num; done | omega

theorem pair_mean (t : ℕ) :
    let L := P.polynomial.law
    avg P.p (fun j => L.tail t 2 j / L.y j) =
      ∑ i ∈ range t, (avg P.p (L.tail i 1) - avg P.p (L.tail i 2)) := by
  intro L
  induction t with
  | zero => simp [avg,Law.tail,Law.future,Law.threshold]
  | succ t ih =>
    rw [sum_range_succ,← ih,← Law.avg_sub]
    unfold avg
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases (frequency_bounds L j).1.eq_or_lt with he|hy
    · have hp : P.p j = 0 := by
        change L.y j / (P.m:ℝ) = 0
        rw [← he,zero_div]
      simp [hp]
    dsimp only
    rw [Law.tail_step,show 2-1 = 1 from rfl]
    field_simp
    ring

def Raw.price (r : Raw) (d : ℝ) : Deletion.Price :=
  ⟨r.A/(S:ℝ),r.β/(S:ℝ),d,r.C/(S:ℝ)-d⟩

theorem slot_lower (r : Raw) (k d : ℝ) (hd : 0 ≤ d) (i : ℕ) :
    let L := P.polynomial.law
    P.m * (r.A/(S:ℝ)*(avg P.p (L.tail i 1)-avg P.p (L.tail i 2)) +
      r.β/(S:ℝ)*avg P.p (L.tail i 2) + r.C/(S:ℝ)*reward P (k/P.m) i) ≤
    Deletion.slot P i k (r.price d) := by
  have le := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (clip_le P i (k/P.m)) hd) (Nat.cast_nonneg (α:=ℝ) P.m)
  simp only [Deletion.slot,Deletion.reward,Raw.price,reward] at le ⊢
  linarith only [le]

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.slot_lower

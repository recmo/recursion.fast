import RadiusPairSlot

namespace RadiusHistory.AuxDebit.PairCheck
open Finset RadiusShorten
noncomputable section

variable {α ι F : Type} [Fintype α] [Fintype ι] [Field F] [Fintype F]
    (P : Maximum α ι) (r : Raw) (T : Protocol)

/-- The base charge includes the repeat allowance and the exceptional-set fee. -/
structure Priced (r : Raw) (T : Protocol) (n k m : ℕ) : Prop where
  degree : T.R.p.k = k
  size : m ≤ T.R.p.k + T.R.excess
  length : T.t = r.t
  price : ∀ i < r.t, ∃ d : ℝ, 0 ≤ d ∧ T.p i = r.price d
  fee : (m:ℝ)/S*((r.fee:ℝ)*r.t/M) ≤
    T.base n - 280 - T.c.rate*m*T.t.choose 2*(1/2^48)

theorem score_bound {k : ℕ} (matchT : Priced r T (Fintype.card ι) k P.m) :
    (P.m:ℝ)/S*r.score P (k/(P.m:ℝ)) ≤ T.base (Fintype.card ι) +
      (∑ i ∈ range T.t, Deletion.slot P i T.R.p.k (T.p i)) - 280 -
      T.c.rate*P.m*T.t.choose 2*(1/2^48) := by
  let L := P.polynomial.law
  have lower (i) (hi : i ∈ range r.t) :
      P.m * (r.A/(S:ℝ)*(avg P.p (L.tail i 1)-avg P.p (L.tail i 2)) +
        r.β/(S:ℝ)*avg P.p (L.tail i 2) + r.C/(S:ℝ)*reward P (k/P.m) i) ≤
      Deletion.slot P i T.R.p.k (T.p i) := by
    obtain ⟨d,hd,eq⟩ := matchT.price i (mem_range.mp hi)
    rw [eq,matchT.degree]
    exact slot_lower P r k d hd i
  have sums := sum_le_sum lower
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at sums
  have mark : avg P.p (fun j => tailSum (fun i => L.tail i 2 j) r.t) =
      ∑ i ∈ range r.t, avg P.p (L.tail i 2) := by
    simp only [avg,tailSum,mul_sum]
    rw [sum_comm]
  have fee := matchT.fee
  rw [matchT.length] at fee
  unfold Raw.score
  dsimp only
  rw [pair_mean,mark,matchT.length]
  unfold L at sums
  simp only [div_eq_mul_inv] at sums fee ⊢
  linarith only [sums,fee]

theorem nonpositive {x : ι → F} {k : ℕ} (f : α → Fin k → F)
    (matchT : Priced r T (Fintype.card ι) k P.m)
    (field : Fintype.card F = 2^64) (safe : x ∉ T.bad ι F)
    (small : Fintype.card ι ≤ 12582912)
    (aux : ∀ row ∈ T.R.p.rows, AuxBound x univ row.j row.gap row.bits)
    (ok : Agrees x P.s f) (atoms : ∀ u, P.w u ≤ 1/(2^48:ℝ)) :
    r.score P (k/(P.m:ℝ)) ≤ 0 := by
  have collision : ∑ u, P.w u^2 ≤ 1/(2^48:ℝ) := by
    apply le_trans (b := ∑ u, P.w u * (1/(2^48:ℝ)))
    · exact sum_le_sum fun u _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_left (atoms u) (P.pos u).le
    rw [← sum_mul,P.mass,one_mul]
  have deg := matchT.degree
  subst k
  let z := (P.m:ℝ)/S*r.score P (T.R.p.k/(P.m:ℝ))
  have eq : avg P.p (fun _ => z) = z := by simp [avg,← sum_mul,P.pmass]
  have h := T.score_mean P field safe small matchT.size aux ok collision
    (fun _ => z) (eq.le.trans (score_bound P r T matchT))
  rw [eq] at h
  have sp : 0 < (S:ℝ) := by norm_num [S]
  exact nonpos_of_mul_nonpos_right h (div_pos (Nat.cast_pos.mpr P.hm) sp)

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.nonpositive

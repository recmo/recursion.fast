import RadiusBand

namespace RadiusHistory.Band
open Real Finset
open scoped Classical
noncomputable section

theorem limit {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (j : ℕ)
    (test : (a/p)^4 ≤ (2:ℝ)^j) : price a p ≤ j/4 := by
  have h := Real.log_le_log (by positivity) test
  rw [Real.log_pow,Real.log_pow,Real.log_div ha.ne' hp.ne'] at h
  push_cast at h
  exact (div_le_iff₀ log2pos).mpr (by linarith)

variable {α ι : Type} [Fintype α] [Fintype ι]
variable {s : α → Finset ι} {m A B k N : ℕ}

def expected (P : Peak s m A B Set.univ) (k : ℕ) :=
  avg P.main.p (fun i => clamped (k/(m:ℝ)) (1/10^10) (P.y i))

theorem range (P : Peak s m A B Set.univ) (hk : 0 < k)
    (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card < k)
    (atom : ∀ u, P.w u < 1/(N:ℝ)) (sufficient : m ≤ N)
    (cut : 4*(1/10^10:ℝ) ≤ k/(m:ℝ)) {p : ℝ} (hp : 0 < p)
    (sites : (Fintype.card ι:ℝ)*p = m) :
    0 ≤ expected P k ∧ expected P k ≤ price (k/(m:ℝ)) p := by
  have hm := Nat.cast_pos (α := ℝ) |>.mpr P.hm
  have size := P.mean hk pairs (fun u =>
    (atom u).le.trans (one_div_le_one_div_of_le hm (Nat.cast_le.mpr sufficient)))
  have zero (i) (hi : P.y i = 0) : P.main.p i = 0 := by
    change P.main.y i/(m:ℝ) = 0
    rw [P.main_y,hi,zero_div]
  exact mean (by norm_num) cut hp P.main.ppos P.y0 zero P.main.pmass size
    (P.inverse hp.le sites)

theorem range0 (P : Peak s 67200 10 1 Set.univ)
    (sites : Fintype.card ι = 12582912)
    (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card < 24838)
    (atom : ∀ u, P.w u < 1/(295000:ℝ)) :
    0 ≤ expected P 24838 ∧ expected P 24838 ≤ 24*(27/100) := by
  have h := range (N := 295000) P (by decide : 0 < 24838) pairs (by simpa using atom)
    (by decide) (by norm_num) (by norm_num : (0:ℝ) < 67200/12582912) (by rw [sites]; norm_num)
  refine ⟨h.1,h.2.trans ?_⟩
  apply le_trans (limit (by norm_num) (by norm_num) 25 (by norm_num))
  norm_num

theorem range1 (P : Peak s 5880 500 71 Set.univ)
    (sites : Fintype.card ι = 6029312)
    (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card < 1556)
    (atom : ∀ u, P.w u < 1/(524288:ℝ)) :
    0 ≤ expected P 1556 ∧ expected P 1556 ≤ 28*(30/100) := by
  have h := range (N := 524288) P (by decide : 0 < 1556) pairs (by simpa using atom)
    (by decide) (by norm_num) (by norm_num : (0:ℝ) < 5880/6029312) (by rw [sites]; norm_num)
  refine ⟨h.1,h.2.trans ?_⟩
  apply le_trans (limit (by norm_num) (by norm_num) 33 (by norm_num))
  norm_num

end
end RadiusHistory.Band
#print axioms RadiusHistory.Band.range0
#print axioms RadiusHistory.Band.range1

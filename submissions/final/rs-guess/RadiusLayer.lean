import RadiusMoment

namespace RadiusHistory
open Finset
open scoped Classical
noncomputable section
variable {α ι : Type} [Fintype α] [Fintype ι]
variable {s : α → Finset ι} {m A B n L N t M q k d : ℕ}

def Layer (s : α → Finset ι) (m A B N d M q : ℕ) :=
  ∃ P : Peak s m A B Set.univ,
    (∀ u, P.w u < 1/(N:ℝ)) ∧
    (∑ u, P.main.w u ^ 2) ≤ 1/(N:ℝ) ∧
    (avg P.main.p (tilt ((d:ℝ)/1000) P.y) ≤ (q:ℝ)/100 →
      (∑ u, P.main.w u ^ 2) ≤ 1/(M:ℝ))

theorem layer (checks : Checks A B m n L N t M q)
    (hB : 0 < B) (hd : B ≤ A) (hn : 0 < n) (hm : 0 < m)
    (hN : 0 < N) (hM : 0 < M) (ht : 0 < t) (htd : t ≤ d) (hk : k ≤ m) (hd1 : d ≤ 1000)
    (margin : 1000*(k*N+m) ≤ t*m*N)
    (sites : Fintype.card ι = n) (many : L < Fintype.card α)
    (size : ∀ u, (s u).card = m)
    (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card ≤ k) :
    Layer s m A B N d M q := by
  have n0 : 0 < (n:ℝ) := by positivity
  have N0 : 0 < (N:ℝ) := by positivity
  have M0 : 0 < (M:ℝ) := by positivity
  have total : (Fintype.card ι:ℝ)*((m:ℝ)/n) = m := by rw [sites,mul_div_cancel₀ _ n0.ne']
  obtain ⟨P,gt⟩ := choose (by positivity) total isClosed_univ (Set.mem_univ _)
    hm (hB.trans_le hd) hB size (Nat.cast_nonneg L) (Nat.cast_lt.mpr many)
  have cut : (k:ℝ) + ((m:ℝ)-k)*(1/N) ≤ m*((t:ℝ)/1000) := by
    have e : 1000*((k:ℝ)*N+m) ≤ (t:ℝ)*m*N := by exact_mod_cast margin
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have small : base A B ((t:ℝ)/1000) < (1/(N:ℝ))*P.Z := by
    rw [one_div,← div_eq_inv_mul]
    exact (lt_div_iff₀' N0).mpr (checks.atom.trans gt)
  have bound (u : α) (v : α) (h : v ≠ u) : ((s u ∩ s v).card:ℝ) ≤ k :=
    Nat.cast_le.mpr (pairs u v h)
  have atom (u : α) := P.atom hd (by positivity) cut small (checks.positive.trans gt) u (bound u)
  refine ⟨P,atom,?_,?_⟩
  · calc
      _ ≤ ∑ u, P.main.w u * (1/(N:ℝ)) :=
        sum_le_sum fun u _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (atom u).le (P.main.pos u).le
      _ = _ := by rw [← sum_mul,P.main.mass,one_mul]
  · intro low
    have avgBound (u : α) : ∑ i ∈ s u, P.y i ≤ m*((d:ℝ)/1000) := by
      apply (P.overlap u (bound u)).trans
      have move : (m:ℝ)*((t:ℝ)/1000) ≤ m*((d:ℝ)/1000) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr htd)
          (by norm_num)) (by positivity)
      exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (atom u).le
        (sub_nonneg.mpr (Nat.cast_le.mpr hk))) _) (cut.trans move)
    have cap : (d:ℝ)/1000 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hd1)
    have e := P.collision cap avgBound
    have tpos := P.tilt_pos cap
    have inc := Real.rpow_le_rpow (pow_nonneg tpos.le A) (pow_le_pow_left₀ tpos.le low A)
      (by positivity : 0 ≤ (B:ℝ)⁻¹)
    have key := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (e.trans inc) M0.le)
      (checks.low.trans gt)
    apply (le_div_iff₀ M0).mpr
    apply le_of_mul_le_mul_right _ P.Z0
    rw [one_mul,mul_comm _ (M:ℝ),mul_assoc]
    exact key.le

theorem layer0 (sites : Fintype.card ι = 12582912) (many : 2^80 < Fintype.card α)
    (size : ∀ u, (s u).card = 67200)
    (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card ≤ 24838) :
    Layer s 67200 10 1 295000 389 14000000 20 := by
  apply layer checks0 _ _ _ _ _ _ _ _ _ _ _ sites many size pairs <;> decide +kernel

theorem layer1 (sites : Fintype.card ι = 6029312) (many : 2^77 < Fintype.card α)
    (size : ∀ u, (s u).card = 5880)
    (pairs : ∀ u v, v ≠ u → (s u ∩ s v).card ≤ 1556) :
    Layer s 5880 500 71 524288 278 9000000 18 := by
  apply layer checks1 _ _ _ _ _ _ _ _ _ _ _ sites many size pairs <;> decide +kernel

end
end RadiusHistory
#print axioms RadiusHistory.layer0
#print axioms RadiusHistory.layer1

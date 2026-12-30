import RadiusPeak

namespace RadiusHistory
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α ι : Type}

/-- Reuse the product-one tangent with a single balancing factor. -/
theorem cap_prod (s : Finset ι) {x : ι → ℝ} {T : ℝ} (ht : 0 < T)
    (hx : ∀ i, 0 ≤ x i) (bound : ∑ i ∈ s, x i ≤ s.card*T) :
    ∏ i ∈ s, x i ≤ T^s.card := by
  by_cases zero : ∃ i ∈ s, x i = 0
  · obtain ⟨i,hi,e⟩ := zero
    rw [prod_eq_zero hi e]
    positivity
  have pos (i : ι) (hi : i ∈ s) := (hx i).lt_of_ne (Ne.symm (fun e => zero ⟨i,hi,e⟩))
  have p := prod_pos pos
  have h := RadiusMidpoint.tangent (A := 1) (H := 1) s (fun i => x i/T)
    (T^s.card / ∏ i ∈ s, x i) (fun i hi => div_pos (pos i hi) ht)
    (div_pos (by positivity) p) (by
      rw [pow_one,pow_one,prod_div_distrib,prod_const,div_mul_div_cancel₀ p.ne',div_self (by positivity)])
  have hsum : ∑ i ∈ s, x i/T ≤ (s.card:ℝ) := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ ht).mpr bound
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  apply (one_le_div p).mp
  push_cast at h
  linarith

def caps (s : α → Finset ι) (C : ℝ) : Set (ι → ℝ) :=
  {x | ∀ u, ∑ i ∈ s u, x i ≤ C}

theorem caps_closed (s : α → Finset ι) (C : ℝ) : IsClosed (caps s C) := by
  simp only [caps,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

variable [Fintype α] [Fintype ι] {s : α → Finset ι} {m A B : ℕ} {K : Set (ι → ℝ)}
namespace Peak
variable (P : Peak s m A B K)

theorem upper (u : α) {T : ℝ} (ht : 0 < T) (bound : ∑ i ∈ s u, P.x i ≤ m*T) :
    P.g u ≤ base A B T := by
  have h := cap_prod (s u) ht P.feasible.2.1 (by rwa [P.size])
  rw [P.size] at h
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos P.hm P.hB).ne' (by unfold base; positivity)
  have gr : P.g u^(m*B) = (∏ i ∈ s u, P.x i)^A :=
    root_graph P.feasible.2.1 (Nat.mul_pos P.hm P.hB) u
  rw [gr]
  unfold base
  rw [Nat.mul_comm m B,pow_mul,Real.rpow_inv_natCast_pow (by positivity) P.hB.ne',
    ← pow_mul,Nat.mul_comm A m,pow_mul]
  exact pow_le_pow_left₀ (prod_nonneg fun i _ => P.feasible.2.1 i) h A

theorem overlap (u : α) {r : ℝ}
    (pairs : ∀ v, v ≠ u → ((s u ∩ s v).card:ℝ) ≤ r) :
    ∑ i ∈ s u, P.y i ≤ r + ((m:ℝ)-r)*P.w u := by
  unfold y frequency avg
  rw [sum_comm]
  have e (v : α) : ∑ i ∈ s u, P.w v * mark s v i =
      P.w v * ((s u ∩ s v).card:ℝ) := by
    rw [← mul_sum]
    simp [mark]
  simp_rw [e]
  calc
    _ ≤ ∑ v, (P.w v*r + if v = u then ((m:ℝ)-r)*P.w v else 0) := by
      apply sum_le_sum
      intro v _
      split
      · subst v
        rw [inter_self,P.size]
        exact le_of_eq (by ring)
      · rename_i h
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (pairs v h) (P.w0 v)
    _ = _ := by rw [sum_add_distrib,← sum_mul,P.mass,one_mul,sum_ite_eq',ite_eq_left (mem_univ _)]

variable {T : ℝ} (Q : Peak s m A B (caps s (m*T)))

theorem strict {r c : ℝ} (ht : 0 < T) (hr : 0 ≤ r)
    (margin : r + m*c ≤ m*T) (small : base A B T < c*Q.Z)
    (pairs : ∀ u v, v ≠ u → ((s u ∩ s v).card:ℝ) ≤ r) (u : α) :
    ∑ i ∈ s u, Q.y i < m*T := by
  have hw : Q.w u < c := (div_lt_iff₀ Q.Z0).mpr
    (lt_of_le_of_lt (Q.upper u ht (Q.feasible.1 u)) small)
  apply lt_of_le_of_lt (Q.overlap u (pairs u))
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr Q.hm
  linarith [mul_nonneg hr (Q.w0 u),mul_lt_mul_of_pos_left hw hm]

theorem interior (strictly : ∀ u, ∑ i ∈ s u, Q.y i < m*T) :
    ∀ᶠ t in 𝓝 Q.y, t ∈ caps s (m*T) := by
  apply eventually_all.mpr
  intro u
  have f : Continuous (fun t : ι → ℝ => ∑ i ∈ s u, t i) := by fun_prop
  exact f.continuousAt.eventually (eventually_lt_nhds (strictly u)) |>.mono fun _ e => e.le

theorem consistent (strictly : ∀ u, ∑ i ∈ s u, Q.y i < m*T) : Q.x = Q.y := by
  apply Q.fixed
  intro u
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  linarith [Q.feasible.1 u,strictly u]

def auxiliary {r c : ℝ} (ht : 0 < T) (hr : 0 ≤ r)
    (margin : r + m*c ≤ m*T) (small : base A B T < c*Q.Z)
    (pairs : ∀ u v, v ≠ u → ((s u ∩ s v).card:ℝ) ≤ r) : Maximum Q.Support ι :=
  let strictY := Q.strict ht hr margin small pairs
  Q.law (Q.consistent strictY) (Q.interior strictY)

end Peak
end
end RadiusHistory
#print axioms RadiusHistory.Peak.auxiliary

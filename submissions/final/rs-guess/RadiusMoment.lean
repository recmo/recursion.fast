import RadiusThreshold

namespace RadiusHistory
open Finset
open scoped Classical
noncomputable section
variable {α ι : Type} [Fintype α] [Fintype ι]
variable {s : α → Finset ι} {m A B : ℕ}

namespace Peak
variable (P : Peak s m A B Set.univ)

theorem main_y : P.main.y = P.y := P.hits

theorem moment (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hc : 0 < avg P.main.p f) :
    avg P.main.w (rootMass P.main.s A (m*B) f) ≤ base A B (avg P.main.p f) := by
  let h (i : ι) := (f i)^((m*B:ℕ):ℝ)⁻¹
  have hh (i : ι) : 0 ≤ h i := Real.rpow_nonneg (hf i) _
  have hn := (Nat.mul_pos P.hm P.hB).ne'
  have eh (i : ι) : h i^(m*B) = f i := Real.rpow_inv_natCast_pow (hf i) hn
  have e : P.main.scale h = avg P.main.p f :=
    congrArg (avg P.main.p) (funext eh)
  have he : 0 < P.main.scale h := e.symm ▸ hc
  have ok := P.main.perturb h hh he (by
    apply P.comparison
    exact ⟨Set.mem_univ _,fun j => div_nonneg
      (mul_nonneg (P.main.nonneg j) (pow_nonneg (hh j) _)) he.le,P.main.normal h he⟩)
  have eq : P.main.product h = rootMass P.main.s A (m*B) f := by
    funext u
    change (∏ i ∈ P.main.s u, h i^A) = _
    apply (pow_left_inj₀ (prod_nonneg fun j _ => pow_nonneg (hh j) A)
      (root_nonneg hf u) hn).mp
    rw [root_graph hf (Nat.mul_pos P.hm P.hB),prod_pow,← pow_mul,
      Nat.mul_comm A,pow_mul,← prod_pow]
    simp_rw [eh]
  rw [eq,e] at ok
  apply le_of_pow_le_pow_left₀ P.hB.ne' (by unfold base; positivity)
  unfold base
  rw [Real.rpow_inv_natCast_pow (by positivity) P.hB.ne']
  exact ok

end Peak

def factor (T y : ℝ) := 1 + 3*(y-T)/4096

@[irreducible] def tiltDegree : ℕ := 4096

def gain (T y : ℝ) : ℝ := (factor T y ^ tiltDegree)⁻¹

def tilt (T : ℝ) (y : ι → ℝ) (i : ι) := y i * gain T (y i)

theorem factor_pos {T y : ℝ} (ht : T ≤ 1) (hy : 0 ≤ y) : 0 < factor T y := by
  unfold factor
  linarith

theorem gain_pos {T y : ℝ} (ht : T ≤ 1) (hy : 0 ≤ y) : 0 < gain T y :=
  inv_pos.mpr (pow_pos (factor_pos ht hy) tiltDegree)

omit [Fintype α] [Fintype ι] in
theorem tilt_prod (r : Finset ι) {T : ℝ} (ht : T ≤ 1) {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    (bound : ∑ i ∈ r, y i ≤ r.card*T) :
    ∏ i ∈ r, y i ≤ ∏ i ∈ r, tilt T y i := by
  let f (i : ι) := factor T (y i)
  have hf (i : ι) : 0 < f i := factor_pos ht (hy i)
  have cap := cap_prod r zero_lt_one (fun i => (hf i).le) (by
    simp only [f,factor,div_eq_mul_inv,sum_add_distrib,← sum_mul,← mul_sum,
      sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith)
  rw [one_pow] at cap
  unfold tilt gain
  rw [prod_mul_distrib,prod_inv_distrib,prod_pow]
  apply le_mul_of_one_le_right (prod_nonneg fun i _ => hy i)
  exact (one_le_inv₀ (pow_pos (prod_pos fun i _ => hf i) tiltDegree)).mpr
    (pow_le_one₀ (prod_nonneg fun i _ => (hf i).le) cap)

namespace Peak
variable (P : Peak s m A B Set.univ)

theorem tilt_pos {T : ℝ} (ht : T ≤ 1) : 0 < avg P.main.p (tilt T P.y) := by
  have hm := Nat.cast_pos (α := ℝ) |>.mpr P.hm
  have someSite : ∃ i, 0 < P.y i := by
    by_contra! h
    exact hm.not_ge (P.total ▸ (sum_nonpos (fun i _ => h i) : ∑ i, P.y i ≤ 0))
  obtain ⟨i,hi⟩ := someSite
  change 0 < ∑ j, P.main.y j / (m:ℝ) * tilt T P.y j
  rw [P.main_y]
  exact sum_pos' (fun j _ => mul_nonneg (div_nonneg (P.y0 j) hm.le)
    (mul_nonneg (P.y0 j) (gain_pos (T := T) ht (P.y0 j)).le))
    ⟨i,mem_univ i,mul_pos (div_pos hi hm) (mul_pos hi (gain_pos ht hi.le))⟩

theorem collision {T : ℝ} (ht : T ≤ 1) (bound : ∀ u, ∑ i ∈ s u, P.y i ≤ m*T) :
    (∑ u, P.main.w u ^ 2)*P.Z ≤ base A B (avg P.main.p (tilt T P.y)) := by
  apply le_trans _ (P.moment _ (fun j => mul_nonneg (P.y0 j) (gain_pos (T := T) ht (P.y0 j)).le) (P.tilt_pos ht))
  rw [sum_mul]
  apply sum_le_sum
  intro u _
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.main.pos u).le
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos P.hm P.hB).ne'
    (root_nonneg (fun j => mul_nonneg (P.y0 j) (gain_pos (T := T) ht (P.y0 j)).le) u)
  have gr : (P.main.w u * P.Z)^(m*B) = (∏ i ∈ P.main.s u, P.main.y i)^A :=
    P.main.graph u
  rw [gr,P.main_y,root_graph (fun j => mul_nonneg (P.y0 j) (gain_pos (T := T) ht (P.y0 j)).le)
    (Nat.mul_pos P.hm P.hB)]
  exact pow_le_pow_left₀ (prod_nonneg fun j _ => P.y0 j)
    (tilt_prod (s u) ht P.y0 (by rw [P.size]; exact bound u)) A

end Peak
end
end RadiusHistory
#print axioms RadiusHistory.Peak.moment
#print axioms RadiusHistory.Peak.collision

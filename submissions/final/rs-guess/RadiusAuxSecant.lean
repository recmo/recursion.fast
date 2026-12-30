import RadiusAuxTrial

namespace RadiusHistory.AuxDebit
open Finset
noncomputable section

/-- On [u,v] the debit is c-s*x. Only the two endpoints require tests. -/
structure Line (V : ℝ) where
  u : ℝ
  v : ℝ
  c : ℝ
  s : ℝ
  slope : 0 ≤ s
  endpoints : ∀ x, x = u ∨ x = v → 0 ≤ c-s*x ∧ V ≤ 4*(c-s*x)*(x+(c-s*x))

variable {V : ℝ}

theorem Line.valid (g : Line V) (hv : 0 < V) {z : ℝ} (hz : g.u ≤ z ∧ z ≤ g.v) :
    0 ≤ g.c-g.s*z ∧ V ≤ 4*(g.c-g.s*z)*(z+(g.c-g.s*z)) := by
  rcases hz.1.eq_or_lt with h|h
  · exact g.endpoints z (.inl h.symm)
  have hp := sub_pos.mpr (h.trans_le hz.2)
  let t := (z-g.u)/(g.v-g.u)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) hp.le
  have hu : t ≤ 1 := (div_le_one hp).mpr (by linarith [hz.2])
  let w : Bool → ℝ := fun b => if b then t else 1-t
  let x : Bool → ℝ := fun b => if b then g.v else g.u
  let d : Bool → ℝ := fun b => g.c-g.s*x b
  have mass : ∑ i, w i = 1 := by simp [w]
  have pos : ∀ i, 0 ≤ w i := by
    intro i
    cases i
    · exact sub_nonneg.mpr hu
    · exact ht
  have hx : avg w x = z := by
    simp [avg,w,x,t]
    field_simp
    ring
  have endp (i) : 0 ≤ d i ∧ V ≤ 4*d i*(x i+d i) :=
    g.endpoints (x i) (by cases i <;> simp [x])
  have eq : avg w d = g.c-g.s*z := by
    unfold d
    rw [Law.avg_sub,Law.avg_mul,hx]
    simp only [avg,← sum_mul,mass,one_mul]
  rw [← eq]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (pos i) (endp i).1,
    averaged mass pos hv x d (fun i => (endp i).1) (fun i => (endp i).2) hx.le⟩

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem mono (L : Law α ι) (j : ι) : Monotone (fun i => L.tail i 2 j) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Law.tail_step,show 2-1=(1:ℕ) by decide]
  obtain ⟨hl,hu⟩ := frequency_bounds L j
  have le : L.tail i 2 j ≤ L.tail i 1 j := by
    rw [Law.tail_two,Law.tail_one]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hl)
      (pow_nonneg (sub_nonneg.mpr hu) _))
  nlinarith only [mul_le_mul_of_nonneg_left le hl]

def argument (h : ℕ → ℝ) (c b i : ℕ) :=
  if i < c then h c-h i else if i < b then 0 else h i-h b

theorem argument_bound (P : Maximum α ι) (a : ℝ) (c b i : ℕ)
    (hc : avg P.p (P.polynomial.law.tail c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail b 2)) :
    avg P.p (fun j => argument (fun n => P.polynomial.law.tail n 2 j) c b i)
      ≤ |avg P.p (P.polynomial.law.tail i 2)-a| := by
  unfold argument
  by_cases e : i < c
  · simp only [ite_eq_left e,Law.avg_sub]
    linarith only [hc,neg_le_abs (avg P.p (P.polynomial.law.tail i 2)-a)]
  simp only [ite_eq_right e]
  by_cases l : i < b
  · simp only [ite_eq_left l,avg,mul_zero,sum_const_zero]
    exact abs_nonneg _
  simp only [ite_eq_right l,Law.avg_sub]
  linarith only [hb,le_abs_self (avg P.p (P.polynomial.law.tail i 2)-a)]

end
end RadiusHistory.AuxDebit

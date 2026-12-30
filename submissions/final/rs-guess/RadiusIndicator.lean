import RadiusMaximum
import RadiusClipping
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace RadiusHistory.Maximum
open RadiusChord Real Finset
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

def Global : Prop :=
  ∀ x : ι → ℝ, (∀ j, 0 ≤ x j) → (∑ j, x j) = (P.m:ℝ) →
    ∀ z : α → ℝ, (∀ u, 0 ≤ z u) →
      (∀ u, (z u)^(P.m*P.B) = (∏ j ∈ P.s u, x j)^P.A) → (∑ u, z u) ≤ P.Z

def fraction (f : ι → ℝ) (u : α) := (∑ j ∈ P.s u, f j) / P.m

theorem site_mean (f : ι → ℝ) : avg P.w (P.fraction f) = avg P.p f := by
  have pm : (P.m:ℝ) ≠ 0 := by exact_mod_cast P.hm.ne'
  unfold fraction
  simp_rw [div_eq_mul_inv]
  change (∑ u, P.w u * ((∑ j ∈ P.s u, f j) * (P.m:ℝ)⁻¹)) = _
  simp_rw [← mul_assoc,← sum_mul]
  change avg P.w (fun u => ∑ j ∈ P.s u, f j) * (P.m:ℝ)⁻¹ = _
  rw [hit_sum P.w P.s P.hm,mul_comm (P.m:ℝ),mul_assoc,mul_inv_cancel₀ pm,mul_one]
  rfl

theorem pmass : ∑ j, P.p j = 1 := P.polynomial.site_mass

theorem ppos (j : ι) : 0 ≤ P.p j := div_nonneg (P.nonneg j) (Nat.cast_nonneg _)

theorem binary_range {f : ι → ℝ} (bit : ∀ j, f j = 0 ∨ f j = 1) :
    0 ≤ avg P.p f ∧ avg P.p f ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro i _
    exact mul_nonneg (P.ppos i) (by rcases bit i with h|h <;> simp [h])
  · rw [← P.pmass]
    apply sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (P.ppos i) (by rcases bit i with h|h <;> simp [h])

theorem binary_var {f : ι → ℝ} (bit : ∀ j, f j = 0 ∨ f j = 1) :
    avg P.w (fun u => (P.fraction f u-avg P.w (P.fraction f))^2) ≤
      ((P.B:ℝ)/P.A) * avg P.w (P.fraction f) * (1-avg P.w (P.fraction f)) := by
  have h := quadratic_bound P.s P.w P.p P.mass P.pmass f P.A P.B P.m P.hA P.hB
    (hit_sum P.w P.s P.hm) (P.polynomial.test f)
  have he (u) : (∑ j ∈ P.s u, f j)-P.m*avg P.p f =
      P.m * (P.fraction f u-avg P.p f) := by
    have pm : (0:ℝ) < P.m := by exact_mod_cast P.hm
    unfold fraction
    field_simp
  have ff (i) : (f i)^2 = f i := by rcases bit i with e|e <;> simp [e]
  simp_rw [he,mul_pow,ff] at h
  rw [Law.avg_mul] at h
  rw [site_mean]
  have pm : (0:ℝ) < P.m := by exact_mod_cast P.hm
  have pa : (0:ℝ) < P.A := by exact_mod_cast P.hA
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P.A*(P.m:ℝ)^2 by positivity)
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (P.m:ℝ)^2 by positivity)
  linarith only [h]

theorem moment (global : P.Global) {D : ℕ} (limit : D*P.B ≤ P.A)
    {f : ι → ℝ} (bit : ∀ j, f j = 0 ∨ f j = 1) {r : ℝ} (hr : 1 < r) :
    avg P.w (fun u => exp (-(D*log r)*P.fraction f u)) ≤ (base r (avg P.p f))^D := by
  let S := avg P.p f
  let q := (D:ℝ)*P.B/P.A
  let h := fun j => exp (-(D*log r)*f j / (P.m*P.A))
  have hm : (0:ℝ) < P.m := by exact_mod_cast P.hm
  have ha : (0:ℝ) < P.A := by exact_mod_cast P.hA
  have hp : 0 < r := zero_lt_one.trans hr
  have hx : 0 < (1:ℝ)/r := by positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_one ha).mpr (by exact_mod_cast limit)
  have he (u) : exp (-(D*log r)*P.fraction f u) = P.product h u := by
    unfold product fraction h
    simp_rw [← Real.exp_nat_mul,← Real.exp_sum,← mul_sum,div_eq_mul_inv,← sum_mul,← mul_sum]
    congr 1
    field_simp
  have ind (j : ι) : (h j)^(P.m*P.B) = ((1/r)^q-1)*f j + 1 := by
    unfold h
    rcases bit j with e|e
    · simp [e]
    · rw [e,mul_one,mul_one,sub_add_cancel,← Real.exp_nat_mul, Real.rpow_def_of_pos hx,
        Real.log_div one_ne_zero hp.ne',Real.log_one,zero_sub]
      unfold q
      push_cast
      congr 1
      field_simp
  have scale_eq : P.scale h = (1-S) + S*(1/r)^q := by
    unfold scale
    simp_rw [ind]
    rw [affine P.pmass]
    unfold S
    ring
  obtain ⟨hl,hu⟩ := P.binary_range bit
  have cpos : 0 < P.scale h := by
    rw [scale_eq]
    change 0 ≤ S at hl
    change S ≤ 1 at hu
    rcases hu.eq_or_lt with h1|h1
    · rw [h1]; simp; positivity
    · exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have upper : P.scale h ≤ (base r S)^q := by
    have hc := (Real.concaveOn_rpow hq hq').2 (show (1:ℝ) ∈ Set.Ici 0 by simp)
      (show 1/r ∈ Set.Ici (0:ℝ) from hx.le) (sub_nonneg.mpr hu) hl (sub_add_cancel 1 S)
    rw [scale_eq]
    simpa only [smul_eq_mul,one_rpow,mul_one,← mul_div_assoc,base,S] using hc
  have good := global (P.adjust h) (fun j => div_nonneg
    (mul_nonneg (P.nonneg j) (pow_nonneg (exp_pos _).le _)) cpos.le) (P.normal _ cpos)
  have bp : 0 ≤ base r S := add_nonneg (sub_nonneg.mpr hu) (div_nonneg hl hp.le)
  simp_rw [he]
  apply (pow_le_pow_iff_left₀ _ (pow_nonneg bp D) P.hB.ne').mp
  · apply (P.perturb h (fun j => (exp_pos _).le) cpos good).trans
    apply (pow_le_pow_left₀ cpos.le upper P.A).trans
    rw [← Real.rpow_mul_natCast bp,show q*P.A = (D:ℝ)*P.B by unfold q; field_simp,
      ← Nat.cast_mul,Real.rpow_natCast,pow_mul]
  · exact sum_nonneg (fun u _ => mul_nonneg (P.pos u).le
      (prod_nonneg (fun j _ => pow_nonneg (exp_pos _).le _)))

theorem fraction_flip (f : ι → ℝ) (b : Bool) (u : α) :
    P.fraction (fun i => RadiusChord.flip b (f i)) u = RadiusChord.flip b (P.fraction f u) := by
  cases b
  · rfl
  · have hm : (0:ℝ) < P.m := by exact_mod_cast P.hm
    simp only [fraction,RadiusChord.flip,ite_true,sum_sub_distrib,sum_const,nsmul_eq_mul,
      mul_one,P.size,sub_div,div_self hm.ne']

theorem indicator (global : P.Global) {D : ℕ} (hd : 0 < D) (limit : D*P.B ≤ P.A)
    (a : ℝ) {f : ι → ℝ} (bit : ∀ j, f j = 0 ∨ f j = 1) :
    Envelope a ((P.B:ℝ)/P.A) D (avg P.p f)
      (avg P.w (fun u => min (P.fraction f u) a)) := by
  rw [← P.site_mean f]
  apply clipping P.mass (fun u => (P.pos u).le) _ hd (P.binary_var bit)
  intro b r hr
  have hb (j) : RadiusChord.flip b (f j) = 0 ∨ RadiusChord.flip b (f j) = 1 := by
    rcases bit j with e|e <;> cases b <;> simp [RadiusChord.flip,e]
  have h := P.moment global limit hb hr
  simp_rw [fraction_flip,flip_mean P.pmass] at h
  rw [site_mean]
  exact h

theorem conditional {s : Shape} {rows : List Row} (cert : Certified s rows)
    (global : P.Global) (hd : 0 < s.degree) (limit : s.degree*P.B ≤ P.A)
    (rate : (P.B:ℝ)/P.A = (s.eta:ℝ)/1000)
    {f : ι → ℝ} (bit : ∀ j, f j = 0 ∨ f j = 1) (q : Row) (hq : q ∈ rows) :
    decode q (avg P.p f) ≤ avg P.w (fun u => min (P.fraction f u) ((s.k:ℝ)/s.m)) := by
  obtain ⟨hl,hu⟩ := P.binary_range bit
  exact cert _ _ hl hu (rate ▸ P.indicator global hd limit _ bit) q hq

end
end RadiusHistory.Maximum
#print axioms RadiusHistory.Maximum.conditional

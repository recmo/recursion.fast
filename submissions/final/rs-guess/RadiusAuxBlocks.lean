import RadiusAuxBracket

namespace RadiusHistory.AuxDebit
open Finset
noncomputable section

variable {V : ℝ}

structure Blocks (V : ℝ) where
  early : Line V
  late : Line V
  zero : ℝ
  pos : 0 ≤ zero
  test : V ≤ 4*zero*zero

namespace Blocks
variable (g : Blocks V) (h : ℕ → ℝ) (c b t : ℕ)

def Covers : Prop :=
  (∀ i < min t c, g.early.u ≤ h c-h i ∧ h c-h i ≤ g.early.v) ∧
  (∀ i, b ≤ i → i < t → g.late.u ≤ h i-h b ∧ h i-h b ≤ g.late.v)

/-- Four comparisons suffice for every slot. No late check for a short trial. -/
theorem covers_of_extrema (mon : Monotone h) (nn : ∀ i, 0 ≤ h i)
    (lo : g.early.u ≤ max 0 (h c - h (min t c - 1)))
    (hi : h c ≤ g.early.v)
    (last : b < t → g.late.u ≤ 0 ∧ h (t-1)-h b ≤ g.late.v) :
    g.Covers h c b t := by
  constructor
  · intro i hin
    refine ⟨lo.trans (max_le ?_ ?_), (sub_le_self _ (nn i)).trans hi⟩
    · exact sub_nonneg.mpr (mon (by omega))
    · exact sub_le_sub_left (mon (by omega)) _
  · intro i ib it
    obtain ⟨low,high⟩ := last (by omega)
    exact ⟨low.trans (sub_nonneg.mpr (mon ib)), (sub_le_sub_right (mon (by omega)) _).trans high⟩

def debit (i : ℕ) :=
  if i < c then g.early.c-g.early.s*(h c-h i)
  else if i < b then g.zero else g.late.c-g.late.s*(h i-h b)

theorem valid (hv : 0 < V) (cover : g.Covers h c b t) (i : ℕ) (hi : i < t) :
    0 ≤ g.debit h c b i ∧ V ≤ 4*g.debit h c b i*(argument h c b i+g.debit h c b i) := by
  unfold debit argument
  split
  · exact g.early.valid hv (cover.1 i (by omega))
  · split
    · simpa only [zero_add] using And.intro g.pos g.test
    · exact g.late.valid hv (cover.2 i (by omega) hi)

def gain :=
  let e := min t c
  g.early.s*(e*h c - tailSum h e) - e*g.early.c +
  if t ≤ c then 0 else
    g.late.s*(tailSum h t - tailSum h b - ((t:ℝ)-b)*h b) -
    ((t:ℝ)-b)*g.late.c - ((b:ℝ)-c)*g.zero

theorem sum (lt : c < b) (side : t ≤ c ∨ b ≤ t) :
    g.gain h c b t = -∑ i ∈ range t, g.debit h c b i := by
  have first (k : ℕ) (hk : k ≤ c) :
      ∑ i ∈ range k, g.debit h c b i =
       k*g.early.c - g.early.s*(k*h c-tailSum h k) := by
    have eq : ∑ i ∈ range k, g.debit h c b i =
        ∑ i ∈ range k, (g.early.c-g.early.s*(h c-h i)) :=
      sum_congr rfl fun i hi => ite_eq_left ((mem_range.mp hi).trans_le hk)
    rw [eq,sum_sub_distrib,← mul_sum,sum_sub_distrib]
    simp only [tailSum,sum_const,card_range,nsmul_eq_mul]
  rcases side with e|l
  · simp only [gain,min_eq_left e,ite_eq_left e,first t e]
    ring
  have middle (k : ℕ) (hk : c ≤ k) (kb : k ≤ b) :
      ∑ i ∈ range k, g.debit h c b i =
       (∑ i ∈ range c, g.debit h c b i) + ((k:ℝ)-c)*g.zero := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have eq : g.debit h c b k = g.zero := by simp [debit,not_lt.mpr hk,show k < b by omega]
      rw [sum_range_succ,eq,ih (by omega),Nat.cast_succ]
      ring
  unfold gain
  induction t,l using Nat.le_induction with
  | base =>
    simp only [min_eq_right lt.le,ite_eq_right (not_le.mpr lt),middle b lt.le le_rfl,first c le_rfl]
    ring
  | succ k hk ih =>
    simp only [min_eq_right (lt.le.trans hk),ite_eq_right (not_le.mpr (lt.trans_le hk))] at ih
    simp only [min_eq_right (show c ≤ k+1 by omega),ite_eq_right (show ¬ k+1 ≤ c by omega)]
    have eq : g.debit h c b k = g.late.c-g.late.s*(h k-h b) := by
      simp [debit,not_lt.mpr hk,not_lt.mpr (lt.le.trans hk)]
    unfold tailSum at *
    rw [sum_range_succ,sum_range_succ,eq,Nat.cast_succ]
    linarith only [ih]

end Blocks

variable {α ι : Type} [Fintype α] [Fintype ι]

theorem blocks_of_mean (P : Maximum α ι) (a δ : ℝ) (c b t : ℕ)
    (lt : c < b) (side : t ≤ c ∨ b ≤ t)
    (hc : avg P.p (P.polynomial.law.tail c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail b 2))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2)
    (g : ι → Blocks (P.polynomial.law.eta/4))
    (value : ι → ℝ)
    (lower : avg P.p value ≤ ∑ i ∈ range t, min (avg P.p (P.polynomial.law.tail i 2)) a)
    (cover : ∀ j, (g j).Covers (fun i => P.polynomial.law.tail i 2 j) c b t) :
    avg P.p (fun j =>
      let h := fun i => P.polynomial.law.tail i 2 j
      value j + (g j).gain h c b t) - δ ≤
      ∑ i ∈ range t, reward P a i := by
  let L := P.polynomial.law
  let h := fun j i => L.tail i 2 j
  let d := fun i j => (g j).debit (h j) c b i
  have he : 0 < L.eta := div_pos (by exact_mod_cast P.hB) (by exact_mod_cast P.hA)
  have valid (i) (hi : i ∈ range t) (j) :=
    (g j).valid (h j) c b t (by change 0 < L.eta/4; positivity) (cover j) i (mem_range.mp hi)
  apply le_trans _ (trial P a δ t hδ cost (fun i j => argument (h j) c b i) d
    (fun i hi j => (valid i hi j).1) (fun i hi j => (valid i hi j).2)
    (fun i _ => argument_bound P a c b i hc hb))
  apply sub_le_sub_right
  have pay : avg P.p (fun j => ∑ i ∈ range t, d i j) =
      ∑ i ∈ range t, avg P.p (d i) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  change avg P.p (fun j => value j + (g j).gain (h j) c b t) ≤ _
  simp_rw [Blocks.sum _ _ _ _ _ lt side,← sub_eq_add_neg]
  rw [Law.avg_sub,sum_sub_distrib]
  exact sub_le_sub lower pay.ge

theorem two_blocks (P : Maximum α ι) (a δ : ℝ) (c b t : ℕ)
    (lt : c < b) (side : t ≤ c ∨ b ≤ t)
    (hc : avg P.p (P.polynomial.law.tail c 2) ≤ a)
    (hb : a ≤ avg P.p (P.polynomial.law.tail b 2))
    (hδ : 0 ≤ δ) (cost : P.polynomial.law.eta ≤ δ^2)
    (g : ι → Blocks (P.polynomial.law.eta/4))
    (cover : ∀ j, (g j).Covers (fun i => P.polynomial.law.tail i 2 j) c b t) :
    avg P.p (fun j =>
      let h := fun i => P.polynomial.law.tail i 2 j
      markBound h a c b t + (g j).gain h c b t) - δ ≤
      ∑ i ∈ range t, reward P a i := by
  let L := P.polynomial.law
  let h := fun j i => L.tail i 2 j
  apply blocks_of_mean P a δ c b t lt side hc hb hδ cost g
    (fun j => markBound (h j) a c b t) _ cover
  rw [mean_mark P.pmass]
  have mon : Monotone (fun i => avg P.p (L.tail i 2)) := by
    intro i k ik
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mono L j ik) (P.ppos j)
  exact clipped _ a c b t mon hc hb lt side

end
end RadiusHistory.AuxDebit
#print axioms RadiusHistory.AuxDebit.two_blocks

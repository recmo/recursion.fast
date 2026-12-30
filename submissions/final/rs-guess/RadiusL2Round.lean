import RadiusL2Excess

namespace RadiusL2
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {b : ℝ}

structure Round (p : ι → ℝ) where
  low : Finset ι
  high : Finset ι
  sub : low ⊆ high
  small : (high \ low).card ≤ 1
  rate : ℝ
  pos : 0 ≤ rate
  lt : rate < 1
  mean : ∀ i, p i = (1-rate)*(if i ∈ low then 1 else 0) + rate*(if i ∈ high then 1 else 0)

def Prefix.round (P : Prefix univ w b) : Round P.p := by
  let L := univ.filter fun i => P.p i = 1
  let H := univ.filter fun i => 0 < P.p i
  have singleton (j) (hj : j ∈ H \ L) : 0 < P.p j ∧ P.p j < 1 := by
    simp [H,L] at hj
    exact ⟨hj.1,lt_of_le_of_ne (P.bound j (mem_univ _)).2 hj.2⟩
  have unique (i) (hi : i ∈ H \ L) (j) (hj : j ∈ H \ L) : i = j :=
    P.single i (mem_univ _) (singleton i hi).1 (singleton i hi).2
      j (mem_univ _) (singleton j hj).1 (singleton j hj).2
  let q := ∑ i ∈ H \ L, P.p i
  have eq (i) (hi : i ∈ H \ L) : q = P.p i :=
    sum_eq_single_of_mem i hi (fun j hj h => (h (unique j hj i hi)).elim)
  refine ⟨L,H,?_,card_le_one.mpr unique,q,?_,?_,?_⟩
  · intro j hj
    simp only [L,mem_filter] at hj
    simp [H,hj.2]
  · exact sum_nonneg fun j _ => (P.bound j (mem_univ _)).1
  · by_cases ne : (H \ L).Nonempty
    · obtain ⟨i,hi⟩ := ne
      exact (eq i hi).trans_lt (singleton i hi).2
    · simp [q,not_nonempty_iff_eq_empty.mp ne]
  · intro i
    by_cases h : i ∈ L
    · have hp := (mem_filter.mp h).2
      have hh : i ∈ H := by simp [H,hp]
      simp [h,hh,hp]
    · by_cases a : i ∈ H
      · simp [h,a,eq i (mem_sdiff.mpr ⟨a,h⟩)]
      · have z : P.p i = 0 := le_antisymm (not_lt.mp fun hi => a (mem_filter.mpr
          ⟨mem_univ _,hi⟩)) (P.bound i (mem_univ _)).1
        simp [h,a,z]

namespace Round
omit [Fintype ι]
variable {p : ι → ℝ} (R : Round p)

def mix (x y : ℝ) := (1-R.rate)*x + R.rate*y

theorem counts (S : Finset ι) :
    ∑ i ∈ S, p i = R.mix (S ∩ R.low).card (S ∩ R.high).card := by
  simp_rw [R.mean]
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have e (D : Finset ι) : (∑ i ∈ S, if i ∈ D then (1:ℝ) else 0) = (S ∩ D).card := by
    rw [← sum_filter,show S.filter (· ∈ D) = S ∩ D by ext; simp]
    simp
  rw [e,e,mix]

theorem adjacent (S : Finset ι) :
    (S ∩ R.low).card ≤ (S ∩ R.high).card ∧ (S ∩ R.high).card ≤ (S ∩ R.low).card+1 := by
  have sub : S ∩ R.low ⊆ S ∩ R.high := inter_subset_inter (Subset.refl _) R.sub
  have diff : (S ∩ R.high) \ (S ∩ R.low) ⊆ R.high \ R.low := by
    intro i hi
    obtain ⟨h,n⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun e => n (mem_inter.mpr ⟨(mem_inter.mp h).1,e⟩)⟩
  have h := (card_le_card diff).trans R.small
  rw [card_sdiff_of_subset sub] at h
  exact ⟨card_le_card sub,by omega⟩

theorem floor (S : Finset ι) (k : ℕ) (hk : k ≤ ∑ i ∈ S, p i) :
    k ≤ (S ∩ R.low).card := by
  have upper : ((S ∩ R.high).card:ℝ) ≤ (S ∩ R.low).card + 1 := by exact_mod_cast (R.adjacent S).2
  rw [R.counts S,mix] at hk
  by_contra! h
  have e : ((S ∩ R.low).card:ℝ)+1 ≤ k := by exact_mod_cast h
  linarith only [e,hk,R.lt,mul_le_mul_of_nonneg_left upper R.pos]

theorem excess (S : Finset ι) (k : ℕ) :
    max 0 ((∑ i ∈ S, p i)-k) =
      R.mix (max 0 (((S ∩ R.low).card:ℝ)-k)) (max 0 (((S ∩ R.high).card:ℝ)-k)) := by
  rw [R.counts S,mix,mix]
  have e := R.adjacent S
  by_cases h : k ≤ (S ∩ R.low).card
  · have l : 0 ≤ ((S ∩ R.low).card:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast h)
    have u : 0 ≤ ((S ∩ R.high).card:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast h.trans e.1)
    rw [max_eq_right l,max_eq_right u,max_eq_right]
    · ring
    · linarith only [mul_nonneg (sub_nonneg.mpr R.lt.le) l,mul_nonneg R.pos u]
  · have l : ((S ∩ R.low).card:ℝ)-k ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_ge h)
    have u : ((S ∩ R.high).card:ℝ)-k ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (show
        (S ∩ R.high).card ≤ k by omega))
    rw [max_eq_left l,max_eq_left u,max_eq_left]
    · ring
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr R.lt.le) l,
        mul_nonpos_of_nonneg_of_nonpos R.pos u]

end Round
end
end RadiusL2
#print axioms RadiusL2.Round.excess

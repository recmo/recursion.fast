import RadiusL2Prefix

namespace RadiusL2
open Finset
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype ι] (s : α → Finset ι)

def hits (A : Finset α) (j : ι) := ∑ u ∈ A, if j ∈ s u then (1:ℝ) else 0
def count (p : ι → ℝ) (u : α) := ∑ j ∈ s u, p j
def width (p : ι → ℝ) := ∑ j, p j

theorem swap (A : Finset α) (p : ι → ℝ) :
    ∑ j, hits s A j*p j = ∑ u ∈ A, count s p u := by
  simp only [hits,sum_mul,ite_mul,one_mul,zero_mul,count]
  rw [sum_comm]
  simp

structure Selection (b : ℝ) where
  A : Finset α
  ne : A.Nonempty
  chosen : Prefix univ (hits s A) (A.card*b)
  optimal : ∀ (T : Finset α) (p : ι → ℝ), (∀ j, p j ∈ Set.Icc (0:ℝ) 1) →
    T.card*b ≤ ∑ u ∈ T, count s p u →
    T.card * width chosen.p ^ 4 ≤ (A.card:ℝ) * width p ^ 4

variable {s} {b : ℝ}

theorem count_le (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (u : α) :
    count s p u ≤ width p :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hp j)

theorem width_ge {A : Finset α} (ha : A.Nonempty)
    (P : Prefix univ (hits s A) (A.card*b)) : b ≤ width P.p := by
  have pos : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  have le : ∑ u ∈ A, count s P.p u ≤ ∑ _u ∈ A, width P.p :=
    sum_le_sum fun u _ => count_le _ (fun j => (P.bound j (mem_univ _)).1) u
  rw [← swap,P.total,sum_const,nsmul_eq_mul] at le
  exact (mul_le_mul_iff_right₀ pos).mp le

variable [Fintype α]

theorem select (ha : Nonempty α) (hb : 0 < b) {m : ℕ} (hm : b ≤ m)
    (size : ∀ u, (s u).card = m) : Nonempty (Selection s b) := by
  let T := {A : Finset α // A.Nonempty}
  have witnesses (a : T) : Nonempty (Prefix univ (hits s a.val) (a.val.card*b)) := by
    have pos := card_pos.mpr a.property
    apply greedy _ _ _ (by positivity)
    have t := swap s a.val (fun _ => 1)
    simp only [count,size,mul_one,sum_const,nsmul_eq_mul] at t
    rw [t]
    exact mul_le_mul_of_nonneg_left (by simpa using hm) (by positivity)
  let q (a : T) := (witnesses a).some
  let score (a : T) := (a.val.card:ℝ)/(width (q a).p)^4
  let all : T := ⟨univ,univ_nonempty⟩
  obtain ⟨a,_,maximal⟩ := (univ : Finset T).exists_max_image score ⟨all,mem_univ _⟩
  refine ⟨⟨a.val,a.property,q a,?_⟩⟩
  intro B x box total
  by_cases ne : B.Nonempty
  · let c : T := ⟨B,ne⟩
    have le := maximal c (mem_univ _)
    have wa := hb.trans_le (width_ge a.property (q a))
    have wc := hb.trans_le (width_ge c.property (q c))
    have compare := (div_le_div_iff₀ (pow_pos wc 4) (pow_pos wa 4)).mp le
    have sm : width (q c).p ≤ width x :=
      (q c).minimal x (fun j _ => box j) (by rw [swap]; exact total)
    exact compare.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wc.le sm _) (by positivity))
  · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero,zero_mul]
    positivity

end
end RadiusL2
#print axioms RadiusL2.select

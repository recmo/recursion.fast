import PackedJointPlan
open private Lvm6.Balanced.PackedTable.outside from PackedCompletion

namespace Packed674.Machine
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table PackedTable LatePoint Adaptive.DensePruning Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
set_option linter.constructorNameAsVariable false
attribute [local irreducible] three PackedTable.projected keys

-- #901 BalancedProof0, using the three ragged domain equivalences.
theorem repeat_scale (n r : Nat) (hn : n ≤ 2^23) (S : Type) [Fintype S]
    (hs : Fintype.card S = 2^64) :
    Fintype.card {w : Fin n → S // Repeats r w} * 2^(18*r) ≤ Fintype.card S ^ n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(46*r) by positivity)
  rw [Nat.mul_assoc, show (2:Nat)^(18*r) * 2^(46*r) = Fintype.card S ^ r by
    rw [hs, ← pow_add, ← pow_mul, ← Nat.add_mul]]
  apply (repeat_count n r S).trans
  rw [Nat.mul_comm (Fintype.card S ^ n)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.pow_le_pow_left hn r)
    (Nat.pow_le_pow_left hn r)).trans (by rw [← pow_mul, ← pow_add, ← Nat.add_mul]))

def multiSetAt (r : Nat) (l : Fin 3) : Finset (Block l []) :=
  univ.filter fun z => Repeats r (iid l z)

theorem multi_count (r : Nat) (l : Fin 3) :
    (multiSetAt r l).card * 2^(18*r) ≤ Fintype.card (Block l []) := by
  let eqv : Word ≃ Coordinate := ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩
  let _ : Fintype Word := Fintype.ofEquiv Coordinate eqv.symm
  have hw : Fintype.card Word = 2^64 := (Fintype.card_congr eqv).trans (Fintype.card_fin _)
  have h := repeat_scale (domainSize l) r (by fin_cases l <;> decide) Word hw
  have e := Equiv.subtypeEquiv (iid l)
    (p := fun z => Repeats r (iid l z)) (q := fun w => Repeats r w) (fun _ => Iff.rfl)
  rw [multiSetAt,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr (iid l),
    Fintype.card_fun,Fintype.card_fin]
  exact h

theorem three_scale (r : Nat) (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L))
    (ha : a.card * 2^(18*r) ≤ Fintype.card (Block 0 L))
    (hb : b.card * 2^(18*r) ≤ Fintype.card (Block 1 L))
    (hc : c.card * 2^(18*r) ≤ Fintype.card (Block 2 L)) :
    (three L a b c).card * 2^(18*r) ≤ 3 * Fintype.card (Completion L) := by
  unfold three
  refine le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have z := Nat.mul_le_mul_right (Fintype.card (Block 1 L) * Fintype.card (Block 2 L)) ha
  have o := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 2 L)) hb
  have t := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 1 L)) hc
  convert Nat.add_le_add (Nat.add_le_add z o) t using 1 <;> ring

theorem rare_scale (r : Nat) {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^(18*r) ≤ 3 * Fintype.card α) :
    (∑ z, if z ∈ s then (1:ℝ≥0) else 0) / Fintype.card α ≤ (3 / 2^(18*r)) := by
  have hq : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
    div_le_div_iff₀ hq (by positivity)]
  exact_mod_cast h

theorem projected_scale (r : Nat) (L : Log) (s : Finset (Completion L))
    (h : s.card * 2^(18*r) ≤ 3 * Fintype.card (Completion L)) :
    (∑ u : Assignment keys, if PackedTable.projected L u ∈ s then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (3 / 2^(18*r)) := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm,← div_le_iff₀ hp]
  have hh := uniform_projection L (fun z => if z ∈ s then 1 else 0)
  exact hh.le.trans (rare_scale r s h)

def multi (r : Nat) (u : Assignment keys) : Prop :=
  PackedTable.projected [] u ∈ three [] (multiSetAt r 0) (multiSetAt r 1) (multiSetAt r 2)

theorem fewer (r : Nat) {u : Assignment keys} (h : ¬ multi r u) (l : Fin 3) :
    ¬ Repeats r (coordinates u l) := by
  intro hr
  exact Lvm6.Balanced.PackedTable.outside (PackedTable.projected [] u) (multiSetAt r) h l
    (mem_filter.mpr ⟨mem_univ _,hr⟩)

theorem multi_bound (r : Nat) :
    (∑ u : Assignment keys, if multi r u then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (3 / 2^(18*r)) := by
  have h := three_scale r [] (multiSetAt r 0) (multiSetAt r 1) (multiSetAt r 2)
    (multi_count r 0) (multi_count r 1) (multi_count r 2)
  refine le_trans ?_ (projected_scale r [] _ h)
  apply sum_le_sum
  intro u _
  by_cases hu : multi r u
  · rw [ite_eq_left hu,ite_eq_left (show PackedTable.projected [] u ∈ _ from hu)]
  · rw [ite_eq_right hu,ite_eq_right (show PackedTable.projected [] u ∉ _ from hu)]


theorem few_redundant {n r : Nat} {S : Type} (x : Fin n → S) (h : ¬ Repeats r x) :
    (redundant x).card < r := by
  by_contra! hlarge
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥(redundant x) by
      simpa only [Fintype.card_fin,Fintype.card_coe] using hlarge)
  have ex (i : Fin r) := (mem_filter.mp (a i).property).2
  choose b hb using ex
  exact h ⟨fun i => (a i).val,b,fun _ _ he => a.injective (Subtype.ext he),hb⟩

theorem fewer_card (r : Nat) {u : Assignment keys} (h : ¬ multi r u) (l : Fin 3) :
    (redundant (coordinates u l)).card < r := by
  exact few_redundant _ (fewer r h l)

def maskLimit (u : Assignment keys) : Nat := if multi 2 u then 32768 else if multi 1 u then 2 else 1

theorem choices_le {u : Assignment keys} (l : Fin 3) (hr : ¬ Repeats 16 (coordinates u l)) :
    (Charts.choices (coordinates u l)).card ≤ maskLimit u := by
  unfold maskLimit
  split
  · exact Charts.bound _ hr
  next h2 =>
    rw [Charts.choices,card_powerset]
    split
    · exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (fewer_card 2 h2 l))
    next h1 => rw [show (redundant (coordinates u l)).card = 0 by
                    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (fewer_card 1 h1 l)),pow_zero]

end
end Packed674.Machine

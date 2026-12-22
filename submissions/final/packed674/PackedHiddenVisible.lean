import PackedHiddenLayer

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table Layer BEEP
open HiddenCount (Domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
attribute [local irreducible] keys Table.complete coordinates sites

variable {a : Packet} {L : Log} {π : Proof}

theorem three_failures {α : Type} [Fintype α] (X Y Z W : α → Prop)
    (b : Nat) (x : (univ.filter fun u => ¬ X u).card * b ≤ Fintype.card α)
    (y : (univ.filter fun u => ¬ Y u).card * b ≤ Fintype.card α)
    (z : (univ.filter fun u => ¬ Z u).card * b ≤ Fintype.card α)
    (all : ∀ u, X u → Y u → Z u → W u) :
    (univ.filter fun u => ¬ W u).card * b ≤ 3 * Fintype.card α := by
  let A := univ.filter fun u => ¬ X u
  let B := univ.filter fun u => ¬ Y u
  let C := univ.filter fun u => ¬ Z u
  have sub : (univ.filter fun u => ¬ W u) ⊆ A ∪ B ∪ C := by
    intro u hu
    by_contra miss
    simp only [A,B,C,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at miss
    exact (mem_filter.mp hu).2 (all u miss.1.1 miss.1.2 miss.2)
  have size := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact (Nat.add_le_add (Nat.add_le_add x y) z).trans (by omega)

theorem visible_count (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (univ.filter fun u : Assignment keys => ¬ Visible e (Table.complete L u)).card * 2^528 ≤
      3 * Fintype.card (Assignment keys) := by
  exact three_failures _ _ _ _ _ (last_hidden_count e h guard)
    (middle_hidden_count e h guard) (first_hidden_count e h guard) (fun _ x y z => ⟨x,y,z⟩)

theorem visible_average (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (∑ u : Assignment keys, if Visible e (Table.complete L u) then (0 : ℝ≥0) else 1) /
      Fintype.card (Assignment keys) ≤ 3 / 2^528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  simp only [← ite_not (Visible e _) (1 : ℝ≥0) 0]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast visible_count e h guard

end
end Packed674.Machine.Packet

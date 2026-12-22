import PackedHiddenVisible
import PackedMaskOutside

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset PackedTable Table
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
attribute [local irreducible] keys Table.complete coordinates Plans.value risk

variable {a : Packet} {L : Log} {π : Proof}

theorem visible_loss (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    lossOf (univ.filter fun u : Assignment keys => ¬ Visible e (Table.complete L u)) ≤
      3 / 2^528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [lossOf,div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast visible_count e h guard

theorem plans_visible (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) (p : Plans)
    (budget : Plans.value p L + risk L + 3 / 2^528 < 1) :
    ∃ u : Assignment keys, Visible e (Table.complete L u) ∧
      (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k) := by
  obtain ⟨u,miss,live,good⟩ := plans_outside p L _
    (lt_of_le_of_lt (add_le_add_right (visible_loss e h guard) _) budget)
  exact ⟨u,of_not_not fun bad => miss (mem_filter.mpr ⟨mem_univ _,bad⟩),live,good⟩

end
end Packed674.Machine.Packet

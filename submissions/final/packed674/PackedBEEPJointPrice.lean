import PackedBEEPConflictPrice
import PackedLift

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath Layer
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

theorem density_window {n : Nat} {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (proj : (Fin n → E2) → α) (bad : Finset α)
    (pad : (Fin n → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin n → E2)) :
    density (window proj bad) ≤ density bad := by
  have pos : 0 < Fintype.card α := Nat.pos_of_mul_pos_right
    (by rw [size]; exact Fintype.card_pos : 0 < Fintype.card α * Fintype.card β)
  have h : (window proj bad).card ≤ (bad ×ˢ (univ : Finset β)).card :=
    card_le_card_of_injOn _ (fun x hx => mem_product.mpr ⟨(window_mem _ _ _).mp hx,mem_univ _⟩) inj.injOn
  rw [card_product,card_univ] at h
  rw [density,density,div_le_div_iff₀ (by positivity) (by exact_mod_cast pos)]
  have he := Nat.mul_le_mul_right (Fintype.card α) h
  rw [mul_assoc,mul_comm (Fintype.card β),size] at he
  exact_mod_cast he

variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

def jointWindow (Q : Wd E2 (univ.image x).card 4) (A : Nat) :=
  seedWindow x Q A ∪ window fullProbes (conflicts x data)

theorem joint_card (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (Q : Wd E2 (univ.image x).card 4) (A : Nat) (ha : agreement k ≤ A) :
    (jointWindow x data Q A).card * 2^128 ≤ Wire.seedPrice (tree k) * (2^128)^30 := by
  have rate : density (jointWindow x data Q A) ≤ ProbePath.reserve (Wire.seedPrice (tree k)) := by
    obtain ⟨big,size⟩ := dimensions x hr
    refine (union_density _ _).trans ((add_le_add ?_ (conflict_rate x data hm hr)).trans (spare k))
    exact (density_window _ _ _ (pack_inj 3 6) (pack_card 3 6).symm).trans
      (path_bound _ _ _ _ big size (path_valid k) (path_lists x hm _ (by decide) Q A ha))
  rw [density,ProbePath.reserve,Fintype.card_fun,Fintype.card_fin,card_E2,
    div_le_div_iff₀ (by positivity) (by positivity)] at rate
  exact_mod_cast rate

end
end Packed674.BEEP

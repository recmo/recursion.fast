import PackedHiddenCount
import PackedSites

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table LatePoint Layer
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
attribute [local irreducible] keys PackedTable.projected

namespace HiddenCount

abbrev Domain := Assignment keys

def owns (k : Fin 3) (a : ↥keys) : Prop := ∃ g : HiddenGroup k [], groupKey g = a

def exchange (k : Fin 3) (u v : Domain) : Domain := fun a => if owns k a then v a else u a

theorem twice (k : Fin 3) (u v : Domain) : exchange k (exchange k u v) (exchange k v u) = u := by
  funext a
  by_cases h : owns k a <;> simp only [exchange,h,ite_false,ite_true]

theorem coordinates_ext (l : Fin 3) (L : Log) (u v : Domain)
    (h : ∀ g : HiddenGroup l [], u (groupKey g) = v (groupKey g)) :
    coordinates (Table.complete L u) l = coordinates (Table.complete L v) l := by
  unfold coordinates
  apply congrArg (iid l)
  funext g
  rw [block_projected,block_projected,Table.complete,Table.complete,h]

theorem here (k : Fin 3) (L : Log) (u v : Domain) :
    coordinates (Table.complete L (exchange k u v)) k = coordinates (Table.complete L v) k :=
  coordinates_ext _ _ _ _ fun g => ite_eq_left (show owns k (groupKey g) from ⟨g,rfl⟩)

theorem elsewhere (k : Fin 3) (L : Log) (u v : Domain) (l : Fin 3) (ne : l ≠ k) :
    coordinates (Table.complete L (exchange k u v)) l = coordinates (Table.complete L u) l := by
  apply coordinates_ext
  intro g
  exact ite_eq_right (show ¬owns k (groupKey g) from fun ⟨_,eq⟩ => ne (group_level eq).symm)

-- Exchange the tested layer with an independent assignment. The other
-- layers still determine the same target polynomial after this swap.
theorem conditional {α : Type} [Fintype α] [Nonempty α] (swap : α → α → α)
    (undo : ∀ u v, swap (swap u v) (swap v u) = u) (A : Finset α) (B : α → Finset α)
    (b : Nat) (hb : ∀ u, (B u).card * b ≤ Fintype.card α)
    (h : ∀ u ∈ A, ∀ v, swap v u ∈ B (swap u v)) :
    A.card * b ≤ Fintype.card α := by
  let f : (↥A × α) → (Σ u, ↥(B u)) :=
    fun p => ⟨swap p.1.val p.2,swap p.2 p.1.val,h _ p.1.property p.2⟩
  let g : (Σ u, ↥(B u)) → α × α :=
    fun p => (swap p.1 p.2.val,swap p.2.val p.1)
  have fi : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨v,hv⟩,y⟩ he
    have e := congrArg g he
    simp only [g,f,undo,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rfl
  have cnt := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_coe] at cnt
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := α))
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ cnt).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun u _ => hb u)).trans (by rw [sum_const,card_univ,smul_eq_mul])

end HiddenCount
end
end Packed674.Machine

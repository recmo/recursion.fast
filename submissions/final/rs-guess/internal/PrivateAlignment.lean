import PrivateSegments

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks leftBlocks rightBlocks

def offsets : Nat → List Nat → List Nat
  | _, [] => []
  | off, n::ns => off :: offsets (off+n) ns

theorem sequential_of_offsets (off : Nat) (ds : List Block)
    (h : ds.map Block.offset = offsets off (ds.map Block.width)) : sequential off ds := by
  induction ds generalizing off with
  | nil => trivial
  | cons d ds ih =>
    simp only [List.map_cons,offsets,List.cons.injEq] at h
    exact ⟨h.1,ih _ h.2⟩

theorem both_sequential : sequential 0 leftBlocks ∧ sequential 23 rightBlocks := by
  constructor
  · apply sequential_of_offsets
    rw [leftBlocks,List.map_take,List.map_take,physical_layout.1,physical_layout.2.1]
    rfl
  · apply sequential_of_offsets
    rw [rightBlocks,List.map_drop,List.map_drop,physical_layout.1,physical_layout.2.1]
    rfl

theorem left_aligned (r : Output) (h : Shape (decodeEnd r)) :
    aligned r.link 0 ((decodeEnd r).weights.take 15) ((decodeEnd r).point.take 23) := by
  obtain ⟨_,_,_,hp,hw,_⟩ := h
  intro i hi
  rw [List.length_take,hp] at hi
  have lt : i < 23 := by omega
  constructor
  · rw [Nat.zero_add,toE2_getD]
    simp only [decodeEnd,List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left lt]
  · rw [List.head?_drop,List.getElem?_take,Nat.zero_add,weightAt]
    by_cases b : i < 15
    · have le : i < r.link.weights.length := by simpa [decodeEnd] using
        (show i < (decodeEnd r).weights.length by omega)
      simp [decodeEnd,b,List.getD_eq_getElem?_getD,le]
    · simp [b,show ¬ 23 ≤ i by omega]

theorem right_aligned (r : Output) (h : Shape (decodeEnd r)) :
    aligned r.link 23 ((decodeEnd r).weights.drop 15) (decodeEnd r).ry := by
  obtain ⟨_,hr,_,_,hw,drop⟩ := h
  intro i hi
  rw [hr] at hi
  constructor
  · rw [← drop,toE2_getD]
    simp only [decodeEnd,List.getD_eq_getElem?_getD,List.getElem?_drop]
  · rw [List.head?_drop,List.getElem?_drop,weightAt,ite_eq_right (by omega)]
    by_cases b : i < 15
    · have le : 15+i < r.link.weights.length := by simpa [decodeEnd] using
        (show 15+i < (decodeEnd r).weights.length by omega)
      rw [ite_eq_left (by omega),show 23+i-8 = 15+i by omega]
      simp [decodeEnd,List.getD_eq_getElem?_getD,le]
    · rw [ite_eq_right (by omega),List.getElem?_eq_none (by omega)]
      rfl

end
end Packed674.Shared.PrivateGrid

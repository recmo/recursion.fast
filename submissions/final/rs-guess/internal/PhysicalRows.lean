import PrivateRows

namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def rowOf (b : Block) (m : Nat) : ProductRow :=
  let u := Algebra.rest m
  ⟨b.addr.getD (m-u) 0,b.addr.getD u 0,b.addr.getD m 0⟩

def rowList (b : Block) :=
  ((List.range b.addr.size).filter (fun m => Algebra.rest m != 0)).map (rowOf b)

def physical := blocks.toList.flatMap rowList

def inside (r : ProductRow) : Bool :=
  [r.left,r.right,r.out].all fun i => accStart ≤ i && i+1 < 247837

-- Check the contiguous address lists once. The proof below shows the
-- three lookups for every product row fall in those checked tails.
private theorem addresses : blocks.toList.all (fun b =>
    b.addr.size ≤ 256 && (b.addr.toList.drop 1).all
      (fun a => accStart ≤ a && a+1 < 247837)) = true := by decide +kernel

theorem physical_check : physical.length = 974 ∧ physical.all inside = true := by
  constructor
  · have eq : physical.map ProductRow.out = blocks.toList.flatMap allocated := by
      simp only [physical, List.map_flatMap, rowList, List.map_map]
      rfl
    have h := congrArg List.length (eq.trans Algebra.physical_layout.2.2.2)
    simpa only [List.length_map, List.length_range] using h
  · apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hr
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_filter,List.mem_range,bne_iff_ne] at hm
    have ha := List.all_eq_true.mp addresses b hb
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ha
    have pos : 0 < m := Nat.pos_of_ne_zero (fun e => hm.2 (by rw [e]; rfl))
    have lt := Algebra.rest_lt m pos (by omega)
    have safe (i : Nat) (lo : 0 < i) (hi : i < b.addr.size) :
        accStart ≤ b.addr.getD i 0 ∧ b.addr.getD i 0 + 1 < 247837 := by
      have mem : b.addr[i] ∈ b.addr.toList.drop 1 := by
        apply List.mem_iff_getElem.mpr
        refine ⟨i-1, by simp; omega, ?_⟩
        simp only [List.getElem_drop, show 1+(i-1) = i by omega]
        simp
      simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
        Option.getD_some] using ha.2 _ mem
    simp only [inside, rowOf, List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨safe _ (by omega) (by omega), safe _ (by omega) (by omega), safe _ pos hm.1, trivial⟩

theorem physical_contains (b : Block) (hb : b ∈ blocks.toList)
    (i : Nat) (hi : i < b.addr.size) (ne : Algebra.rest i ≠ 0) : rowOf b i ∈ physical := by
  refine List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨i,?_,rfl⟩⟩
  simp [hi,ne]

theorem row_fits (r : ProductRow) (h : inside r = true) (x : Nat) (hx : x < 1048576) :
    Fits (entries x r) := by
  simp [inside] at h
  intro e he
  simp only [entries,pairEntries,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  change e.o < 4 ∧ e.x < 1048576 ∧ e.y < 2097152
  rcases he with ((h|h)|(h|h))|(h|h) <;> subst e <;> simp only <;> omega

theorem list_fits (rs : List ProductRow) (h : rs.all inside = true) (x : Nat)
    (hx : x+rs.length ≤ 1048576) : Fits (rows x rs) := by
  induction rs generalizing x with
  | nil => simp [Fits,rows]
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.length_cons] at hx
    intro e he
    rcases List.mem_append.mp he with he|he
    · exact row_fits r h.1 x (by omega) e he
    · exact ih h.2 (x+1) (by omega) e he

theorem augment_fits {base : List EntT} (h : Fits base) : Fits (augment base physical) := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact move_fits h e he
  · exact list_fits physical physical_check.2 524288 (by rw [physical_check.1]; decide) e he

end Packed674.Columns14.Internal

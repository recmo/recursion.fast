import PackedFoldRow
import Subfield32Novel

namespace Packed674.BEEP
open Lvm Lvm6.Subfield32.Whir LeanVM.Parameters
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

def rootStep (rs : Array FK) (j : Nat) : Array FK :=
  rs.push (rs.toList.foldl (fun w r => w*w + r*w) ⟨(Lvm6.Subfield32.encode (2^j)).toUInt64⟩)

theorem roots_eq : roots16 = (List.range 16).foldl rootStep #[] := by
  simp only [roots16,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    ← Array.forIn_toList,List.forIn_pure_yield_eq_foldl,pure_bind]
  rfl

theorem root_spec (n : Nat) :
    let rs := (List.range n).foldl rootStep #[]
    rs.size = n ∧
    (∀ i, i < n → rs[i]!.toBF64 = vanishingAt i (basisVec i)) ∧
    ∀ z : FK, (rs.toList.foldl (fun w r => w*w+r*w) z).toBF64 = vanishingAt n z.toBF64 := by
  induction n with
  | zero => simp [vanishingAt]
  | succ n ih =>
    let rs := (List.range n).foldl rootStep #[]
    obtain ⟨size,read,ev⟩ := ih
    change ∀ z : FK, (rs.toList.foldl (fun w r => w*w+r*w) z).toBF64 = vanishingAt n z.toBF64 at ev
    let x : FK := ⟨(Lvm6.Subfield32.encode (2^n)).toUInt64⟩
    let r := rs.toList.foldl (fun w r => w*w+r*w) x
    have hr : r.toBF64 = vanishingAt n (basisVec n) := ev x
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (rs.push r).size = n+1 ∧ _
    refine ⟨by rw [Array.size_push,size],?_,?_⟩
    · intro i hi
      change (rs.push r)[i]!.toBF64 = _
      rw [getElem!_pos _ _ (by rw [Array.size_push,size]; exact hi),Array.getElem_push]
      by_cases h : i < n
      · rw [dite_eq_left (by rw [size]; exact h)]
        have hh := read i h
        rw [getElem!_pos _ _ (by rw [size]; exact h)] at hh
        exact hh
      · have : i = n := by omega
        subst i
        rw [dite_eq_right (by rw [size]; omega)]
        exact hr
    · intro z
      change ((rs.push r).toList.foldl (fun w r => w*w+r*w) z).toBF64 = _
      simp only [Array.toList_push,List.foldl_append,List.foldl_cons,List.foldl_nil,
        FK.toBF64_add,FK.toBF64_mul,hr,ev,vanishingAt_succ,pow_two]

end Packed674.BEEP

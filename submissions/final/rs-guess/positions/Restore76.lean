import Start76
import Sponge76View
import Child76Reduce

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.Node Lvm6.Node.Dep
open LeanVM.Parameters Packed674 Packed674.Shared
open Packed674.Unified Packed674.Unified.Terminal
open Packed674.Unified.Cost
open Symbolic Capture
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def clear (i : Nat) := i < publicStart+200 ∨ publicStart+512 ≤ i

def addSlot (ly : Lay) (ps : Array Nat) (slot start d n : Nat)
    (t : Slots) (i : Nat) :=
  let coeff := (coefficients ps[i]! d n).toArray
  (List.range' 0 2).foldl (fun (t : Slots) l =>
    t.insert (ly.wordK (pbC+slot+2*i+l)) (geometry.laneAt start+l,coeff)) t

def addSlots (ly : Lay) (ps : Array Nat) (slot start d n : Nat) (t : Slots) :=
  (List.range' 0 ps.size).foldl (addSlot ly ps slot start d n) t

theorem slots_def (ly : Lay) (pa pb : Array Nat) :
    slots ly pa pb = addSlots ly pb 400 (iopen+21+8+3*Replay.cfg.r) Replay.cfg.low Replay.cfg.nf
      (addSlots ly pa 200 (iopen+21) 15 7 {}) := by
  simp only [slots,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    pure_bind,Id.run_pure,Std.Legacy.Range.size,Nat.div_one,
    Nat.add_sub_cancel,Nat.sub_zero]
  rfl

theorem pub_alias {ly : Lay} (ok : aliases ly = true) :
    cellsAtRB ly pbC publicStart 1024 = true ∧ ly.one = oneAt := by
  simp only [aliases,Bool.and_eq_true,Placement.aligned,beq_iff_eq] at ok
  exact ⟨ok.1.1.1.1.2,ok.2.1.2⟩

theorem slots_read {ly : Lay} (ok : aliases ly = true)
    (ps : Array Nat) (slot start d n : Nat) (t : Slots)
    (lo : 200 ≤ slot) (hi : slot+2*ps.size ≤ 512) (y : Nat) (hy : clear y) :
    (addSlots ly ps slot start d n t)[y]? = t[y]? := by
  have one (u : Slots) (i : Nat) (h : i < ps.size) :
      (addSlot ly ps slot start d n u i)[y]? = u[y]? := by
    have ne (l : Nat) (hl : l < 2) : ly.wordK (pbC+slot+2*i+l) ≠ y := by
      have e := (cellsAtRB_sound (pub_alias ok).1 (slot+2*i+l) (by omega)).2
      rw [show pbC+slot+2*i+l = pbC+(slot+2*i+l) by omega,e]
      unfold clear at hy
      omega
    simp only [addSlot,List.range',List.foldl_cons,List.foldl_nil,Std.HashMap.getElem?_insert,
      beq_iff_eq,ite_eq_right (ne 0 (by decide)),ite_eq_right (ne 1 (by decide))]
  unfold addSlots
  generalize eq : List.range' 0 ps.size = xs
  have h : ∀ i ∈ xs, i < ps.size := by simp [← eq,List.mem_range']
  clear eq
  induction xs generalizing t with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons,ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)),one _ _ (h i List.mem_cons_self)]

theorem restored_read (s : Inputs) (v : Values) (w : Sparse.Memory) (i : Nat) (hi : 2^20 ≤ i) :
    restored s v w i = w (relocate i) := by
  have step (p : Plan) (z : Sparse.Memory) : Sparse.lift (inv v p) z i = z i := by
    simp [Sparse.lift,inv,image,show 1048576 ≤ i from hi,readStep,resolve,Symbolic.factor]
  rw [restored,step,step,step]
  rfl


def memory (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) (w : Sparse.Memory) :=
  words (Sparse.lift (inverse (columns ly a b (move small))) (restored s (values a b) w))

variable (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay)
    (q : Idx → E2) (f : ByteArray)
local notation "u" => memory s small a b ly (Capture.view q f)

theorem top_read (ok : aliases ly = true) (i : Nat) (hi : 2^20 ≤ i) (cl : clear i) :
    u i = FK.ofBF64 (Capture.view q f (relocate i)) := by
  have n₀ : (positions Auth.first a).size = 31 := by simp [positions,Auth.first]
  have n₁ : (positions Auth.second b).size = 20 := by simp [positions,Auth.second]
  have no : (slots ly (positions Auth.first a) (positions Auth.second b))[i]? = none := by
    rw [slots_def,slots_read ok _ _ _ _ _ _ (by decide) (by omega) i cl,
      slots_read ok _ _ _ _ _ _ (by decide) (by omega) i cl]
    simp
  have col : columns ly a b (move small) i = [(i,1)] := by
    simp [columns,no,move,show ¬ i < 786432 by omega]
  simp only [memory,words,Sparse.lift,inverse,col,List.map_cons,List.map_nil,List.sum_singleton,
    show (1 : FK).toBF64 = 1 by rfl,one_mul]
  exact congrArg FK.ofBF64 (restored_read _ _ _ _ hi)

theorem scalar_read (ok : aliases ly = true) : Sponge.readsScalar q u := by
  intro i h
  have off : Placement.trY = 1048576 ∧ Placement.sigY = 1114112 ∧ Placement.xsY = 1117184 ∧
      Placement.mdY = 1127936 ∧ publicStart = 1116160 := by decide
  have bounds := Sponge.scalar_bounds h
  have cond := h
  unfold Sponge.scalarAddress at cond
  have fixed : relocate i = i := by unfold relocate; split_ifs <;> omega
  rw [top_read _ _ _ _ _ _ _ ok i bounds.1 (by unfold clear; omega),fixed,Sponge.view_scalar q f h]

theorem one_read (ok : aliases ly = true) : u ly.one = 1 := by
  rw [(pub_alias ok).2,top_read _ _ _ _ _ _ _ ok oneAt (by decide)
    (Or.inr (by decide)),show relocate oneAt = oneAt by decide,view_one]
  rfl

end
end Trial.Entry.DynamicMatrix.Child

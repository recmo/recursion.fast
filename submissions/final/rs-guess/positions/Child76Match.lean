import Child76Suffix

-- Specialization of the generic terminal phases in SparsePack014.
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)


theorem positions_eq {M : Mem} {ds : Array Nat} {o : Open4Q}
    (matchPos : Auth.DrawsMatch M o ds)
    (bound : ∀ j < o.t, o.pd0 + j / o.per < plan.length)
    (fit : ∀ j < o.t, j % o.per * o.h + o.h ≤ 128) :
    (positions o ds).toList = (List.range o.t).map fun j =>
       posL6 plan (wsOf M) (o.pd0+j/o.per) (j%o.per*o.h) o.h := by
  apply List.ext_getElem (by simp [positions])
  intro i hi hj
  have lt : i < o.t := by simpa using hj
  have e := matchPos i lt
  rw [getElem!_pos _ _ (by simpa using hi)] at e
  rw [Array.getElem_toList,List.getElem_map,List.getElem_range,e]
  exact (Lvm6.Q.posL6_eq plan (wsOf M) _ _ _ _ fun n _ hn =>
    (testBit_drawN4 Auth.geometry.1 (Auth.size M) (bound i lt) (lt_of_lt_of_le hn (fit i lt))).symm).symm

theorem row0_eq : row0 = Auth.first := by rw [row0,Auth.schedule]; rfl
theorem row1_eq : row1 = Auth.second := by rw [row1,Auth.schedule]; rfl

theorem trace_positions {M : Mem} {a b : Array Nat} (tr : Child76.Trace M a b) :
    (positions Auth.first a).toList = ((List.range row0.t).map fun j =>
       posL6 plan (wsOf M) (row0.pd0+j/row0.per) (j%row0.per*row0.h) row0.h) ∧
    (positions Auth.second b).toList = ((List.range row1.t).map fun j =>
       posL6 plan (wsOf M) (row1.pd0+j/row1.per) (j%row1.per*row1.h) row1.h) := by
  rw [row0_eq,row1_eq]
  have fit : 1455 ≤ plan.length := by decide +kernel
  exact ⟨positions_eq tr.first (by simp only [Auth.first]; intros; omega)
    (by simp only [Auth.first]; intros; omega),
    positions_eq tr.second (by simp only [Auth.second]; intros; omega)
      (by simp only [Auth.second]; intros; omega)⟩

end Trial.Entry.Child76.Refine

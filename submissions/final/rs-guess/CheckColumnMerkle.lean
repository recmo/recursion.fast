import ColumnReader
import ColumnProgram

namespace Packed674.Columns14.Reader
open RecursionFast Lvm Packed674.Wire
set_option autoImplicit false

theorem leaf_width : Layer.first.leafQuerySize = 229 ∧
    Bip.sortTagLen 229 = 1 ∧ Bip.targetLenMchg 1 = 229 := by decide

theorem read_row {c next : Cursor} {row : ByteArray} (h : row14 c = some (row,next))
    (cs : Array (FE2 × FE2)) (poly : Array FE2) (x : Nat) :
    readRow .first cs poly x c = some (row,next) := by
  have hv : Layer.first.ValidRow row := row14_valid h
  simp [row14,guard] at h
  split at h <;> simp_all
  split at h <;> simp_all
  obtain ⟨rfl,rfl⟩ := h
  simp_all [readRow,guard]

theorem evidence {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {ps : List Nat} {rows out : Array Sample} {c : Cursor}
    (h : Evidence14 root L cs ps c rows out) (poly : Array FE2) :
    Evidence .first root L cs poly ps c rows out := by
  induction h with
  | done => exact .done
  | step point row opened _ ih => exact .step point (read_row row _ _ _) opened ih

#print axioms leaf_width
#print axioms evidence
#print axioms Input.resources
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem program_size : Lvm.X.sizeIR Input.terminal = 470699 := by decide +kernel
#print axioms program_size
end Packed674.Columns14.Reader

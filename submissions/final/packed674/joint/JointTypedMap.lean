import JointCircuitView

namespace Lvm6.NodeB
open LeanVM.Parameters Lvm6.Tower32 Lvm6.SPB
open Packed674.JointInner.Circuit
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

/-- Physical K-word implementing a typed address. Both signature windows
    use copy zero, both digest reads use the terminal joint trace row. -/
def jointV (w : ℕ) : Option ℕ :=
  if 190 * 2^11 ≤ w ∧ w < 190 * 2^11 + 1024 then
    some (479 * 2^11 + (w - 190 * 2^11))
  else if 96 * 2^12 ≤ w ∧ w < 121 * 2^12 then
    yAddr w
  else if 1536 * 2^10 ≤ w ∧ w < 1553 * 2^10 then
    xAddr w
  else vB w

/-- All Y cells of the joint view come from the committed stack. -/
def jointConst (_ : ℕ) : K := 0

theorem jointConst_eq_zero_of_not_Y {w : ℕ} (_ : ¬ (96 * 2 ^ 12 ≤ w ∧ w < 121 * 2 ^ 12)) :
    jointConst w = 0 := rfl

theorem jointV_lt {w i : ℕ} (h : jointV w = some i) : i < 2 ^ 20 := by
  have ht (idx : ℕ) : target idx ≤ 452 := by
    unfold target source
    split <;> omega
  have hy (x : ℕ) : outputRow x < 3328 := by
    have := ht (x / 2048 * 512 + x % 2048 - 1536)
    unfold outputRow
    split <;> omega
  have hx (x : ℕ) : xIndex (target x) < 1024 := by
    have := ht x
    unfold xIndex
    split <;> omega
  unfold jointV at h
  split_ifs at h
  · have := Option.some.inj h; omega
  · unfold yAddr at h
    dsimp only at h
    split at h <;> try contradiction
    have := Option.some.inj h; have := hy (w % 4096); omega
  · unfold xAddr at h
    split at h <;> try contradiction
    have := Option.some.inj h; have := hx (w % 1024); omega
  · exact vB_lt h

theorem jointView_eq_add (q32 : Stack) {w : ℕ} (hsp : 75 * 2 ^ 12 ≤ w) :
    view q32 w = (jointV w).elim 0 (unpackStack32 q32) + wViewB q32 w + jointConst w := by
  unfold view jointV jointConst
  dsimp only
  split_ifs
  · rw [wViewB_eq_zero_of_not_com _ (by omega), add_zero, add_zero]; rfl
  · rw [wViewB_eq_zero_of_not_com _ (by omega), add_zero, add_zero]
  · rw [wViewB_eq_zero_of_not_com _ (by omega), add_zero, add_zero]
  · rw [viewB_eq_vB_add q32 hsp, ksConstB_eq_zero_of_not_Y (by omega)]

end Lvm6.NodeB

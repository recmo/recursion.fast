import UnifiedMachine
import JointXCost

namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary Lvm6.Inner4Ary.XDesc
open Lvm6.FD Lvm.Nb Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open Packed674.JointInner.View (limit limit_ok)
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

/-- Count both projection branches even though only one runs. -/
theorem size : sizeIR decoder = 125742 ∧ sizeIR front = 49682 ∧
    sizeIR descent = 62604 ∧ sizeIR output = 13454 := by decide +kernel

theorem affine : (Packed674.JointInner.View.limit decoder).valid = true ∧
    (Packed674.JointInner.View.limit decoder).fixed = 242148429141830 ∧ (Packed674.JointInner.View.limit decoder).slope ≤ 2548 := by
  decide +kernel

theorem fuel (t : Nat) :
    Lvm.X.cost decoder t ≤ 2^48 - 2^36 - 1000 + 6000*t := by
  have h := limit_ok decoder affine.1 t
  rw [affine.2.1] at h
  exact h.trans (Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (affine.2.2.trans (by decide))))


open Lvm6.Subfield32.Static

theorem structural : WF decoder ∧ NoLoopT descent ∧ NoLoopT output := by
  rw [← wellFormed_iff, ← fixed_iff, ← fixed_iff]
  decide +kernel

private theorem fixed_out (p : XIR) (t : Nat) (h : NoLoopT p) : outs p t = outs p 0 := by
  induction p <;> simp_all [outs, NoLoopT]

theorem output_bound (t : Nat) : outs decoder t = 524290 ∧ outs decoder t ≤ outCap := by
  have h : hasOutF front = false ∧ hasOutF descent = false ∧ outs output 0 = 524290 := by
    decide +kernel
  simp only [decoder, outs, outs_zero front t h.1, outs_zero descent t h.2.1,
    fixed_out output t structural.2.2, h.2.2]
  decide

end Packed674.Unified.Machine

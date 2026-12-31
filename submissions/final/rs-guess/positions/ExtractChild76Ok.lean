import ExtractChild76Budget

namespace Packed674.ExtractChild76
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc
open Packed674.Unified (headerBytes)
open _root_.Trial.Replay (cfg)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

open Lvm6.Subfield32.Static
theorem size : sizeIR decoder = 135784 := by decide +kernel

theorem affine : (JointInner.View.limit decoder).valid = true ∧
    (JointInner.View.limit decoder).fixed = 119637409211582 ∧
    (JointInner.View.limit decoder).slope = 2548 := by decide +kernel

theorem child_ok : PublicMachine.ChildOk decoder where
  wf := structural.1
  bounds c π L s sz hq ht hs _ :=
    boundsOk_of_safe (.seq (front_safe c π L sz hq ht)
      (.seq (safe_of_noLoopT structural.2.1)
        (.seq (safe_of_noLoopT structural.2.2)
          (safe_of_noLoopT Unified.Machine.structural.2.2)))) structural.1 s hs
  cost t := by
    have h := JointInner.View.limit_ok decoder affine.1 t
    rw [affine.2.1,affine.2.2] at h
    omega
  outs t := by
    have h := (Unified.Machine.output_bound t).2
    simp only [Unified.Machine.decoder,outs] at h
    simp only [decoder,outs,outs_zero front t no_out.1,outs_zero descent t no_out.2.1,
      outs_zero (splitCols 256) t no_out.2.2,zero_add]
    omega

end Packed674.ExtractChild76

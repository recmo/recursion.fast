import PackedBEEPFrontCapture

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
open Lvm.FS Lvm.Replay

theorem read_front {x : Hdr} {pi : ByteArray} {tr : List NV} {target : FE2} {dot : Dot7}
    (reg : regChkB tiPure4 tiLeaf4Copy1 = true)
    (h : Front.frontClaim x pi tr = some ((target,dot),[])) :
    ∃ cl : FClaim, cl.v = target ∧ DotAgrees dot cl ∧ Ring.Claim.Mle 21 cl.dec := by
  obtain ⟨cl,_,facts⟩ := witness_observes x reg pi tr [] target dot h
  exact ⟨cl,facts⟩

end
end Packed674.BEEP

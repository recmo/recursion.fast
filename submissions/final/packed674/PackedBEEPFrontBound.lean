import PackedBEEPFrontStack

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Machine.Future Wire Lvm.Bip Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm.FS Lvm.Replay

theorem flag_reg (h : V.flagB = true) : regChkB tiPure4 tiLeaf4Copy1 = true := by
  simp only [V.flagB,Bool.and_eq_true] at h
  exact h.1.1.1.1.2

namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution}

theorem Run.bound (run : e.Run L c target initial eq) {x : Hdr} {pi : ByteArray} {tr : List NV}
    {dot : Dot7} (flag : V.flagB = true)
    (read : Front.frontClaim x pi tr = some ((target,dot),[]))
    (test : (projectWith dot eq == eq.required) = true) :
    ∃ cl : FClaim, frontWitness x pi tr = some ((cl,dot),[]) ∧ cl.v = target ∧ DotAgrees dot cl ∧ Ring.Claim.Mle 21 cl.dec ∧
      Ignores 15 (frontWeight (frontWord cl) eq.lambda.toE2) ∧
      projected e.first.block (frontWeight (frontWord cl) eq.lambda.toE2)
        (baseView e.middle.block e.last e.poly) = eq.required.toE2 := by
  obtain ⟨cl,captured,val,ok,mle⟩ := witness_observes x (flag_reg flag) pi tr [] target dot read
  exact ⟨cl,captured,val,ok,mle,front_ignores _ _,run.front ok mle test⟩

end Execution
end
end Packed674.BEEP

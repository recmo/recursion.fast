import PackedBEEPPureLayer
import PackedPolicy

namespace Packed674.Machine.Packet
open LeanVM.Protocol.Whir
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain Basis
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys} {vk c : Digest} {extra : Extras}
attribute [local irreducible] Early.event Early.result BEEP.select groupSeg laterMix firstMix rowsBefore

theorem Paid.pure_holds (h : Paid a L π vk c u extra) (roots : Roots a L)
    (recover₂ : PureRecover (roots.inputs u) L 2 a.exec.b a.exec.last
      (a.exec.finalWeight a.weight) (terminalPoly a.exec.poly) a.exec.request)
    (recover₁ : PureRecover (roots.inputs u) L 1 a.exec.a a.exec.middle.block
      (a.exec.middleWeight a.weight) (a.exec.middle.result 1 2 ((roots.inputs u).message 2 a.exec.last))
      a.exec.middle.request)
    (recover₀ : PureRecover (roots.inputs u) L 0 a.start a.exec.first.block
      a.weight (a.exec.first.result 0 1 ((roots.inputs u).message 1 a.exec.middle.block))
      a.exec.first.request) :
    Ring.Claim.Holds 21 a.cl.dec
      (fun v => stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)) (bitsToNat v)) := by
  let i := primary u
  let r := packedPolicies extra u i
  let p := policies (packedPolicies extra) u i
  have live : (book p L).failed = false := (h.live i).live
  have out := h.valid.run.pure_cascade (roots.inputs u) (front_ignores _ _) h.valid.projected
    h.valid.clean p p live live
    (by
      obtain ⟨_,_,folded⟩ := h.valid.run.last.fold
      rw [Inputs.message,folded.input]
      have post : r.mix 2 = laterMix u 1 2 (middleWeightAt u) := rfl
      exact h.valid.last_assigned r i post (h.points 0) (h.points 1) roots.last rfl)
    (by
      obtain ⟨_,_,folded,_⟩ := h.valid.run.middle.fold
      rw [Inputs.message,folded.input]
      have post : r.mix 1 = laterMix u 0 1 firstWeightAt := rfl
      exact h.valid.middle_assigned r i post (h.points 0) roots.middle rfl)
    recover₂ recover₁ recover₀
  have post : r.mix 0 = firstMix (Chain.messageAt 0 (coordinates u 0)) := rfl
  exact h.valid.stack r i roots.first rfl live post ((roots.inputs u).message 0 a.exec.first.block) rfl out.2.1

end
end Packed674.Machine.Packet

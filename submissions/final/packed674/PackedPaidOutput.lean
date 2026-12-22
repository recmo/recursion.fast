import PackedPaidTask
import PackedExtCascadeTerminal

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section

open Lvm6.CombinedCert Cascade Lvm6.Subfield32.Fast
namespace Packet
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}


attribute [local irreducible] Early.event Early.result BEEP.select groupSeg laterMix firstMix

theorem Paid.scheduled (h : Paid a L π vk c u extra) (e : Roots a L)
    (bd : Openings e extra) (vis : Visible e u) (r : Reader c π L) :
    Scheduled a r (e.inputs u) (e.index 0) (e.index 1) (e.index 2) := by
  let i := primary u
  let plan := policies (packedPolicies extra) u i
  let route := packedPolicies extra u i
  have live : (book plan L).failed = false := (h.live i).live
  refine ⟨e.first,e.middle,e.last,
    h.task e (h.last e) bd.last vis.last r e.last.successor rfl,
    h.task e (h.middle e) bd.middle vis.middle r e.middle.successor rfl,
    h.task e (h.first e) bd.first vis.first r e.first.successor rfl,
    ⟨plan,live,?_⟩,⟨plan,live,?_⟩⟩
  · obtain ⟨_,_,folded⟩ := h.valid.run.last.fold
    rw [Inputs.message,folded.input]
    have post : route.mix 2 = laterMix u 1 2 (middleWeightAt u) := rfl
    exact h.valid.last_assigned route i post (h.points 0) (h.points 1) e.last rfl
  · obtain ⟨_,_,folded,_⟩ := h.valid.run.middle.fold
    rw [Inputs.message,folded.input]
    have post : route.mix 1 = laterMix u 0 1 firstWeightAt := rfl
    exact h.valid.middle_assigned route i post (h.points 0) e.middle rfl

def Roots.witness (e : Roots a L) (u : Assignment keys) : Wit :=
  NodeB.witOfB (hdrView P17B (hdrBytesB a.front))
    (stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block)))

theorem Paid.output (h : Paid a L π vk c u extra) (e : Roots a L)
    (bd : Openings e extra) (vis : Visible e u) (dom : InDomFinal c π L) :
    decodeWit (semXIR (extractorInput c π L).toArray packedProgram
      (initStFinal (extractorInput c π L))).o.toList = some (e.witness u) := by
  have sched : ∀ r : Reader c π L, r.cutoff = L.length-1 →
      ∃ d j₀ j₁ j₂, Scheduled a r d j₀ j₁ j₂ ∧ d.message 0 a.exec.first.block =
        (e.inputs u).message 0 a.exec.first.block :=
    fun r _ => ⟨_,_,_,_,h.scheduled e bd vis r,rfl⟩
  have result := Cascade.output_witness (c := c) (a := a) (π := π) (L := L) h.valid dom.1 dom.2.1 dom.2.2 _ sched
  unfold packedProgram Roots.witness
  unfold crTape at result
  exact result

end Packet
end
end Packed674.Machine

import PackedHistoryLayers
import PackedBEEPNextMessage

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters Chain Layer
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {L : Log} {π : Proof} {a : Packet} {u : Assignment keys}
    {c : Digest} {r : Nat} {j : Fin L.length}

attribute [local irreducible] rowsBefore coordinates BEEP.select

theorem Valid.stack (h : a.Valid L π) (p : Routing u) (i : Fin (maskLimit u))
    (entry : RootEntry (tree 0) L a.initial.1 j) (cut : r = j.val+1)
    (live : (Future.book (Machine.schedule (demands (p.issue i))) L).failed = false)
    (route : p.mix 0 = firstMix (Chain.messageAt 0 (coordinates u 0)))
    (T : Tup E2 4)
    (chosen : BEEP.select (coordinates u 0) (rowsBefore L 0 r a.initial.1)
      a.exec.first.block.first.data.cs = T)
    (claim : a.weight T = a.start.2.1.toE2) :
    Ring.Claim.Holds 21 a.cl.dec (fun v => stackOf (stackPacked T) (bitsToNat v)) := by
  refine h.run.stack (cl := a.cl) rfl h.clean live T ?_ claim
  refine h.first_assigned p i (Chain.messageAt 0 (coordinates u 0)) route T ?_
  intro pre tail t eq hist tr
  obtain ⟨_,_,folded,_⟩ := h.run.first.fold
  rw [folded.input] at chosen
  exact (tr.messageAt h.clean (by decide) h.seeded h.before eq hist entry cut _
    (tr.first_samples h.clean h.view (by decide) h.seeded h.before h.pending)).trans chosen

end
end Packed674.Machine.Packet

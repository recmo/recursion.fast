import OpeningTrace76FirstIssued
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

open Opening76Domain
open Lvm6.Balanced.Table
open Machine.Charts (domain)
open _root_.Trial.Entry.Public
open _root_.Trial.Entry
open SwitchBatch (Decoded clOf expected)

variable {L t h : Log} {vk stmt st : Digest} {temp : Checked} {l : Layer} {u : Assignment keys}
    {d : Record76 L} {root : Digest} {a : Fin L.length} {pi : Proof}
attribute [local irreducible] keys maskLimit FirstBatch.Fits SwitchBatch.decoded


variable (grid : GridSource)

theorem middle_issued (valid : d.Valid temp vk stmt pi)
    (live : Live (scheduled vk temp.val grid) L u)
    (dec : Decoded vk stmt temp d (points u) .middle t st)
    (loc : laterPlaced d.u.mid L .middle d.u.j.next.1 st) :
    ChartsLive L (points u) .middle (fun p R => Later.issued (points u .middle)
      (Auth.data .middle (L.take (d.j.val+1)) d.u.j.next.1) (midWeight d.weight d.u.first d.u.d)
      d.u.j.target.toE2 .middle L p d.u.mid R) := by
  obtain ⟨h,start,here,link⟩ := loc
  have clean := live.safe.clean
  have mark := decoded_at clean dec start
  have hr := (clean_points live.good).2.2.2 Layer.middle
  refine ⟨chartPlan u .middle (scheduled vk temp.val grid),fun R _ => chart_live _ _ live R,?_⟩
  intro R mem
  have post := posted grid clean mark here.slot valid.root₁ hr mem
  have data := valid.blocks.mid.2.1
  let raw := Auth.data .middle (L.take (d.j.val+1)) d.u.j.next.1
  let s := Domain.initial (points u .middle) raw 6000 (midWeight d.weight d.u.first d.u.d)
    d.u.j.target.toE2 d.u.mid.first.data.cs R
  have exactPost : Posted L .middle h (issue (scheduled vk temp.val grid) u (Opening76Domain.slot u .middle R))
      (laterPulse (domain (points u .middle)) 1555 (6000+2) .middle (s,d.u.mid.first.data.cs)) := by
    unfold s
    rw [data]
    exact post
  have seedAss := middleAssigned live (seed_fixed vk temp.val grid (switchEvents vk temp.val (roundEvents (tests vk temp.val)))) d.u.mid valid.blocks.seed₁ valid.root₁.atRoot mem
  refine ⟨?_,?_⟩
  · rw [later_loss]
    exact seedAss
  exact later_assigned _ _ _ s .middle d.u.mid clean here link exactPost

end
end Trial.Entry.Opening.Trace.Route

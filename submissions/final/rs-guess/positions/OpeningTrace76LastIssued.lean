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

theorem last_issued (valid : d.Valid temp vk stmt pi)
    (live : Live (scheduled vk temp.val grid) L u)
    (dec : Decoded vk stmt temp d (points u) .last t st)
    (loc : laterPlaced d.u.last L .last d.u.k.next.1 st) :
    ChartsLive L (points u) .last (fun p R => Later.issued (points u .last)
      (Auth.data .last (L.take (d.k.val+1)) d.u.k.next.1) (lastWeight d.weight d.u.first d.u.mid d.u.d d.u.e)
      d.u.k.target.toE2 .last L p d.u.last R) := by
  obtain ⟨h,start,here,link⟩ := loc
  have clean := live.safe.clean
  have mark := decoded_at clean dec start
  have hr := (clean_points live.good).2.2.2 Layer.last
  refine ⟨chartPlan u .last (scheduled vk temp.val grid),fun R _ => chart_live _ _ live R,?_⟩
  intro R mem
  have post := posted grid clean mark here.slot valid.root₂ hr mem
  have data := valid.blocks.last.2.1
  let raw := Auth.data .last (L.take (d.k.val+1)) d.u.k.next.1
  let s := Domain.initial (points u .last) raw 590 (lastWeight d.weight d.u.first d.u.mid d.u.d d.u.e)
    d.u.k.target.toE2 d.u.last.first.data.cs R
  have exactPost : Posted L .last h (issue (scheduled vk temp.val grid) u (Opening76Domain.slot u .last R))
      (laterPulse (domain (points u .last)) 100 (590+2) .last (s,d.u.last.first.data.cs)) := by
    unfold s
    rw [data]
    exact post
  have seedAss := lastAssigned live (seed_fixed vk temp.val grid (switchEvents vk temp.val (roundEvents (tests vk temp.val)))) d.u.last valid.blocks.seed₂ valid.root₂.atRoot mem
  refine ⟨?_,?_⟩
  · rw [later_loss]
    exact seedAss
  exact later_assigned _ _ _ s .last d.u.last clean here link exactPost

end
end Trial.Entry.Opening.Trace.Route

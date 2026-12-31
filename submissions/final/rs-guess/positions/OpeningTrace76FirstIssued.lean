import OpeningTrace76RoundTests
import OpeningTrace76Loss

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

theorem decoded_at (clean : ¬FullBad L) (dec : Decoded vk stmt temp d (points u) l t st)
    (start : Track L h st) : Decoded vk stmt temp d (points u) l h st := by
  have cap : (digestBytes st ++ ByteArray.empty).size ≤ queryCap := by
    rw [ByteArray.append_empty,show (digestBytes st).size = 32 from st.size_toArray]; decide
  rwa [History.unique clean (start.atQuery cap) (dec.track.atQuery cap) rfl]

variable (grid : GridSource)

theorem first_issued (valid : d.Valid temp vk stmt pi)
    (live : Live (scheduled vk temp.val grid) L u)
    (dec : Decoded vk stmt temp d (points u) .first t st)
    (loc : d.u.first.placed L d.s.cap st) :
    ChartsLive L (points u) .first (fun p R => First.issued (points u .first)
      (Auth.data .first (L.take (d.i.val+1)) d.s.cap) d.weight
      (SwitchBatch.init stmt d).target.toE2 L p d.u.first R) := by
  obtain ⟨h,start,here⟩ := loc
  have clean := live.safe.clean
  have mark := decoded_at clean dec start
  have hr := (clean_points live.good).2.2.2 Layer.first
  have seed : SeedPlace L .first d.s.cap d.u.first.seed.query := by
    rw [valid.seed]; exact first_place valid.prefixOk
  refine ⟨chartPlan u .first (scheduled vk temp.val grid),fun R _ => chart_live _ _ live R,?_⟩
  intro R mem
  have post := posted grid clean mark here.slot valid.root₀ hr mem
  have data := valid.blocks.first.2.1
  let raw := Auth.data .first (L.take (d.i.val+1)) d.s.cap
  let s := Domain.initial (points u .first) raw 69000 d.weight
    (SwitchBatch.init stmt d).target.toE2 d.u.first.first.data.cs R
  have exactPost : Posted L .first h (issue (scheduled vk temp.val grid) u (Opening76Domain.slot u .first R))
      (firstPulse (domain (points u .first)) 24837 (69000+2) (s,d.u.first.first.data.cs)) := by
    unfold s
    rw [data]
    exact post
  have seedAss := firstAssigned live (seed_fixed vk temp.val grid (switchEvents vk temp.val (roundEvents (tests vk temp.val)))) d.u.first seed valid.root₀.atRoot mem
  refine ⟨?_,?_⟩
  · rw [first_loss]
    exact seedAss
  exact first_assigned _ _ _ s d.u.first clean here exactPost

end
end Trial.Entry.Opening.Trace.Route

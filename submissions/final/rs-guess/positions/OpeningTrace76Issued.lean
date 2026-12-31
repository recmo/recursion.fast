import OpeningTrace76MiddleIssued
import OpeningTrace76LastIssued
import SwitchBatch76Both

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
open _root_.Trial.Entry.Public
open _root_.Trial.Entry

variable {L : Log} {vk stmt : Digest} {temp : Checked} {u : Assignment keys}
    {d : Record76 L} {pi : Proof}
attribute [local irreducible] keys maskLimit FirstBatch.Fits SwitchBatch.decoded

theorem issued (grid : GridSource) (valid : d.Valid temp vk stmt pi)
    (live : Live (scheduled vk temp.val grid) L u) :
    d.u.Issued L (points u) d.s (Capture.target stmt d.f d.r) d.v d.i d.j d.k d.weight := by
  obtain ⟨g,w,x,y,read,run,p₀,p₁,pf,pm,pl,_⟩ := valid.chain
  obtain ⟨⟨_,f⟩,⟨_,m⟩,⟨_,l⟩⟩ := SwitchBatch.decode_chain valid live.safe read run p₀ p₁
  have fixed := switch_fixed vk temp.val grid (roundEvents (tests vk temp.val)) u (primary u)
  have both := SwitchBatch.both valid live.safe fixed
  exact ⟨first_issued grid valid live f pf,middle_issued grid valid live m pm,
    last_issued grid valid live l pl,both.1,both.2⟩

end
end Trial.Entry.Opening.Trace.Route

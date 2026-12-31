import FrontBatch76Clear
import Record76
import NodeFlow76

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674
open LeanVM.Parameters Lvm.E2V LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Packed674.BEEP Machine Machine.Future
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Packed674.Unified.Terminal Lvm6.Inner4Ary.Ty2 Lvm6.Whir Basis
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4 Lvm6.Node.Dep Lvm6.Node Lvm6.Q
open Trial.Entry.Opening.Trace.Route
open DynamicMatrix.Child
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

open Opening76Domain (Live points primary Events)
open Lvm6.Balanced.Table (Assignment)
attribute [local irreducible] Opening76Domain.keys Opening76Domain.maskLimit

variable {L : Log} {d : Record76 L} {e : Events} {z : Assignment Opening76Domain.keys}
    {vk c : Digest} {pi : Proof} {t : Checked}

noncomputable def Record76.witness (r : Record76 L) (X : Coordinates) :=
  Child76.stackWitness (Bridge.unpack (stackPacked (r.message X)))

theorem Record76.Valid.relation
    (valid : d.Valid t vk c pi)
    (live : Live e L z)
    (S : Submission) (hv : S.V = Vwith (program (some t))) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (flag : Lvm6.V.flagB = true)
    (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (ly : DynamicMatrix.Child.Ready s t.val small d.p.left d.p.right)
    (guard : Child76.guarded d.p.left d.p.right ly.val.val = true)
    (ok : aliases ly.val.val = true) (slots_ok : Child76.Refine.SlotsOk ly.val.val)
    (x : Lvm6.Hdr)
    (fixed : ∀ hist, hist.length = 37 → Grid.Prior76 L d.s.state hist →
      Grid.Fixed76 (Opening76Domain.base e z (primary z)) (Grid.sampleTest
        (Capture.front76 (stackPacked (d.message (points z))) (Transcript.head76 vk c)
          c x flag t d.p.left d.p.right s small ly))
        L hist Grid.privateGroups [] (Transcript.start d.s))
    (batch : FirstBatch.Fixed vk t.val (points z) (Opening76Domain.base e z (primary z)))
    (issued : d.u.Issued L (points z) d.s (Capture.target c d.f d.r) d.v d.i d.j d.k d.weight) :
    Rel (accV (program (some t)) vk) c (d.witness (points z)) := by
  obtain ⟨_,_,_,_,auth,draw,poly⟩ := valid.tail
  have eq := valid.blocks.recover live valid.root₀ valid.root₁ valid.root₂ auth draw poly
    valid.tests d.r valid.front issued
  obtain ⟨_,_,read,run⟩ := valid.batch
  have safe := FirstBatch.clear live.safe.clean live.safe.live batch valid.prefixOk valid.hdr
    valid.grid valid.cap read run valid.root₀.atRoot
  exact node_flow (some t) S hv hq gs ks flag t s small ly guard ok slots_ok
    (d.message (points z)) d.f x valid.hdr live.safe.clean live.safe.live valid.prefixOk
    valid.left valid.right valid.grid valid.cap valid.shape fixed d.u.answers d.v.eq.lambda.toE2 safe eq.1

end Trial.Entry.Public

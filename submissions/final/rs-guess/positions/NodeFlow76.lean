import OpeningTrace76Head
import GridStart76
import RecoverNode76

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

-- The equality tested by the public dispatcher is used at the same stack
-- selected by the opening recovery. All samples use one scheduled log.
theorem node_flow {vk c : Digest} {pi : Proof}
    (plan : Option Checked) (S : Submission)
    (hv : S.V = Vwith (program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (flag : Lvm6.V.flagB = true)
    (t : Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    {p : PrefixData} {initialData : Initial.Data}
    (ly : DynamicMatrix.Child.Ready s t.val small p.left p.right)
    (guard : Child76.guarded p.left p.right ly.val.val = true) (ok : aliases ly.val.val = true)
    (slots_ok : Child76.Refine.SlotsOk ly.val.val)
    (T : Tup E2 4) (f : ByteArray) (x : Lvm6.Hdr)
    (hdr : Transcript.front vk c (pi.extract 0 (pi.size-59)) = some f)
    {L : Log} {z : NS} {r : Capture.Result} {base : Dispatch} {X : Coordinates} {poly : DrawPoly}
    (clean : ¬FullBad L)
    (live : (book (Opening.Trace.Route.plan X poly base) L).failed = false)
    (hp : Initial.recover c pi L = some (p,initialData))
    (ha : p.left.size = 7) (hb : p.right.size = 4)
    (tr : Grid.Trace L f (Transcript.start initialData) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (cap : Capture.shared (DynamicMatrix.evaluate t.val p.left p.right) f z.acc.reverse = some (r,[]))
    (sizes : Capture.shape r)
    (fixed : ∀ hist, hist.length = 37 → Grid.Prior76 L initialData.state hist →
      Grid.Fixed76 base (Grid.sampleTest
        (Capture.front76 (stackPacked T) (Transcript.head76 vk c) c x flag t p.left p.right s small ly))
        L hist Grid.privateGroups [] (Transcript.start initialData))
    (v : ByteArray) (lambda : E2)
    (safe : (fun _ => lambda) ∉ mixLoss T (Bridge.placed (allTerms r)) (Capture.target c f r).toE2 v)
    (eq : firstBatch (Capture.target c f r).toE2 v lambda = frontWeight (Bridge.placed (allTerms r)) lambda T) :
    Rel (accV (program plan) vk) c (Child76.stackWitness (Bridge.unpack (stackPacked T))) := by
  obtain ⟨len,hist,n,prior⟩ := prior_grid hp
  have satisfied := Capture.LinkFold.accepted_close f c r T v lambda sizes safe eq
  have normalized : Capture.LinkFold.holds (stackPacked T) (Transcript.head76 vk c) c r
      (Capture.LinkFold.result r) := by
    simp only [Capture.LinkFold.holds,Capture.LinkFold.residual,Capture.scalarDefect,
      Transcript.known_head hdr] at satisfied ⊢
    exact satisfied
  have valid := Grid.sharedFinish76 (q := stackPacked T) (x := x) (c := c) (a := p.left) (b := p.right) (raw := f) (t := t) (f := overlay X poly base) clean live
    (Capture.front76 (stackPacked T) (Transcript.head76 vk c) c x flag t p.left p.right s small ly)
    tr (by rw [len]) prior (fixed_overlay X poly n (fixed hist n prior)) cap sizes normalized
  exact Child76.recover_node plan S hv hq gs ks ha hb t s small ly guard ok slots_ok
    (stackPacked T) (Transcript.head76 vk c) x (Transcript.head_words hdr).1 (Transcript.head_words hdr).2 valid

end Trial.Entry.Public

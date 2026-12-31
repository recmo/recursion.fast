import SwitchBatch76Source

-- Discharge the two switch premises of Sequence.Issued from the
-- accepted record and the assigned tests.
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

open Public
attribute [local irreducible] message BEEP.projected First.projected Machine.frozenPrefix
  Public.allTerms FirstBatch.Fits input earlyPoly project Columns14.mix Capture.target
  Capture.shared DynamicMatrix.evaluate

variable {L t h : Log} {a w : Cursor} {X : Coordinates} {vk stmt : Digest} {pi : Proof}
    {template : Checked} {base : Dispatch} {d : Record76 L} {n : Nat}

theorem both (ok : d.Valid template vk stmt pi) (safe : Safe X (polynomials X) base L)
    (fixed : Fixed vk template.val X base) :
    d.u.d.clear (d.u.first.projected d.weight)
      (earlyPoly X .first (L.take (d.j.val+1)) d.u.j.next d.u.d.high) ∧
    d.u.e.clear (BEEP.projected d.u.mid (midWeight d.weight d.u.first d.u.d))
      (earlyPoly X .middle (L.take (d.k.val+1)) d.u.k.next d.u.e.high) := by
  obtain ⟨g,w,x,y,read,run,p₀,p₁,_⟩ := ok.chain
  obtain ⟨u,root,start,len,empty⟩ := source ok safe.clean read run
  obtain ⟨a,t,n,fromStart,e⟩ := played (by decide) (safe.consistent .first) p₀ start len empty
  obtain ⟨next,nlen,nempty⟩ := e.next (by decide)
  obtain ⟨b,h,m,fromMiddle,f⟩ := played (by decide) (safe.consistent .middle) p₁ next nlen nempty
  have g' := (fromStart.trans (post_add t a x)).trans fromMiddle
  constructor
  · have prior₀ : prior .first X (clOf stmt d) t = initial stmt d := by
      simp only [prior,beq_self_eq_true,ite_true,root.first fromStart]
    have clear := e.clear (by decide) safe fixed (i := d.j) ok.root₁.atRoot (clOf stmt d)
      (fun _ _ eq => root.fits fromStart e.hist eq) (W := d.weight) prior₀
    rw [← ok.blocks.first.2.2.1,first_project] at clear
    exact clear
  · have prior₁ := middle_eq ok e (root.first g') fromMiddle
    have clear := f.clear (by decide) safe fixed (i := d.k) ok.root₂.atRoot (clOf stmt d)
      (fun _ _ eq => root.fits g' f.hist eq) (W := midWeight d.weight d.u.first d.u.d) prior₁
    rw [← ok.blocks.mid.2.2.1,mid_project] at clear
    exact clear

end
end Trial.Entry.Opening.Trace.Route.SwitchBatch

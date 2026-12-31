import Capture76
import OpeningLog76

namespace Trial.Entry.Capture
open RecursionFast Lvm Packed674
open Lvm6.V (NS)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 15000

def shape (r : Result) : Prop :=
  r.core.sp.1.point.length = 15 ∧ r.core.sp.2.point.length = 15 ∧
  r.core.wire.ry.length = 21 ∧ r.link.point.length = 44

theorem build_ok {m : Matrix} {proj : Project} {vk stmt : Digest}
    {a b : Array Nat} {f : ByteArray} {t : NS} {y : FE2} {test : Equation → Bool}
    (h : build m proj vk stmt a b f t = some (y,test)) :
    ∃ r, shared (m a b) f t.acc.reverse = some (r,[]) ∧
      shape r ∧ y = target stmt f r ∧
      ∀ e, test e = true ↔ e.alphas.size = 12 ∧ e.poly.size = 128 ∧ proj r e = e.required := by
  cases hs : shared (m a b) f t.acc.reverse with
  | none => simp [build,hs] at h
  | some value =>
    obtain ⟨r,events⟩ := value
    cases events with
    | cons => simp [build,hs] at h
    | nil =>
      by_cases good : shape r
      · have step := good
        unfold shape at step
        simp [build,hs,step] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨r,rfl,good,rfl,?_⟩
        intro e
        simp [and_assoc]
      · unfold shape at good
        simp [build,hs,guard,good] at h

theorem accepted {m : Matrix} {proj : Project} {vk stmt : Digest}
    {pi : Proof} {L : Log}
    (ok : (terminal true (Opening.reader (build m proj)) vk stmt pi).runLog L = some true) :
    ∃ o p s f t r v d tag, Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧
      Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f ∧
      BEEP.Grid.Trace L f (Transcript.start s) t
        (Columns14.Internal.schedule.flatMap BEEP.Grid.atoms) ∧
      shared (m p.left p.right) f t.acc.reverse = some (r,[]) ∧ shape r ∧
      ((Opening.prepare (target stmt f r) (s.cap,s.samples)).run.run
        (Opening.initialCursor o t.st)).runLog L =
        some (some v,d) ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧ highBlock v.high 1552 = true ∧
      (∀ a ∈ v.samples, terminalCheck a (Columns14.Reader.tailPoly v.high) = true) ∧
      (digestBytes d.st ++ v.high,tag) ∈ L ∧ digestBytes tag = o.tag ∧
      (Opening.rows v d tag (fun e => e.alphas.size == 12 && e.poly.size == 128 &&
        proj r e == e.required)).runLog L = some true ∧
      v.eq.alphas.size = 12 ∧ v.eq.poly.size = 128 ∧ proj r v.eq = v.eq.required := by
  obtain ⟨o,p,s,f,t,y,test,ho,hp,_,_,hf,tr,_,_,_,hc,h⟩ := Opening.accepted ok
  obtain ⟨r,hr,good,hy,check⟩ := build_ok hc
  subst y
  obtain ⟨v,d,tag,hs,len,n,high,tests,mem,same,rows,he⟩ := Opening.committed h
  have eq : test = fun e => e.alphas.size == 12 && e.poly.size == 128 && proj r e == e.required := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simpa [and_assoc] using check e
  rw [eq] at rows
  exact ⟨o,p,s,f,t,r,v,d,tag,ho,hp,hf,tr,hr,good,hs,len,n,high,tests,mem,same,rows,(check v.eq).mp he⟩

end Trial.Entry.Capture

import Reader76
import OpeningTrace76Front
import Sponge76Projection
import Physical76

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.Inner4Ary Packed674
open Trial.Entry.Opening
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

noncomputable def allTerms (r : Capture.Result) :=
  Capture.spongeTerms r ++ Capture.physicalTerms r

theorem projection_all (r : Capture.Result) (eq : Equation) (len : eq.alphas.size = 12) :
    Capture.projection r eq = Bridge.project eq (allTerms r) := by
  rw [Capture.projection,Capture.sponge_eq r eq len,Bridge.fastProject_eq,allTerms,
    Capture.project_append]

theorem stack_all (z : Idx → LeanVM.Parameters.E2) (r : Capture.Result) :
    BEEP.stackValue z (Bridge.placed (allTerms r)) =
      BEEP.stackValue z (Bridge.placed (Capture.spongeTerms r)) + Capture.physicalValue z r := by
  rw [allTerms,Capture.stack_append,Capture.stack_physical]

-- The full dispatch guard, exact signed-child schedule and adaptive
-- matrix all refer to the same recovered digest arrays.
theorem accepted {template : DynamicMatrix.Template} {vk stmt : Digest}
    {pi : Proof} {L : Log} (special : isS pi = true) (final : Cert.isB pi = true)
    (ok : (verify template vk stmt pi).runLog L = some true) :
    ∃ o p s f t r v d tag a b, Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧
      Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f ∧
      BEEP.Grid.Trace L f (Transcript.start s) t
        (Columns14.Internal.schedule.flatMap BEEP.Grid.atoms) ∧
      Unified.Terminal.Grid.Compact.CoefficientOk (DynamicMatrix.entries76 template p.left p.right)
        (DynamicMatrix.evaluate template p.left p.right) ∧
      Capture.shared (DynamicMatrix.evaluate template p.left p.right) f t.acc.reverse =
        some (r,[]) ∧ Capture.shape r ∧
      Opening.Trace.Run L (Capture.target stmt f r) (s.cap,s.samples)
        (initialCursor o t.st) v d a b ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧ highBlock v.high 1552 = true ∧
      (∀ x ∈ v.samples, terminalCheck x (Columns14.Reader.tailPoly v.high) = true) ∧
      (digestBytes d.st ++ v.high,tag) ∈ L ∧ digestBytes tag = o.tag ∧
      (rows v d tag (fun e => e.alphas.size == 12 && e.poly.size == 128 &&
        Capture.projection r e == e.required)).runLog L = some true ∧
      BEEP.frontWeight (Bridge.placed (allTerms r))
        v.eq.lambda.toE2 (Opening.Trace.view a b v) = v.eq.required.toE2 := by
  rw [verify,V_S _ _ _ _ special,branches,dispatch,ite_eq_left final] at ok
  obtain ⟨o,p,s,f,t,r,v,d,tag,ho,hp,hf,tr,hr,good,hs,len,n,high,tests,mem,same,rows,sz,_,he⟩ :=
    Capture.accepted (m := DynamicMatrix.evaluate template) (proj := Capture.projection) ok
  obtain ⟨a,b,run⟩ := Opening.Trace.run (v:=v) (target:=Capture.target stmt f r)
    (initial:=(s.cap,s.samples)) (c:=initialCursor o t.st) hs
  refine ⟨o,p,s,f,t,r,v,d,tag,a,b,ho,hp,hf,tr,DynamicMatrix.evaluate_ok template p.left p.right,
    hr,good,run,len,n,high,tests,mem,same,rows,?_⟩
  rw [← he,projection_all r v.eq sz,run.front]

end Trial.Entry.Public

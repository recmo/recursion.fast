import OpeningTrace76Stage

namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

theorem Run.staged {L : Log} {target : FE2} {o : Transport.Opening} {f : ByteArray} {z : Lvm6.V.NS}
    {v : Pending} {c : Cursor} {a b : Pairs} {tag : Digest} {check : Equation → Bool}
    {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    (hp : Initial.recover stmt pi L = some (p,s))
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (run : Run L target (s.cap,s.samples) (initialCursor o z.st) v c a b)
    (lenHigh : v.high.size = 1616) (logged : (digestBytes c.st ++ v.high,tag) ∈ L)
    (last : (Opening.rows v c tag check).runLog L = some true) :
    ∃ answers u w j x k y result stop t,
      Success L (takeBytes 48) (initialCursor o z.st) answers u ∧ Success L (group 4) u v.eq.lambda w ∧
      Early L .first (start (s.cap,s.samples) target answers v.eq.lambda) w j x a ∧
      Early L .middle j x k y b ∧ Last L v.eq.lambda k y v c ∧
      Switch L .first (start (s.cap,s.samples) target answers v.eq.lambda) j a ∧
      Switch L .middle j k b ∧
      Auth.Openings L .last k.next.1 v.cs (tailPoly v.high) {c with st := tag,pending := .empty}
        result stop ∧ DrawAt L .last k.next.1 v.cs {c with st := tag,pending := .empty} t ∧
      Route.terminalAt t = tailPoly v.high := by
  obtain ⟨answers,u,w,j,x,k,y,result,stop,ha,hg,hf,hm,hr,_,_,auth,_⟩ := run.authenticated last
  obtain ⟨first,r⟩ := early_stage (by decide) hf ⟨lambda_track hp tr ha hg⟩
  obtain ⟨middle,r'⟩ := early_stage (by decide) hm r
  obtain ⟨t,draw,poly⟩ := final_stage hr r' lenHigh logged
  exact ⟨answers,u,w,j,x,k,y,result,stop,t,ha,hg,hf,hm,hr,first,middle,auth,draw,poly⟩

end
end Trial.Entry.Opening.Trace

import OpeningTrace76Openings

-- The two switches authenticate the old root after reading the next
-- layer seed. The terminal layer starts at the answer to the bound tag.
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 650000

def Authenticated (L : Log) (l : Layer) (s z : PartialOpening) (a : Pairs) :=
  ∃ ss y high next w d e size out t r,
    Success L advance w d e ∧ Auth.Openings L l s.next.1 a #[] e (size,out) t ∧
    z = advanceClaim l s a ss y high next out r

theorem Early.authenticated {L : Log} {l : Layer} {s z : PartialOpening} {a : Pairs} {c t : Cursor}
    (h : Early L l s c z t a) : Authenticated L l s z a := by
  obtain ⟨ss,y,_,high,_,next,w,d,e,n,out,u,r,_,_,_,_,adv,rows,_,eq⟩ := h
  exact ⟨ss,y,high,next,w,d,e,n,out,u,r,adv,Auth.openings rows,eq⟩

theorem Run.authenticated {L : Log} {target : FE2} {initial : Digest × Array Sample}
    {v : Pending} {c t : Cursor} {a b : Pairs} {tag : Digest} {check : Equation → Bool}
    (run : Run L target initial c v t a b)
    (last : (Opening.rows v t tag check).runLog L = some true) :
    ∃ answers u w j x k y result stop,
      Success L (takeBytes 48) c answers u ∧ Success L (group 4) u v.eq.lambda w ∧
      Early L .first (start initial target answers v.eq.lambda) w j x a ∧
      Early L .middle j x k y b ∧ Last L v.eq.lambda k y v t ∧
      Authenticated L .first (start initial target answers v.eq.lambda) j a ∧
      Authenticated L .middle j k b ∧
      Auth.Openings L .last k.next.1 v.cs (tailPoly v.high) {t with st := tag,pending := .empty}
        result stop ∧ stop.k = Transport.paths ∧ stop.path = stop.pi.size ∧ check v.eq = true := by
  obtain ⟨answers,u,w,j,x,k,y,ha,hg,hf,hm,hr⟩ := run
  obtain ⟨result,stop,ok,len,done,eq⟩ := rows_ok last
  refine ⟨answers,u,w,j,x,k,y,result,stop,ha,hg,hf,hm,hr,hf.authenticated,hm.authenticated,?_,len,done,eq⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,he,_⟩ := hr
  rw [← he]
  exact Auth.openings ok

end Trial.Entry.Opening.Trace

import Handoff76
import OpeningTrace76Placed
import Unbatch76

namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

structure Sequence where
  answers : ByteArray
  j : PartialOpening
  k : PartialOpening
  d : Handoff
  e : Handoff
  first : First
  mid : Block
  last : Block

def Sequence.beginAt (u : Sequence) (s : Initial.Data) (target : FE2) (v : Pending) :=
  start (s.cap,s.samples) target u.answers v.eq.lambda

structure Sequence.Observed (u : Sequence) (L : Log) (s : Initial.Data) (target : FE2)
    (v : Pending) (a b : Pairs) : Prop where
  first : u.first.logged L (u.beginAt s target v) a
  mid : logged u.mid L .middle u.j b
  last : logged u.last L .last u.k v.cs
  seen₀ : u.d.Seen L .first (u.beginAt s target v) u.j a
  seen₁ : u.e.Seen L .middle u.j u.k b
  seed₁ : Opening76Domain.SeedPlace L .middle u.j.next.1 u.mid.seed.query
  seed₂ : Opening76Domain.SeedPlace L .last u.k.next.1 u.last.seed.query
  out₀ : u.first.last.out = u.d.samples.toList
  out₁ : u.mid.last.out = u.e.samples.toList
  out₂ : u.last.last.out = v.samples.toList
  claim₀ : u.first.claim (u.beginAt s target v).target.toE2 = u.d.claim.toE2
  claim₁ : u.mid.claim u.j.target.toE2 = u.e.claim.toE2
  claim₂ : ∃ y : FE2, u.last.claim u.k.target.toE2 = y.toE2 ∧
    v.eq = equation u.k v.eq.lambda v.cs y (tailPoly v.high)

def Sequence.Chain (u : Sequence) (L : Log) (o : Transport.Opening) (s : Initial.Data)
    (target : FE2) (v : Pending) (a b : Pairs) (st : Digest) : Prop :=
  ∃ g w x y, Success L (takeBytes 48) (initialCursor o st) u.answers g ∧
    Success L (group 4) g v.eq.lambda w ∧
    u.d.Played L .first (u.beginAt s target v) u.j a w x ∧
    u.e.Played L .middle u.j u.k b x y ∧
    u.first.placed L s.cap w.st ∧ laterPlaced u.mid L .middle u.j.next.1 x.st ∧
    laterPlaced u.last L .last u.k.next.1 y.st ∧
    ∃ b lastClaim, Four L .last y b u.k.next.2 u.k.target v.cs v.samples lastClaim

theorem Run.sequence {L : Log} {target : FE2} {o : Transport.Opening} {f : ByteArray} {z : Lvm6.V.NS}
    {v : Pending} {c : Cursor} {a b : Pairs} {tag : Digest} {check : Equation → Bool}
    {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    (hp : Initial.recover stmt pi L = some (p,s))
    (tr : Grid.Trace L f (Transcript.start s) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (run : Run L target (s.cap,s.samples) (initialCursor o z.st) v c a b)
    (lenHigh : v.high.size = 1616) (mem : (digestBytes c.st ++ v.high,tag) ∈ L)
    (last : (Opening.rows v c tag check).runLog L = some true) :
    ∃ u : Sequence, ∃ g w result stop t,
      Success L (takeBytes 48) (initialCursor o z.st) u.answers g ∧ Success L (group 4) g v.eq.lambda w ∧
      u.Observed L s target v a b ∧ highBlock u.d.high 0 = true ∧ highBlock u.e.high 0 = true ∧
      u.first.seed.query = Initial.question (pi.extract 0 (pi.size-59)) p.state ∧
      Auth.Openings L .last u.k.next.1 v.cs (tailPoly v.high) {c with st := tag,pending := .empty}
        result stop ∧ DrawAt L .last u.k.next.1 v.cs {c with st := tag,pending := .empty} t ∧
      Route.terminalAt t = tailPoly v.high ∧
      u.Chain L o s target v a b z.st := by
  obtain ⟨answers,g,w,j,x,k,y,result,stop,ha,hg,hf,hm,hr,_,_,auth,_⟩ := run.authenticated last
  obtain ⟨⟨d,seen₀,gd,p₀,_,ff⟩,r⟩ := hf.observe (by decide) ⟨lambda_track hp tr ha hg⟩
  obtain ⟨⟨e,seen₁,ge,p₁,_,fm⟩,r'⟩ := hm.observe (by decide) r
  obtain ⟨t,draw,poly⟩ := final_stage hr r' lenHigh mem
  obtain ⟨sm,om,place₁,rm⟩ := next_place (by decide) hf ⟨lambda_track hp tr ha hg⟩
  obtain ⟨sr,ort,place₂,rr⟩ := next_place (by decide) hm r
  obtain ⟨sf,q,ofst,_,_,rf⟩ := recovered_seed hp
  obtain ⟨lastClaim,lb,_,_,fr,_,_,_,_,_,_,eq⟩ := hr
  obtain ⟨first,ef,ifst,af,outf,cf,f₀,f₁,f₂,f₃,firstLoc⟩ := ff.placeFirst (root := s.cap) (lambda_track hp tr ha hg) sf rf
  obtain ⟨m,em,im,am,outm,cm,m₀,m₁,m₂,m₃,midLoc⟩ := fm.placeLater (root := j.next.1) (by decide) r.tracked sm rm
  obtain ⟨l,er,ir,ar,out,cl,r₀,r₁,r₂,r₃,lastLoc⟩ := fr.placeLater (root := k.next.1) (by decide) r'.tracked sr rr
  subst sf sm sr
  exact ⟨⟨answers,j,k,d,e,first,m,l⟩,g,w,result,stop,t,ha,hg,
    ⟨⟨ofst,ifst,af,f₀,f₁,f₂,f₃,by rw [ifst]; exact rf⟩,
      ⟨om,im,am,m₀,m₁,m₂,m₃,by rw [im]; exact rm⟩,
      ⟨ort,ir,ar,r₀,r₁,r₂,r₃,by rw [ir]; exact rr⟩,
      seen₀,seen₁,place₁,place₂,outf,outm,out,cf,cm,_,cl,eq⟩,gd,ge,q,auth,draw,poly,⟨g,w,x,y,ha,hg,p₀,p₁,firstLoc,midLoc,lastLoc,lb,lastClaim,fr⟩⟩

end
end Trial.Entry.Opening.Trace

import OpeningTrace76Blocks

namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.BEEP Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

def First.logged (b : First) (L : Log) (s : PartialOpening) (a : Pairs) :=
  b.seed.Observed L (Opening.seedPrice .first) ∧
  b.first.data.cs = s.next.2.toList ∧ b.challenges = a ∧
  b.first.segment.Observed L (priceAt .first 0) ∧
  b.second.segment.Observed L (priceAt .first 1) ∧
  b.third.segment.Observed L (priceAt .first 2) ∧
  b.last.segment.Observed L (priceAt .first 3) ∧
  ∀ i, fullRead b.first.data.cs (seven b.seed.fields i)

def logged (b : Block) (L : Log) (l : Layer) (s : PartialOpening) (a : Pairs) :=
  b.seed.Observed L (Opening.seedPrice l) ∧
  b.first.data.cs = s.next.2.toList ∧ b.challenges = a ∧
  b.first.segment.Observed L (priceAt l 0) ∧
  b.second.segment.Observed L (priceAt l 1) ∧
  b.third.segment.Observed L (priceAt l 2) ∧
  b.last.segment.Observed L (priceAt l 3) ∧
  ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)

theorem Run.history {L : Log} {target : FE2} {c t : Cursor} {v : Pending} {a b : Pairs}
    {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    (h : Run L target (s.cap,s.samples) c v t a b)
    (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ answers u w j x k y,
      Success L (takeBytes 48) c answers u ∧ Success L (group 4) u v.eq.lambda w ∧
      Early L .first (start (s.cap,s.samples) target answers v.eq.lambda) w j x a ∧
      Early L .middle j x k y b ∧ Last L v.eq.lambda k y v t ∧
      ∃ (f : First) (m r : Block),
        f.logged L (start (s.cap,s.samples) target answers v.eq.lambda) a ∧
        f.seed.query = Initial.question (pi.extract 0 (pi.size-59)) p.state ∧
        logged m L .middle j b ∧ logged r L .last k v.cs ∧ r.last.out = v.samples.toList := by
  obtain ⟨answers,u,w,j,x,k,y,ha,hg,hf,hm,hr⟩ := h
  refine ⟨answers,u,w,j,x,k,y,ha,hg,hf,hm,hr,?_⟩
  obtain ⟨_,_,⟨sm,om,_,_,_,rm⟩,_⟩ := hf.seed
  obtain ⟨_,_,⟨sr,ort,_,_,_,rr⟩,_⟩ := hm.seed
  obtain ⟨sf,q,ofst,_,_,rf⟩ := recovered_seed hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_⟩ := hf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fm,_⟩ := hm
  obtain ⟨_,_,_,_,fr,_⟩ := hr
  obtain ⟨f,ef,ifst,af,_,_,f₀,f₁,f₂,f₃,_⟩ := ff.first sf rf
  obtain ⟨m,em,im,am,_,_,m₀,m₁,m₂,m₃,_⟩ := fm.later (by decide) sm rm
  obtain ⟨r,er,ir,ar,out,_,r₀,r₁,r₂,r₃,_⟩ := fr.later (by decide) sr rr
  subst sf sm sr
  exact ⟨f,m,r,⟨ofst,ifst,af,f₀,f₁,f₂,f₃,by rw [ifst]; exact rf⟩,q,
    ⟨om,im,am,m₀,m₁,m₂,m₃,by rw [im]; exact rm⟩,
    ⟨ort,ir,ar,r₀,r₁,r₂,r₃,by rw [ir]; exact rr⟩,out⟩

end
end Trial.Entry.Opening.Trace

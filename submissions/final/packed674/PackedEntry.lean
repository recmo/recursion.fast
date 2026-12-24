import PackedSeedRun

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 450000

def mixRequest (c : Cursor) :=
  digestBytes c.st ++ ((c.pending ++ c.pi.extract c.k (c.k+48)) ++ c.pi.extract (c.k+48) (c.k+56))

theorem opening_mix {L : Log} {c t : Cursor} {target : FE2} {initial : Digest × Array Sample}
    {sizes : Array Nat} {eq : Equation}
    (h : Success L (opening target initial) c (sizes,eq) t) (ha : Anchored L c.st) :
    c.k + 56 ≤ c.pi.size ∧ Chain L (mixRequest c) ∧
    ∃ d, (mixRequest c,d) ∈ L ∧ ticket d < fee 4 ∧ fieldOf d = eq.lambda.toE2 := by
  unfold opening at h
  obtain ⟨answers,u,hu,h⟩ := success_bind h
  obtain ⟨mix,v,hv,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,ret⟩ := success_bind h
  have he : eq.lambda = mix := congrArg (fun p => p.2.lambda) (pure_ok ret).1
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hu
  obtain ⟨hn,hm,paid,field,_⟩ := group_ok hv
  exact ⟨hn,ha.extend _,v.st,hm,paid,by rw [he]; exact field⟩

end Packed674.Wire

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

theorem LiveTranscript.opening {book : Log → Ledger} {L : Log} {vk c : Digest} {pi : Proof}
    (h : LiveTranscript book L vk c pi) :
    6416 ≤ pi.size ∧ ∃ (front : ByteArray) (u : Wire.Cursor) (last : NS), ∃ (initial : Digest × Array Sample), ∃ i target dot sizes eq t,
      Front.expand pi = some front ∧ Wire.Anchored L last.st ∧ FrozenRoot .first L initial.1 i ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      Front.frontClaim (hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)) front last.acc.reverse =
        some ((target,dot),[]) ∧
      Wire.Success L (Wire.opening target initial) {u with st := last.st,pending := last.buf}
        (sizes,eq) t ∧ (projectWith dot eq == eq.required) = true ∧
      ∃ d, let q := digestBytes last.st ++ ((last.buf ++ pi.extract 6360 6408) ++ pi.extract 6408 6416)
           Chain L q ∧ (q,d) ∈ L ∧ Wire.ticket d < Wire.fee 4 ∧ Wire.fieldOf d = eq.lambda.toE2 := by
  obtain ⟨front,_,st,u,initial,he,_,_,_,_,anchor,seeded,rest⟩ := h.front.start
  obtain ⟨i,frozen⟩ := frozen_seed seeded anchor h.clean (by change 0 + 72 ≤ queryCap; decide)
  obtain ⟨ha,hp,hk,_⟩ := Wire.seed_run seeded anchor
  obtain ⟨last,target,dot,sizes,eq,t,hl,hr,off,buf,claim,op,test⟩ := Front.after_seed rest
  obtain ⟨len,chain,d,hm,paid,field⟩ := Wire.opening_mix op (hl ha)
  change u.k = 6360 at hk
  change u.pi = pi at hp
  simp only [Wire.mixRequest,hk,hp] at len chain hm
  exact ⟨len,front,u,last,initial,i,target,dot,sizes,eq,t,he,hl ha,frozen,hr,off,buf,claim,op,test,
    d,chain,hm,paid,field⟩

end Packed674.Machine

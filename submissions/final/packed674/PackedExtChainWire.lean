import PackedExtChainRoute
import PackedRounds

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor} {v : Proof}

theorem sample_route {z : FE2} {bits : Nat} {s : Packed674.Sample}
    (h : Success L (sample z bits) c s t) (empty : c.pending = .empty) (o : Nat) :
    Route L v (List.replicate bits (o,0)) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k ∧ t.pending = .empty := by
  unfold sample at h
  obtain ⟨ws,u,loop,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  refine range_ok loop (fun i a => Route L v (List.replicate i (o,0)) c.st a.st ∧
    a.pi = c.pi ∧ a.k = c.k ∧ a.pending = .empty) ⟨Route.empty,rfl,rfl,empty⟩ ?_
  intro i _ _ a b y ha run
  obtain ⟨d,w,hd,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [ha.2.2.2,ByteArray.append_empty] at mem
  rw [List.replicate_add]
  exact ⟨⟨_,rfl⟩,ha.1.append (Route.blank o mem),ha.2.1,ha.2.2.1,rfl⟩

theorem seed_route {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Wire.seed l) c initial t) (o n : Nat)
    (q : Wire.seedQuery c = digestBytes c.st ++ piece v (o,n)) :
    Route L v (draws o n 29) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k+136 ∧
    t.pending = c.pi.extract (c.k+40) (c.k+136) := by
  unfold Wire.seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,a,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,_,_,hp,hk,he⟩ := group_ok hz
  have mem : (Wire.seedQuery c,a.st) ∈ L := by simpa only [Wire.seedQuery,Nat.add_assoc] using hm
  rw [q] at mem
  obtain ⟨hw,pw,kw,ew⟩ := sample_route (v := v) hs he (o+n)
  have initialFact : Route L v (List.replicate 29 (o+n,0)) a.st r.st ∧
      r.pi = c.pi ∧ r.k = c.k+40 ∧ r.pending = .empty := by
    refine range_ok loop (fun i b => Route L v (List.replicate (4+5*i) (o+n,0)) a.st b.st ∧
      b.pi = c.pi ∧ b.k = c.k+40 ∧ b.pending = .empty) ⟨hw,pw.trans hp,kw.trans hk,ew⟩ ?_
    intro i _ _ b e y hb run
    obtain ⟨d,p,hd,run⟩ := success_bind run
    obtain ⟨z,q,hq,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨m,rfl⟩ := advance_ok hd
    rw [hb.2.2.2,ByteArray.append_empty] at m
    obtain ⟨hq,pq,kq,eq⟩ := sample_route (v := v) hq rfl (o+n)
    rw [show 4+5*(i+1) = (4+5*i)+5 by omega,List.replicate_add]
    exact ⟨⟨_,rfl⟩,hb.1.append ((Route.blank (o+n) m).append hq),
      pq.trans hb.2.1,kq.trans hb.2.2.1,eq⟩
  refine range_ok fields (fun i b => Route L v (draws o n 29) c.st b.st ∧ b.pi = c.pi ∧
      b.k = c.k+(40+i*16) ∧ b.pending = c.pi.extract (c.k+40) (c.k+(40+i*16)))
    ⟨Route.cons mem initialFact.1,initialFact.2.1,initialFact.2.2.1,by simp [initialFact.2.2.2]⟩ ?_
  intro i _ _ b e y hb run
  obtain ⟨f,p,hf,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  unfold field at hf
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hf
  rw [(pure_ok ret).2,(take_ok hq).2.2.2]
  refine ⟨⟨_,rfl⟩,hb.1,hb.2.1,?_,?_⟩
  · dsimp; rw [hb.2.2.1]; omega
  · dsimp
    rw [(take_ok hq).2.1,hb.2.2.2,hb.2.1,hb.2.2.1,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    congr 1; omega

end Packed674.Machine.Chain

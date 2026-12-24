import PackedDrive

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 5000
set_option maxHeartbeats 370000
variable {L : Log} {c t : Cursor}

theorem pure_ok {α : Type} {x y : α} (h : Success L (pure x) c y t) : y = x ∧ t = c := by
  change some (some x,c) = some (some y,t) at h
  cases h
  exact ⟨rfl,rfl⟩

theorem range_ok {α : Type} {init out : α} {n : Nat}
    {f : Nat → α → Read (ForInStep α)} (h : Success L (forIn [:n] init f) c out t)
    (inv : Nat → Cursor → Prop) (hi : inv 0 c)
    (step : ∀ i j x u v y, inv i u → Success L (f j x) u y v →
      (∃ z, y = .yield z) ∧ inv (i+1) v) : inv n t := by
  have aux (xs : List Nat) (i : Nat) (u : Cursor) (x : α) (hu : inv i u)
      (run : Success L (forIn xs x f) u out t) : inv (i+xs.length) t := by
    induction xs generalizing i u x with
    | nil =>
      rw [List.forIn_nil] at run
      rw [(pure_ok run).2]
      exact hu
    | cons j xs ih =>
      rw [List.forIn_cons] at run
      obtain ⟨y,v,hv,rest⟩ := success_bind run
      obtain ⟨⟨z,rfl⟩,ok⟩ := step i j x u v y hu hv
      rw [List.length_cons,show i + (xs.length+1) = i+1+xs.length by omega]
      exact ih _ v z ok rest
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  simpa [Std.Legacy.Range.size] using aux _ 0 c init hi h

theorem sample_run {z : FE2} {bits : Nat} {s : Sample} (h : Success L (sample z bits) c s t)
    (a : Anchored L c.st) (empty : c.pending = .empty) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k ∧ t.pending = .empty := by
  unfold sample at h
  obtain ⟨ws,u,loop,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  refine range_ok loop (fun _ v => Anchored L v.st ∧ v.pi = c.pi ∧ v.k = c.k ∧ v.pending = .empty)
    ⟨a,rfl,rfl,empty⟩ ?_
  intro _ _ _ u v y hu run
  obtain ⟨d,w,hd,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  have ha := (advance_chain hu.1 hd).1
  rw [(advance_ok hd).2] at ha ⊢
  exact ⟨⟨_,rfl⟩,ha,hu.2.1,hu.2.2.1,rfl⟩

theorem seed_run {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (seed l) c initial t) (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k+136 ∧ t.pending.size = 96 := by
  unfold seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  obtain ⟨_,_,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,_,_,hp,hk,he⟩ := group_ok hz
  obtain ⟨hw,pw,kw,ew⟩ := sample_run hs ⟨_,a.extend _,hm⟩ he
  have start : Anchored L r.st ∧ r.pi = c.pi ∧ r.k = c.k+40 ∧ r.pending = .empty := by
    refine range_ok loop (fun _ b => Anchored L b.st ∧ b.pi = c.pi ∧ b.k = c.k+40 ∧ b.pending = .empty)
      ⟨hw,pw.trans hp,kw.trans hk,ew⟩ ?_
    intro _ _ _ b e y hb run
    obtain ⟨d,p,hd,run⟩ := success_bind run
    obtain ⟨z,q,hq,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨ha,_,empty⟩ := advance_chain hb.1 hd
    obtain ⟨hq,pq,kq,eq⟩ := sample_run hq ha empty
    rw [(advance_ok hd).2] at pq kq
    exact ⟨⟨_,rfl⟩,hq,pq.trans hb.2.1,kq.trans hb.2.2.1,eq⟩
  refine range_ok fields (fun i b => Anchored L b.st ∧ b.pi = c.pi ∧
    b.k = c.k+(40+i*16) ∧ b.pending.size = i*16)
    ⟨start.1,start.2.1,start.2.2.1,by rw [start.2.2.2]; rfl⟩ ?_
  intro i _ _ b e y hb run
  obtain ⟨f,p,hf,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  unfold field at hf
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hf
  rw [(pure_ok ret).2,(take_ok hq).2.2.2]
  refine ⟨⟨_,rfl⟩,hb.1,hb.2.1,?_,?_⟩
  · dsimp; rw [hb.2.2.1]; omega
  · dsimp; rw [ByteArray.size_append,hb.2.2.2,(take_ok hq).2.2.1]; omega

end Packed674.Wire

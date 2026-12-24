import PackedOpenings

namespace Packed674.Wire
open RecursionFast Lvm

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def Success {α : Type} (L : Log) (p : Read α) (c : Cursor) (v : α) (t : Cursor) :=
  (p.run.run c).runLog L = some (some v,t)

theorem success_bind {α β : Type} {L : Log} {p : Read α} {f : α → Read β}
    {c t : Cursor} {v : β} (h : Success L (p >>= f) c v t) :
    ∃ x u, Success L p c x u ∧ Success L (f x) u v t := by
  unfold Success at h
  simp only [bind,OptionT.bind,OptionT.run,StateT.run] at h
  obtain ⟨⟨o,u⟩,hp,hf⟩ := bind_inv h
  cases o with
  | none => change some (none,u) = some (some v,t) at hf; cases hf
  | some x => exact ⟨x,u,hp,hf⟩

theorem success_oracle {α : Type} {L : Log} {p : OProg α}
    {c t : Cursor} {v : α} (h : Success L (oracle p) c v t) :
    p.runLog L = some v ∧ c = t := by
  change (p.bind fun a => .ret (some a,c)).runLog L = some (some v,t) at h
  obtain ⟨a,ha,hr⟩ := bind_inv h
  simp [OProg.runLog] at hr
  exact ⟨hr.1 ▸ ha,hr.2⟩

theorem authenticate_valid {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c t : Cursor} {size : Nat} {out : Array Sample}
    (h : Success L (authenticate l root cs poly) c (size,out) t) :
    ∃ state nonce ps digest u,
      (l.draw state nonce).runLog L = some (some (ps,digest)) ∧ ps.length = l.draws ∧
      (openRows l root cs poly u.k ps [] #[] u).runLog L = some (some (size,out),t) ∧
      Evidence l root L cs poly ps u #[] out := by
  unfold authenticate at h
  obtain ⟨_,a,_,h⟩ := success_bind h
  obtain ⟨nonce,b,_,h⟩ := success_bind h
  obtain ⟨state,u,_,h⟩ := success_bind h
  obtain ⟨res,v,hd,h⟩ := success_bind h
  obtain ⟨he,_⟩ := success_oracle hd
  cases res with
  | none => change some (none,v) = some (some (size,out),t) at h; cases h
  | some r =>
    obtain ⟨ps,digest⟩ := r
    obtain ⟨_,w,hg,h⟩ := success_bind h
    have hl : ps.length = l.draws := by
      by_contra hn
      simp only [guard,hn,ite_false] at hg
      change some (none,v) = some (some _,w) at hg
      cases hg
    obtain ⟨_,z,_,h⟩ := success_bind h
    obtain ⟨start,last,hget,h⟩ := success_bind h
    change some (some z,z) = some (some start,last) at hget
    cases hget
    exact ⟨state.st,nonce,ps,digest,_,he,hl,h,(openRows_valid h).2⟩

end Packed674.Wire

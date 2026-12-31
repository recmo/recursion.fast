import FrontBatch76Prior
import FrontBatch76Ends

namespace Trial.Entry.Opening.Trace.Route.FirstBatch
open RecursionFast Lvm Lvm.FS Packed674
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

variable {L pre tail hist : Log} {pi : Proof} {p : PrefixData} {stmt d : Digest}
    {s : Initial.Data}

theorem recovered_prefix (hp : Initial.recover stmt pi L = some (p,s)) :
    recoverPrefix true stmt pi L = some p := by
  unfold Initial.recover at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨p',hr,s',_,rest⟩ := hp
  cases s' with
  | none => cases rest
  | some s' =>
    change some (p',s') = some (p,s) at rest
    cases rest
    exact hr

theorem ready (clean : ¬FullBad L) (part : L = pre ++ tail)
    (hp : recoverPrefix true stmt pi L = some p)
    (mem : (digestBytes d ++ Entry.boundSeed true stmt (wireOf pi) p.left p.right,p.state) ∈ pre) :
    WireReady pre (wireOf pi) p.left p.right := by
  subst L
  unfold recoverPrefix at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨_,guarded,x,hx,y,hy,_,_,_,_,eq⟩ := hp
  cases eq
  have n : (wireOf pi).size = 59 := by
    unfold guard at guarded
    split at guarded
    next valid => exact valid.1
    next => cases guarded
  rw [boundSeed_query] at mem
  obtain ⟨a,b⟩ := ChainEnds.whole (seed_size _ _ _ _ n) mem clean hx hy
  exact ⟨x,y,a,b,rfl,rfl⟩

theorem ready_at {q : ByteArray} {a : Digest}
    (clean : ¬FullBad L) (part : L = (pre ++ [(q,a)]) ++ tail)
    (hp : Initial.recover stmt pi L = some (p,s))
    (h : History L q hist)
    (slot : Slot hist 1 (digestBytes d ++ Entry.boundSeed true stmt (wireOf pi) p.left p.right) p.state) :
    WireReady pre (wireOf pi) p.left p.right := by
  have mem := (h.prefix clean part).sub _ slot.mem
  rw [List.append_assoc] at part
  exact ready clean part (recovered_prefix hp) mem

end Trial.Entry.Opening.Trace.Route.FirstBatch

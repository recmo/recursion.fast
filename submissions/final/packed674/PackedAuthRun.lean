import PackedRounds

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}

theorem readRow_state {x : Nat} {row : ByteArray} (h : readRow l cs poly x c = some (row,t)) :
    t.st = c.st ∧ t.pi = c.pi := by
  cases l <;> simp [readRow,guard] at h <;> split at h <;> simp_all [Option.bind_eq_some_iff] <;> grind

theorem rows_state {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (openRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t)) :
    t.st = c.st ∧ t.pi = c.pi ∧ size = t.k-start := by
  induction ps generalizing live rows c with
  | nil =>
    rw [openRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2,← hr.1.1]
      exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    rw [openRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨a,b,k⟩ := ih hs
          obtain ⟨f,g⟩ := readRow_state hrow
          exact ⟨a.trans f,b.trans g,k⟩
    · cases e

theorem auth_run (h : Success L (authenticate l root cs poly) c (size,out) t)
    (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ size = t.k-(c.k+8) ∧
    ∃ d ps u, (digestBytes c.st ++ c.pending,d) ∈ L ∧
      (l.draw d (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) ∧
      ps.length = l.draws ∧ Evidence l root L cs poly ps u #[] out := by
  unfold authenticate at h
  obtain ⟨d,v,hd,h⟩ := success_bind h
  obtain ⟨mem,rfl⟩ := advance_ok hd
  obtain ⟨nonce,b,hb,h⟩ := success_bind h
  unfold takeBytes at hb
  obtain ⟨_,_,get,hb⟩ := success_bind hb
  change some (some _,_) = some (some _,_) at get
  cases get
  obtain ⟨_,_,guarded,hb⟩ := success_bind hb
  unfold guard at guarded
  split at guarded
  · obtain ⟨rfl,rfl⟩ := pure_ok guarded
    obtain ⟨_,_,set,ret⟩ := success_bind hb
    change some (some PUnit.unit,_) = some (some _,_) at set
    cases set
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,get,h⟩ := success_bind h
    change some (some _,_) = some (some _,_) at get
    cases get
    obtain ⟨res,_,oracle,h⟩ := success_bind h
    obtain ⟨draw,rfl⟩ := success_oracle oracle
    cases res with
    | none => cases h
    | some res =>
      obtain ⟨ps,digest⟩ := res
      obtain ⟨_,_,guarded,h⟩ := success_bind h
      have hl : ps.length = l.draws := by
        by_contra hn
        simp only [guard,hn,ite_false] at guarded
        cases guarded
      simp only [guard,hl,ite_true] at guarded
      obtain ⟨_,rfl⟩ := pure_ok guarded
      obtain ⟨_,_,update,h⟩ := success_bind h
      change some (some PUnit.unit,_) = some (some _,_) at update
      cases update
      obtain ⟨_,_,get,h⟩ := success_bind h
      change some (some _,_) = some (some _,_) at get
      cases get
      obtain ⟨e,pi,len⟩ := rows_state h
      rw [e]
      exact ⟨draw_chain ⟨_,a.extend _,mem⟩ draw,pi,len,d,ps,_,mem,draw,hl,(openRows_valid h).2⟩

  · cases guarded
end Packed674.Wire

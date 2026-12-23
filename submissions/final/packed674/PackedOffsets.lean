import PackedAuthRun

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}

def rowBytes (l : Layer) := if l == .last then 240 else 256

theorem readRow_offsets {x : Nat} {row : ByteArray} (h : readRow l cs poly x c = some (row,t)) :
    t.k = c.k + rowBytes l ∧ t.k ≤ c.pi.size ∧
      t.pending = if l == .last then c.pending else c.pending ++ c.pi.extract c.k t.k := by
  cases l <;> simp [readRow,guard,rowBytes] at h ⊢ <;> split at h <;>
    simp_all [Option.bind_eq_some_iff] <;> grind

theorem rows_offsets {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (openRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t))
    (le : start ≤ c.k)
    (buf : c.pending = if l == .last then ByteArray.empty else c.pi.extract start c.k) :
    (c.k ≤ c.pi.size → t.k ≤ c.pi.size) ∧ t.k = c.k + ps.length * rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract start t.k := by
  induction ps generalizing live rows c with
  | nil =>
    rw [openRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2]
      exact ⟨id,by simp,buf⟩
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
          obtain ⟨hk,sz,pending⟩ := readRow_offsets hrow
          have step : c.k ≤ cur.k := by omega
          have pi := (readRow_state hrow).2
          have nextBuf : cur.pending = if l == .last then ByteArray.empty else
              cur.pi.extract start cur.k := by
            rw [pending,buf,pi]
            split
            · rfl
            · exact Lvm6.Inner4Ary.Node.extract_append_extract _ le step sz
          obtain ⟨bound,k,b⟩ := ih hs (le.trans step) nextBuf
          rw [pi] at b bound
          refine ⟨fun _ => bound sz,?_,b⟩
          rw [k,hk,List.length_cons,Nat.add_mul,one_mul]
          omega
    · cases e

theorem auth_bounds (h : Success L (authenticate l root cs poly) c (size,out) t) :
    t.k ≤ c.pi.size ∧ t.k = c.k+8+l.draws*rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract (c.k+8) t.k := by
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
  next fits =>
    obtain ⟨rfl,rfl⟩ := pure_ok guarded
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
      have res := rows_offsets h le_rfl (by simp)
      rw [hl] at res
      exact ⟨res.1 fits,res.2⟩
  next => cases guarded

theorem auth_offsets (h : Success L (authenticate l root cs poly) c (size,out) t) :
    t.k = c.k+8+l.draws*rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract (c.k+8) t.k :=
  (auth_bounds h).2

end Packed674.Wire

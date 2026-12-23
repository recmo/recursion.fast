import PackedExtChainWire
import PackedExtChainView

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

structure CursorAt (L : Log) (v π : Proof) (p o b : Nat) (c : Cursor) : Prop where
  state : At L v p c.st
  file : c.pi = π
  pos : c.k = o+b
  pending : c.pending = π.extract o (o+b)

def Queried (L : Log) (v : Proof) (p : Nat) (ab : FE2 × FE2) :=
  ∃ a b, fmAns (target v) zeroDL L p = some a ∧ fmAns (target v) zeroDL L (p+1) = some b ∧
    fieldOf a = ab.1.toE2 ∧ fieldOf b = ab.2.toE2

def restCount (j : Nat) := if j < 3 then 1+(3-j) else 0
def payload (j b : Nat) := b+(10+j)*16+8

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o b : Nat}

theorem round_trace {price j : Nat} {s : RState} {out : ForInStep RState}
    (h : View π front v) (run : Success L (roundStep price s) c out t)
    (range : s.2.2.2 = [j:4]) (small : j < 4)
    (low : 6360 ≤ o) (high : o+payload j b ≤ 17232)
    (fit : Fits p (draws (o+1032) (payload j b) (1+restCount j))) (a : CursorAt L v π p o b c) :
    ∃ z ab, out = .yield z ∧ z.2.2.2 = [j+1:4] ∧ z.1 = s.1.push ab ∧
      Queried L v p ab ∧ CursorAt L v π (p+2+restCount j) (o+payload j b) (if j < 3 then 16 else 0) t := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨msg,u,hu,run⟩ := success_bind run
  obtain ⟨alpha,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hu
  obtain ⟨_,hm,_,eq,hp,hk,he⟩ := group_ok hw
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [he,ByteArray.append_empty] at mem
  have body : piece v (o+1032,payload j b) =
      (c.pending ++ c.pi.extract c.k (c.k+(10+j)*16)) ++ c.pi.extract (c.k+(10+j)*16) (c.k+(10+j)*16+8) := by
    dsimp only [piece]
    rw [show o+1032+payload j b = o+payload j b+1032 by omega,
      h.disk _ _ low (by omega) high,a.pending,a.file,a.pos,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega),ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    unfold payload; congr 1; omega
  have start := a.state.step fit.head (t := w.st) (by rw [body]; exact hm)
  rw [draws,Nat.add_comm 1,List.replicate_succ] at fit
  have second := start.step fit.tail.head (t := d) (by rw [piece_empty,ByteArray.append_empty]; exact mem)
  have pair : Queried L v p (alpha,readE ⟨d.toArray⟩ 0) :=
    ⟨w.st,d,start.answer,second.answer,eq,rfl⟩
  have pos : w.k = o + payload j b := by
    dsimp only at hk
    unfold payload; rw [hk,a.pos]; omega
  have file : w.pi = π := hp.trans a.file
  split at run
  next lt =>
    obtain ⟨f,x,hx,run⟩ := success_bind run
    obtain ⟨s',e,hs,run⟩ := success_bind run
    obtain ⟨y,q,hy,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨logged,rfl⟩ := advance_ok hx
    dsimp only at logged
    rw [ByteArray.append_empty] at logged
    rw [restCount,ite_eq_left lt,Nat.add_comm 1 (3-j),List.replicate_succ] at fit
    have third := second.step fit.tail.tail.head (t := f)
      (by rw [piece_empty,ByteArray.append_empty]; exact logged)
    obtain ⟨route,pe,ke,empty⟩ := sample_route (v := v) hs rfl (o+1032+payload j b)
    have endAt := route _ fit.tail.tail.tail third
    rw [List.length_replicate] at endAt
    unfold field at hy
    obtain ⟨_,_,read,ret⟩ := success_bind hy
    rw [(pure_ok ret).2,(take_ok read).2.2.2]
    refine ⟨_,_,rfl,rfl,rfl,pair,?_⟩
    rw [restCount,ite_eq_left lt,ite_eq_left lt,show p+2+(1+(3-j)) = p+2+1+(3-j) by omega]
    have ep : e.pi = π := pe.trans file
    have ek : e.k = o+payload j b := ke.trans pos
    refine ⟨endAt,ep,by dsimp; rw [ek],?_⟩
    dsimp only
    rw [empty,ByteArray.empty_append,(take_ok read).2.1,ep,ek]
  next ge =>
    obtain ⟨rfl,rfl⟩ := pure_ok run
    refine ⟨_,_,rfl,rfl,rfl,pair,?_⟩
    rw [restCount,ite_eq_right ge,ite_eq_right ge]
    exact ⟨second,file,pos,by simp⟩

end Packed674.Machine.Chain

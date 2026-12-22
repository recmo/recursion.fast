import PackedIntegration
import Batteries.Tactic.OpenPrivate

open private Lvm6.UnifiedPot.isNode4_parent_of_ne_seed from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.idx_eq_of_snd_nodup from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.digestBytes_eq_toQ from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.toQ_append_inj from Lvm6UnifiedPot

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext

-- Suffixes may be empty (expansion), nonces, or absorbed messages.
-- No restriction on their length is needed for disjointness.
inductive Chain (L : Log) : ByteArray → Prop
  | start {i : Nat} {a : Digest} {hdr : ByteArray}
      (hq : L[i]? = some (q0Q,a)) (hv : hdr.data.getD 7 0 = 3) :
      Chain L (digestBytes a ++ hdr)
  | next {i : Nat} {q : ByteArray} {a : Digest}
      (prev : Chain L q) (hq : L[i]? = some (q,a)) (suffix : ByteArray) :
      Chain L (digestBytes a ++ suffix)

theorem Chain.size {L : Log} {q : ByteArray} (h : Chain L q) : 32 ≤ q.size := by
  have sz (d : Digest) : (digestBytes d).size = 32 := d.size_toArray
  cases h <;> rw [ByteArray.size_append,sz] <;> omega

theorem Chain.separate {L : Log} (hfb : ¬ FullBad L) {q : ByteArray} (hc : Chain L q)
    {tail : Log} {j : Nat} (hle : j ≤ L.length) {a : Digest}
    (hj : (L ++ tail)[j]? = some (q,a)) {I : NI4} (hi : IsNode4 (L ++ tail) j I) : False := by
  induction hc generalizing j a I with
  | start hq hv =>
    rcases Lvm6.UnifiedPot.isNode4_parent_of_ne_seed hi with
      ⟨_,_,_,_,_,_,_,_,h,hv4⟩ | ⟨_,hlt,_,_,_,_,_,hn,hp,h⟩
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      have hh := (Lvm6.UnifiedPot.toQ_append_inj e).2
      rw [Array.toList_inj.mp hh,hv4.1] at hv
      contradiction
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      have hp0 := hp
      rw [List.getElem?_append_left (lt_of_lt_of_le hlt hle)] at hp0
      obtain ⟨_,rfl⟩ := Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp0
      obtain ⟨_,_,he,hs⟩ := isNode4_query_ge32 hn
      rw [hp,Option.some.injEq,Prod.mk.injEq] at he
      rw [← he.1] at hs
      exact absurd hs (by decide)
  | next prev hq suf ih =>
    rcases Lvm6.UnifiedPot.isNode4_parent_of_ne_seed hi with
      ⟨_,hlt,_,_,_,_,_,hp,h,_⟩ | ⟨_,hlt,_,_,_,_,_,hn,hp,h⟩
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      rw [List.getElem?_append_left (lt_of_lt_of_le hlt hle)] at hp
      have hs := prev.size
      rw [(Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp).2] at hs
      exact absurd hs (by decide)
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      have lt := lt_of_lt_of_le hlt hle
      rw [List.getElem?_append_left lt] at hp
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp
      exact ih lt.le ((List.getElem?_append_left lt).trans hq) hn

theorem quiet_chain {L : Log} (hfb : ¬ FullBad L) {q : ByteArray} (hc : Chain L q) :
    Quiet L q := by
  intro a I hi
  exact hc.separate hfb le_rfl (a := a) (by simp) hi

theorem chain_start {L : Log} {i : Nat} {a : Digest} {hdr : ByteArray}
    (hq : L[i]? = some (q0Q,a)) (hs : 8 ≤ hdr.size)
    {leafS : Digest → Nat → Digest} {nodeS : Digest → Digest → Digest}
    {n : Nat} {vk c : Digest}
    (hv : hdrOkWithM Cert.magicB leafS nodeS n vk c hdr = true) :
    Chain L (digestBytes a ++ hdr) := by
  apply Chain.start hq
  by_contra he
  have bad := hdrOkWithM_ver Cert.magicB leafS nodeS n vk c hdr hdr.size hs le_rfl he
  simp [hv] at bad

end Packed674.Machine

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def Anchored (L : Log) (a : Digest) : Prop :=
  ∃ q, Chain L q ∧ (q,a) ∈ L

theorem Anchored.extend {L : Log} {a : Digest} (h : Anchored L a) (b : ByteArray) :
    Chain L (digestBytes a ++ b) := by
  obtain ⟨q,hq,hm⟩ := h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
  exact Chain.next hq hi b

theorem advance_chain {L : Log} {c t : Cursor} {d : Digest} (hc : Anchored L c.st)
    (h : Success L advance c d t) :
    Anchored L t.st ∧ t.st = d ∧ t.pending = .empty := by
  unfold advance at h
  obtain ⟨x,u,hget,h⟩ := success_bind h
  change some (some c,c) = some (some x,u) at hget
  cases hget
  obtain ⟨y,v,hask,h⟩ := success_bind h
  obtain ⟨he,rfl⟩ := success_oracle hask
  obtain ⟨a,ha,hr⟩ := Layer.query_inv he
  change some a = some y at hr
  have hy := Option.some.inj hr
  subst y
  obtain ⟨_,w,hset,h⟩ := success_bind h
  change some (some PUnit.unit,{c with st := a, pending := .empty}) = some (some _,w) at hset
  cases hset
  change some (some a,_) = some (some d,t) at h
  cases h
  exact ⟨⟨_,hc.extend _,ha⟩,rfl,rfl⟩

theorem expand_chain {L : Log} (l : Layer) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest} (ha : Anchored L a)
    (h : (l.expand n a ps).runLog L = some (out,d)) : Anchored L d := by
  induction n generalizing a ps with
  | zero =>
    simp [Layer.expand,OProg.runLog] at h
    exact h.2 ▸ ha
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    have hc := ha.extend .empty
    rw [ByteArray.append_empty] at hc
    exact ih b _ ⟨_,hc,hb⟩ hr

theorem draw_chain {L : Log} {l : Layer} {a d : Digest} {nonce : ByteArray} {ps : List Nat}
    (ha : Anchored L a) (h : (l.draw a nonce).runLog L = some (some (ps,d))) :
    Anchored L d := by
  unfold Layer.draw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      exact expand_chain l _ _ _ ⟨_,ha.extend nonce,hb⟩ he
    · cases hr
  · cases h
end Packed674.Wire

import PackedSeek

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 4000

-- A walk uses the same sorted log and cutoff at every depth.
structure Reader (c : Digest) (π : Proof) (L : Log) where
  base : Nat
  slot : Nat
  start : Nat
  cutoff : Nat
  index : Nat → Word
  hb : regs ≤ base
  hb' : base ≤ 2^60
  hs : regs ≤ slot
  hs' : slot < 2^64
  hp : start ≤ 2^60
  hc : cutoff < L.length
  dom : RdDom start c π L
  sorted : SortedT4 start (crTape c π L) L index
  unique : (L.map Prod.fst).Nodup

variable {c : Digest} {π : Proof} {L : Log}

structure Ready (r : Reader c π L) (pos : Nat) (s : St) : Prop where
  inv : Inv s.M
  ptr : rd s.M r.slot = toWord r.start
  sep : rd s.M crSep = toWord (posE4 r.start L r.cutoff)
  ix : ∀ a < L.length, rd s.M (r.base+a) = r.index a
  position : rd s.M crP = toWord pos
  ok : rd s.M crOk = 1

def target (s : St) : List Word := [rd s.M rQ0,rd s.M rQ1,rd s.M rQ2,rd s.M rQ3]

def fetch (l : Layer) (shift : Nat) (tag : UInt8) (st b slot : Nat) : XIR :=
  .seq (l.seek shift tag st b slot) (.ite rFd (crGet b) (.blk [.const crOk 0]))

theorem fetch_static (l : Layer) (shift : Nat) (tag : UInt8) (st b slot t : Nat) :
    let a := l.fetch shift tag st b slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a = 22 + lookMchgDynSize st ∧ cost a t = 21 + lookMchgDynCost st := by
  obtain ⟨wf,nl,out,sz,ct⟩ := seek_static l shift tag st b slot t
  have lo : LoK (l.seek shift tag st b slot) :=
    ⟨by simp +decide [address,LoK,Prim.dst,crK,rHdr,regs],loK_lookMchgDyn ..⟩
  refine ⟨⟨wf,cr_wf_get,by simp +decide [WF]⟩,⟨lo,?_⟩,⟨nl,?_⟩,?_⟩
  · simp +decide [crGet,LoK,Prim.dst,regs,crK,crAd,crX,crQn]
  · simp [crGet,NoLoopT]
  · simp [fetch,hasOut,out,sizeIR,cost,sz,ct,crGet,blkSteps]
    omega

theorem fetch_exact (l : Layer) (r : Reader c π L) (s : St) (p shift i : Nat)
    (hp : p < l.count) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (h : Ready r (l.leaf p) s) (tag : UInt8) (htag : tag = l.nodeTag i)
    (st : Nat) (hst : st = if i < l.count then 0 else 2)
    (k : Nat) (hk : k < r.cutoff) (q : ByteArray)
    (he : (L[k]'(lt_trans hk r.hc)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.count then 64 else 256)
    (ht : target s = lanes (trimMchg (l.width i) (L[k]'(lt_trans hk r.hc)).2))
    (hu : ¬ l.Competing i (L.take k) (q ++ l.header i) (L[k]'(lt_trans hk r.hc)).2) :
    let t := semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s
    Ready r (l.leaf p) t ∧ rd t.M crX = toWord (posE4 r.start L k) ∧
      rd t.M crQn = toWord (L[k]'(lt_trans hk r.hc)).1.size := by
  have hi := lt_of_le_of_lt (hid ▸ Nat.div_le_self (l.leaf p) (2^shift) : i ≤ l.leaf p)
    (l.leaf_range p hp).2
  obtain ⟨b,hb,hlo,hfd,hix⟩ := seek_exact r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted
    l i hi r.cutoff r.hc s h.inv h.ptr h.sep p shift hp hshift h.position hid tag htag st hst
    h.ix k hk q he hlen ht r.unique hu
  let I := crTape c π L
  let a := l.seek shift tag st r.base r.slot
  let u := semXIR I a s
  have wf := (seek_static l shift tag st r.base r.slot 0).1
  have lo : LoK a := ⟨by simp +decide [address,LoK,Prim.dst,crK,rHdr,regs],loK_lookMchgDyn ..⟩
  have hm := inv_sem I wf h.inv
  have high := hframeK I a s lo
  have low : ∀ x ∈ [crP,crOk,crSep], rd u.M x = rd s.M x := by
    intro x hx
    apply frame I a s wf h.inv
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx
    · simp only [a,seek,Writes,not_or]
      refine ⟨(address_static l shift tag 0).2.2.2.2.2 x ?_ ?_,nw_lookMchgDyn _ _ _ ?_ ?_ ?_⟩ <;>
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx <;>
        rcases hx with rfl|rfl|rfl <;> decide
  have hk' := lt_trans hk r.hc
  have small := r.dom.small
  have pos := r.dom.posE_lt hk'
  obtain ⟨hx,hn⟩ := cr_get_sem r.hb r.hb' r.hp I u hm (b := b) (x := posE4 r.start L k)
    (by omega) (by omega) hlo (by rw [high _ (r.hb.trans (Nat.le_add_right _ _)),h.ix b hb,hix])
  have hg : LoK (crGet r.base) := by simp +decide [crGet,LoK,Prim.dst,regs,crK,crAd,crX,crQn]
  have high' := hframeK I _ u hg
  have low' : ∀ x ∈ [crP,crOk,crSep], rd (semXIR I (crGet r.base) u).M x = rd s.M x := by
    intro x hx'
    refine Eq.trans (frame I _ u cr_wf_get hm x ?_ ?_) (low x hx')
    · exact (by decide : ∀ x ∈ [crP,crOk,crSep], x < regs) x hx'
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx'
      rcases hx' with rfl|rfl|rfl <;> simp +decide [crGet,Writes,Prim.dst]
  dsimp only
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_right (by decide)]
  refine ⟨⟨inv_sem I cr_wf_get hm,?_,(low' crSep (by simp)).trans h.sep,?_,
    (low' crP (by simp)).trans h.position,(low' crOk (by simp)).trans h.ok⟩,hx,hn.trans (cr_tp_len r.dom hk')⟩
  · exact (high' _ r.hs).trans ((high _ r.hs).trans h.ptr)
  · intro j hj
    have hj' := r.hb.trans (Nat.le_add_right r.base j)
    exact (high' _ hj').trans ((high _ hj').trans (h.ix j hj))

end Packed674.Layer

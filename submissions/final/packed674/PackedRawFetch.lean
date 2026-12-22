import PackedMiss

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 260000
variable {c : Digest} {π : Proof} {L : Log}


def Matches (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest) (k : Nat) :=
  keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) =
    toWord (if i < l.count then 0 else 2) :: hdr5Word (l.nodeTag i) (l.idx * 2^29+i) ::
      packBytes t.toList

theorem matching_size (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) (h : l.Matches r i t k) :
    L[k].1.size = if i < l.count then 69 else 261 := by
  simp only [Matches,keyPrefixT,crTape,List.cons.injEq] at h
  have st := h.1
  rw [tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk] at st
  have ht := congrArg BitVec.toNat st
  rw [toNat_toWord (by have := sortTagLen_lt L[k].1.size; omega),
      toNat_toWord (by split <;> decide)] at ht
  split at ht
  next hi => rw [ite_eq_left hi]; exact (sortTagLen_eq_mchg (st := 0) (by decide) _).mp ht
  next hi => rw [ite_eq_right hi]; exact (sortTagLen_eq_mchg (st := 2) (by decide) _).mp ht

-- Prefix-only lookup, including malformed inputs with a matching sort key.
def keyMatch (l : Layer) (i : Nat) (t : Digest) (e : ByteArray × Digest) : Bool :=
  decide (e.1.size = (if i < l.count then 69 else 261) ∧
    mchgHdr5OfQuery e.1 = hdr5Word (l.nodeTag i) (l.idx * 2^29+i) ∧
    lanes (trimMchg (l.width i) e.2) = packBytes t.toList)

def firstKey (l : Layer) (pre : Log) (i : Nat) (t : Digest) :=
  pre.find? (l.keyMatch i t)

theorem matches_iff (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < L.length) :
    l.Matches r i t k ↔ l.keyMatch i t L[k] = true := by
  rw [keyMatch,decide_eq_true_eq]
  have helper (sz : L[k].1.size = if i < l.count then 69 else 261) :
      mchgHdrKey (crTape c π L) (toWord (posE4 r.start L k)) = mchgHdr5OfQuery L[k].1 := by
    rw [crTape,mchgHdrKey_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,
      ite_eq_left (by rw [sz]; split <;> decide)]
  constructor
  · intro h
    have sz := matching_size l r i t hk h
    simp only [Matches,keyPrefixT,List.cons.injEq] at h
    exact ⟨sz,(helper sz).symm.trans h.2.1,
      (tape_answer c π L r.dom.hs r.dom.hq r.dom.ht hk l i h.2.1).symm.trans h.2.2⟩
  · rintro ⟨sz,hdr,ans⟩
    have key := (helper sz).trans hdr
    simp only [Matches,keyPrefixT,List.cons.injEq]
    refine ⟨?_,key,(tape_answer c π L r.dom.hs r.dom.hq r.dom.ht hk l i key).trans ans⟩
    rw [crTape,tagW_entry4 c π L r.dom.hs r.dom.hq r.dom.ht hk,sz]
    split <;> rfl

theorem firstKey_hit (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    {k : Nat} (hk : k < r.cutoff) (h : l.Matches r i t k)
    (first : ∀ j < k, ¬ l.Matches r i t j) :
    l.firstKey (L.take r.cutoff) i t = some (L[k]'(lt_trans hk r.hc)) := by
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨(matches_iff l r i t _).mp h,k,by rw [List.length_take]; exact lt_min hk (lt_trans hk r.hc),
    List.getElem_take,?_⟩
  intro j hj
  rw [List.getElem_take]
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr (fun e => first j hj ((matches_iff l r i t _).mpr e))

theorem firstKey_miss (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest)
    (miss : l.Missing r i t) : l.firstKey (L.take r.cutoff) i t = none := by
  apply List.find?_eq_none.mpr
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_take]
  rw [List.length_take] at hj
  exact fun h => miss j (lt_min_iff.mp hj).1 ((matches_iff l r i t _).mpr h)

theorem seek_match (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (s : St) (h : Ready r (l.leaf p) s) (t : Digest) (ht : target s = lanes t)
    (tag : UInt8) (htag : tag = l.nodeTag i) (st : Nat) (hst : st = if i < l.count then 0 else 2)
    (k : Nat) (hk : k < r.cutoff) (matchKey : l.Matches r i t k)
    (first : ∀ j < k, ¬ l.Matches r i t j) :
    let v := semXIR (crTape c π L) (l.seek shift tag st r.base r.slot) s
    ∃ b < L.length, rd v.M rLo = toWord b ∧ rd v.M rFd = 1 ∧
      r.index b = toWord (posE4 r.start L k) := by
  subst tag st
  let I := crTape c π L
  let a := l.address shift (l.nodeTag i)
  have wf := (address_static l shift (l.nodeTag i) 0).1
  have high := hframe I a s (by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs])
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.nodeTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := address_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < l.count then 0 else 2
  have bound : st ≤ 2 := by unfold st; split <;> decide
  have res := (packed_lookup_cases r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base+x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]; exact ht)).2 k hk matchKey first
  rw [seek,semXIR_seq]
  exact res

theorem fetch_split (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (t : Digest) (tag : UInt8) (htag : tag = l.nodeTag i)
    (st : Nat) (hst : st = if i < l.count then 0 else 2) :
    (l.firstKey (L.take r.cutoff) i t = none ∧ ∀ s : St, Ready r (l.leaf p) s → target s = lanes t →
      rd (semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s).M crOk = 0) ∨
    ∃ k, ∃ hk : k < L.length, l.firstKey (L.take r.cutoff) i t = some L[k] ∧ L[k].1.size = (if i < l.count then 69 else 261) ∧
      ∀ s : St, Ready r (l.leaf p) s → target s = lanes t →
        let u := semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s
        Ready r (l.leaf p) u ∧ rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size := by
  classical
  by_cases miss : l.Missing r i t
  · exact .inl ⟨firstKey_miss l r i t miss,fun s h ht => fetch_missing l r p shift i hp hshift hid s h t ht tag htag st hst miss⟩
  have ex : ∃ k, k < r.cutoff ∧ l.Matches r i t k := by
    by_contra! h
    exact miss h
  let k := Nat.find ex
  obtain ⟨hk,matchKey⟩ := Nat.find_spec ex
  have first : ∀ j < k, ¬ l.Matches r i t j := fun j hj hm =>
    Nat.find_min ex hj ⟨lt_trans hj hk,hm⟩
  refine .inr ⟨k,lt_trans hk r.hc,firstKey_hit l r i t hk matchKey first,matching_size l r i t (lt_trans hk r.hc) matchKey,?_⟩
  intro s h ht
  obtain ⟨b,hb,hlo,hfd,hix⟩ := seek_match l r p shift i hp hshift hid s h t ht tag htag st hst k hk matchKey first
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
    (by omega) (by unfold k; omega) hlo (by rw [high _ (r.hb.trans (Nat.le_add_right _ _)),h.ix b hb,hix])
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

import PackedSearch
import PackedHeapAddress

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle

-- Only the heap position and the sought digest vary between rows
-- of the same depth. The layer, shift, tag and sort class are static.
def seek (l : Layer) (shift : Nat) (tag : UInt8) (st bX pLAddr : Nat) : XIR :=
  .seq (l.address shift tag) (lookMchgDyn st bX pLAddr)

theorem seek_static (l : Layer) (shift : Nat) (tag : UInt8) (st bX pLAddr t : Nat) :
    let a := l.seek shift tag st bX pLAddr
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a = 12 + lookMchgDynSize st ∧ cost a t = 12 + lookMchgDynCost st := by
  obtain ⟨wf,nl,sz,ct,out,_⟩ := address_static l shift tag t
  refine ⟨⟨wf,wf_lookMchgDyn ..⟩,⟨nl,noLoopT_lookMchgDyn ..⟩,?_⟩
  simp only [seek,hasOut,out,hasOut_lookMchgDyn,Bool.or_self,sizeIR,sz,sizeIR_lookMchgDyn,
    cost,ct,cost_lookMchgDyn]
  refine ⟨trivial,?_,?_⟩ <;> omega

theorem seek_exact {bX pL pLAddr : Nat} {c : Digest} {π : Proof} {L : Log}
    (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (hpR : regs ≤ pLAddr) (hp64 : pLAddr < 2 ^ 64)
    (hD : RdDom pL c π L) {Xi : Nat → Word} (hX : SortedT4 pL (crTape c π L) L Xi)
    (l : Layer) (i : Nat) (hi : i < 2*l.count) (jSep : Nat) (hjSep : jSep < L.length)
    (s : St) (hM : Inv s.M) (hPL : rd s.M pLAddr = toWord pL)
    (hSep : rd s.M crSep = toWord (posE4 pL L jSep))
    (p shift : Nat) (hp : p < l.count) (hshift : shift < 64)
    (hreg : rd s.M crP = toWord (l.leaf p)) (hid : l.leaf p / 2^shift = i)
    (tag : UInt8) (htag : tag = l.nodeTag i)
    (st : Nat) (hst : st = if i < l.count then 0 else 2)
    (hXs : ∀ a < L.length, rd s.M (bX+a) = Xi a)
    (k : Nat) (hkj : k < jSep) (q : ByteArray)
    (he : (L[k]'(lt_trans hkj hjSep)).1 = q ++ l.header i)
    (hlen : q.size = if i < l.count then 64 else 256)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] =
      lanes (trimMchg (l.width i) (L[k]'(lt_trans hkj hjSep)).2))
    (hd : (L.map Prod.fst).Nodup)
    (hu : ¬ l.Competing i (L.take k) (q ++ l.header i) (L[k]'(lt_trans hkj hjSep)).2) :
    let s' := semXIR (crTape c π L) (l.seek shift tag st bX pLAddr) s
    ∃ b < L.length,
      rd s'.M rLo = toWord b ∧ rd s'.M rFd = 1 ∧ Xi b = toWord (posE4 pL L k) := by
  subst st tag
  let I := crTape c π L
  let a := l.address shift (l.nodeTag i)
  have wf := (address_static l shift (l.nodeTag i) 0).1
  have lo : Lo a := by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs]
  have high := hframe I a s lo
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf hM
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.nodeTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := address_sem l I s hM p shift hp hshift hreg
  dsimp only at hh
  rw [hid] at hh
  simp only [seek,semXIR_seq]
  apply lookup_exact hbX hbX2 hpL hpR hp64 hD hX l i hi jSep hjSep
    (semXIR I a s) (inv_sem I wf hM) ((high pLAddr hpR).trans hPL)
    ((fr crSep (by simp)).trans hSep) hh (fun x hx =>
      (high (bX+x) (by omega)).trans (hXs x hx)) k hkj q he hlen _ hd hu
  rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]
  exact hT
end Packed674.Layer

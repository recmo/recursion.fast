import PackedReadRow

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 260000
variable {c : Digest} {π : Proof} {L : Log}

def Missing (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest) :=
  ∀ k < r.cutoff, keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) ≠
    toWord (if i < l.count then 0 else 2) :: hdr5Word (l.nodeTag i) (l.idx * 2^29+i) ::
      packBytes t.toList

theorem fetch_missing (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (s : St) (h : Ready r (l.leaf p) s) (t : Digest) (ht : target s = lanes t)
    (tag : UInt8) (htag : tag = l.nodeTag i) (st : Nat) (hst : st = if i < l.count then 0 else 2)
    (miss : l.Missing r i t) :
    rd (semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s).M crOk = 0 := by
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
      (by rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]; exact ht)).1 miss
  let v := semXIR I (l.seek shift (l.nodeTag i) st r.base r.slot) s
  have hv : Inv v.M := inv_sem I (seek_static l shift _ st r.base r.slot 0).1 h.inv
  have hfd : rd v.M rFd = 0 := by unfold v seek; rw [semXIR_seq]; exact res
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_left rfl]
  change rd (semXIR I (.blk [.const crOk 0]) v).M crOk = 0
  rw [kc_blk_rd (by simp [Prim.dst,crOk]) I v hv.1]
  simp [kcEval,kcStep,upd]

theorem fetch_zero (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : rd s.M crOk = 0) (shift : Nat) (tag : UInt8) (st b slot : Nat) :
    rd (semXIR I (l.fetch shift tag st b slot) s).M crOk = 0 := by
  let v := semXIR I (l.seek shift tag st b slot) s
  have wf := (seek_static l shift tag st b slot 0).1
  have hv : Inv v.M := inv_sem I wf hs
  have keep : rd v.M crOk = 0 := by
    refine (frame I _ s wf hs crOk (by decide) ?_).trans hz
    exact not_or.mpr ⟨(address_static l shift tag 0).2.2.2.2.2 _ (by decide) (by decide),
      nw_lookMchgDyn _ _ _ (by decide) (by decide) (by decide)⟩
  rw [fetch,semXIR_seq,semXIR_ite]
  split
  · change rd (semXIR I (.blk [.const crOk 0]) v).M crOk = 0
    rw [kc_blk_rd (by simp [Prim.dst,crOk]) I v hv.1]
    simp [kcEval,kcStep,upd]
  · exact (frame I _ v cr_wf_get hv crOk (by decide) (by simp +decide [crGet,Writes,Prim.dst])).trans keep

end Packed674.Layer

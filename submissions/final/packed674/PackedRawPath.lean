import PackedRawWalk

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 320000
variable {c : Digest} {π : Proof} {L : Log}
attribute [local irreducible] walk fetch

structure Reads (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) (row : ByteArray) : Prop where
  range : p < l.count
  size : row.size = 256
  run : ∀ s : St, Ready r (l.leaf p) s → target s = lanes root →
    let u := semXIR (crTape c π L) (l.path r.base r.slot (l.leaf p).log2) s
    Ready r (l.leaf p) u ∧ ∃ k, ∃ hk : k < L.length, ∃ suffix : ByteArray,
      L[k].1 = row ++ suffix ∧ rd u.M crX = toWord (posE4 r.start L k) ∧
        rd u.M crQn = toWord L[k].1.size

theorem reads_of_opened (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) (row : ByteArray)
    (op : l.Opened root (L.take r.cutoff) p row) (hc : l.Clear r root p) :
    l.Reads r root p row := by
  refine ⟨op.1,op.2.1,fun s h ht => ?_⟩
  obtain ⟨hu,k,hk,eq,hx,hn⟩ := path_sem l r p root hc row op s h ht
  exact ⟨hu,k,hk,_,eq,hx,hn⟩

theorem path_split (l : Layer) (r : Reader c π L) (p : Nat) (hp : p < l.count)
    (root : Digest) :
    (l.prefixRow (L.take r.cutoff) root p = none ∧ ∀ s : St, Ready r (l.leaf p) s → target s = lanes root →
      rd (semXIR (crTape c π L) (l.path r.base r.slot (l.leaf p).log2) s).M crOk = 0) ∨
    ∃ row, l.prefixRow (L.take r.cutoff) root p = some row ∧ l.Reads r root p row := by
  let I := crTape c π L
  have wf := (walk_static l r.base r.slot 0 (l.leaf p).log2 0).1
  rcases walk_split l r p hp root 0 (l.leaf p).log2 (by simp) with ⟨lost,dead⟩|⟨t,prev,hit⟩
  · left
    refine ⟨by simp [prefixRow,lost],?_⟩
    intro s h ht
    rw [path,semXIR_seq]
    exact fetch_zero l I _ (inv_sem I wf h.inv) (dead s h ht) _ _ _ _ _
  rcases fetch_split l r p 0 (l.leaf p) hp (by decide) (by simp) t _ (leaf_tag l p hp) 2
      (by rw [ite_eq_right (not_lt.mpr (l.leaf_range p hp).1)]) with ⟨missing,dead⟩|⟨k,hk,key,len,found⟩
  · left
    refine ⟨by simp [prefixRow,prev,missing],?_⟩
    intro s h ht
    rw [path,semXIR_seq]
    exact dead _ (hit s h ht).1 (hit s h ht).2
  rw [ite_eq_right (not_lt.mpr (l.leaf_range p hp).1)] at len
  have split : L[k].1.extract 0 256 ++ L[k].1.extract 256 L[k].1.size = L[k].1 := by
    rw [Lvm6.Inner4Ary.Node.extract_append_extract _ (by decide) (by omega) le_rfl,
      Lvm6.CompactB.ByteArray.extract_self]
  refine .inr ⟨L[k].1.extract 0 256,by simp [prefixRow,prev,key],hp,by rw [ByteArray.size_extract,len]; decide,?_⟩
  intro s h ht
  obtain ⟨hu,hx,hn⟩ := found _ (hit s h ht).1 (hit s h ht).2
  dsimp only
  rw [path,semXIR_seq]
  exact ⟨hu,k,hk,_,split.symm,hx,hn⟩

attribute [local irreducible] path copyRow

theorem read_row_sem {c : Digest} {π : Proof} {L : Log} (l : Layer) (r : Reader c π L)
    (p : Nat) (root : Digest) (row : ByteArray)
    (op : l.Reads r root p row)
    (s : St) (h : Ready r (l.leaf p) s) (ht : target s = lanes root)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let depth := if p < l.deep then l.height else l.height-1
    let u := semXIR (crTape c π L) (l.readRow r.base r.slot depth) s
    Inv u.M ∧ rd u.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd u.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd u.M y = rd s.M y) := by
  let I := crTape c π L
  let a := l.path r.base r.slot (l.leaf p).log2
  obtain ⟨hr,k,hk,_,he,hx,hn⟩ := op.run s h ht
  obtain ⟨wf,lo,_,_,nw,_⟩ := path_static l r.base r.slot (l.leaf p).log2 0
  have hw' := (frame I a s wf h.inv crWA (by decide) nw).trans hw
  obtain ⟨hm,hwa,wds,fr⟩ := copy_sem r (semXIR I a s) hr.inv dst ha ha'
    (by rw [size_sem]; exact hsz) hw' k hk hx hn row _ he op.size
  dsimp only
  rw [← leaf_depth l p op.range,readRow,semXIR_seq,semXIR_ite,hr.ok,ite_eq_right (by decide)]
  exact ⟨hm,hwa,wds,fun y hy hout => (fr y hy hout).trans (hframeK I a s lo y hy)⟩

end Packed674.Layer

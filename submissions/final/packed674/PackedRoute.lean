import PackedRawPath
import PackedSelection

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000

def offset (base : Nat) : XIR := .blk [
  .const crK (toWord base),.op .add crP crK cursor]

def prepare (l : Layer) : XIR :=
  .seq (.blk [.const crOk 1,.const crK (toWord l.deep),.op .ltu crB cursor crK])
    (.ite crB (offset (2^l.height)) (offset (l.count - l.deep)))

def route (l : Layer) (body : Nat → XIR) : XIR :=
  .seq l.prepare (.ite crB (body l.height) (body (l.height-1)))

theorem prepare_static (l : Layer) (t : Nat) :
    WF l.prepare ∧ LoK l.prepare ∧ NoLoopT l.prepare ∧ hasOut l.prepare = false ∧
    sizeIR l.prepare = 13 ∧ cost l.prepare t = 10 ∧
    ∀ x, x ≠ crP → x ≠ crOk → x ≠ crK → x ≠ crB → ¬ Writes l.prepare x := by
  simp +decide [prepare,offset,WF,LoK,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,
    crK,crOk,crB,crP,regs]
  grind

theorem prepare_sem (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M) (p : Nat)
    (hp : p < l.count) (hj : rd s.M cursor = toWord p) :
    let v := semXIR I l.prepare s
    rd v.M crP = toWord (l.leaf p) ∧ rd v.M crOk = 1 ∧
    rd v.M crB = (if p < l.deep then 1 else 0) := by
  let a := XIR.blk [.const crOk 1,.const crK (toWord l.deep),.op .ltu crB cursor crK]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a,WF,Prim.dst,crOk,crK,crB]) hs
  have he : l.deep ≤ l.count := by cases l <;> decide
  have hc : l.count < 2^64 := by cases l <;> decide
  have cmp : (toWord p < toWord l.deep) ↔ p < l.deep := by
    rw [BitVec.lt_def,toNat_toWord (lt_trans hp hc),toNat_toWord (lt_of_le_of_lt he hc)]
  have flag : rd u.M crB = if p < l.deep then 1 else 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,crOk,crK,crB]) I s hs.1]
    change (if rd s.M cursor < toWord l.deep then (1:Word) else 0) = _
    simp only [hj,cmp]
  have put (b : Nat) :
      let v := semXIR I (offset b) u
      rd v.M crP = toWord (b+p) ∧ rd v.M crOk = 1 ∧
        rd v.M crB = if p < l.deep then 1 else 0 := by
    dsimp only
    rw [offset,kc_blk_rd (by simp [Prim.dst,crK,crP]) I u hm.1]
    change XOp.add.eval (toWord b) (rd u.M cursor) = _ ∧ rd u.M crOk = 1 ∧ rd u.M crB = _
    refine ⟨?_,?_,flag⟩ <;> unfold u a <;>
      rw [kc_blk_rd (by simp [Prim.dst,crOk,crK,crB]) I s hs.1]
    · change XOp.add.eval (toWord b) (rd s.M cursor) = _
      rw [hj,add_toWord]
    · rfl
  change let v := semXIR I (.ite crB (offset (2^l.height)) (offset (l.count-l.deep))) u
         rd v.M crP = _ ∧ rd v.M crOk = 1 ∧ rd v.M crB = _
  dsimp only
  rw [semXIR_ite,flag,leaf]
  by_cases h : p < l.deep
  · simpa only [ite_eq_left h,ite_eq_right (by decide : (1:Word) ≠ 0)] using put (2^l.height)
  · simpa only [ite_eq_right h,ite_true,show l.count+p-l.deep = l.count-l.deep+p by omega]
      using put (l.count-l.deep)

theorem route_sem (l : Layer) (body : Nat → XIR) (I : Array Word) (s : St)
    (hs : Inv s.M) (p : Nat) (hp : p < l.count) (hj : rd s.M cursor = toWord p) :
    semXIR I (l.route body) s =
    semXIR I (body (if p < l.deep then l.height else l.height-1)) (semXIR I l.prepare s) := by
  rw [route,semXIR_seq,semXIR_ite,(prepare_sem l I s hs p hp hj).2.2]
  split <;> simp

end Packed674.Layer

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
variable {c : Digest} {π : Proof} {L : Log}
set_option maxRecDepth 5000

structure Primed (r : Reader c π L) (root : Digest) (p : Nat) (s : St) : Prop where
  inv : Inv s.M
  ptr : rd s.M r.slot = toWord r.start
  sep : rd s.M crSep = toWord (posE4 r.start L r.cutoff)
  ix : ∀ a < L.length, rd s.M (r.base+a) = r.index a
  position : rd s.M cursor = toWord p
  digest : target s = lanes root

theorem prepared (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat)
    (s : St) (h : Primed r root p s) (hp : p < l.count) :
    let v := semXIR (crTape c π L) l.prepare s
    Ready r (l.leaf p) v ∧ target v = lanes root ∧ rd v.M crWA = rd s.M crWA := by
  let I := crTape c π L
  obtain ⟨wf,lo,_,_,_,_,nw⟩ := prepare_static l 0
  have high := hframeK I _ s lo
  have low : ∀ z ∈ [crSep,crWA,rQ0,rQ1,rQ2,rQ3], rd (semXIR I l.prepare s).M z = rd s.M z := by
    intro z hz
    apply frame I _ s wf h.inv
    · exact (by decide : ∀ j ∈ [crSep,crWA,rQ0,rQ1,rQ2,rQ3], j < regs) z hz
    · apply nw <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨pos,ok,_⟩ := prepare_sem l I s h.inv p hp h.position
  refine ⟨⟨inv_sem I wf h.inv,(high _ r.hs).trans h.ptr,(low _ (by simp)).trans h.sep,
    fun j hj => (high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix j hj),pos,ok⟩,
    ?_,low _ (by simp)⟩
  change target (semXIR I l.prepare s) = _
  unfold target
  rw [low rQ0 (by simp),low rQ1 (by simp),low rQ2 (by simp),low rQ3 (by simp)]
  exact h.digest

def routedRead (l : Layer) (b slot : Nat) := l.route (l.readRow b slot)

theorem routed_sem (l : Layer) (r : Reader c π L) (p : Nat) (root : Digest) (row : ByteArray) (op : l.Reads r root p row)
    (s : St) (h : Primed r root p s)
    (dst : Nat) (ha : regs ≤ dst) (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) :
    let u := semXIR (crTape c π L) (l.routedRead r.base r.slot) s
    Inv u.M ∧ rd u.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd u.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd u.M y = rd s.M y) := by
  let I := crTape c π L
  obtain ⟨hr,ht,hw'⟩ := prepared l r root p s h op.range
  obtain ⟨hu,hn,hv,hf⟩ := l.read_row_sem r p root row op _ hr ht dst ha ha'
    (by rw [size_sem]; exact hsz) (hw'.trans hw)
  dsimp only
  rw [routedRead,route_sem _ _ _ _ h.inv p op.range h.position]
  exact ⟨hu,hn,hv,fun y hy ho =>
    (hf y hy ho).trans (hframeK I _ s (prepare_static l 0).2.1 y hy)⟩

theorem path_frame (l : Layer) (b slot depth z : Nat) (hz : 186 ≤ z) :
    ¬ Writes (l.path b slot depth) z := by
  have f (shift st : Nat) (tag : UInt8) : ¬ Writes (l.fetch shift tag st b slot) z := by
    have low : ∀ x ∈ [crK,rHdr,crAd,crX,crQn,crOk], x ≠ z := by
      intro x hx
      exact ne_of_lt (lt_of_lt_of_le ((by decide : ∀ j ∈ [crK,rHdr,crAd,crX,crQn,crOk], j < 186) x hx) hz)
    have h1 := (address_static l shift tag 0).2.2.2.2.2 z (low _ (by simp)).symm (low _ (by simp)).symm
    have h2 := nw_lookMchgDyn st b slot (r := z) (by omega)
      (by unfold rHa; omega) (by unfold rMkM; omega)
    simp only [fetch,seek,Writes,not_or]
    refine ⟨⟨h1,h2⟩,?_⟩
    simp [crGet,Writes,Prim.dst,crK,crAd,crX,crQn,crOk]; omega
  have w (shift d : Nat) : ¬ Writes (l.walk b slot shift d) z := by
    induction d generalizing shift with
    | zero => simp [walk,Writes]
    | succ d ih =>
      rw [walk]
      refine not_or.mpr ⟨ih _,not_or.mpr ⟨f _ _ _,?_⟩⟩
      simp [half,crChildPs,crLd4,Writes,Prim.dst,crHc,crB,crK,crTA,rQ0,rQ1,rQ2,rQ3]; omega
  exact not_or.mpr ⟨w _ _,f _ _ _⟩

theorem routed_static (l : Layer) (b slot t : Nat) :
    let a := l.routedRead b slot
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 20515 ∧ cost a t ≤ 185200 ∧
      ∀ z, 186 ≤ z → ¬ Writes a z := by
  obtain ⟨w,_,n,o,s,c,f⟩ := prepare_static l t
  obtain ⟨w1,n1,o1,s1,c1⟩ := row_static l b slot l.height t
  obtain ⟨w2,n2,o2,s2,c2⟩ := row_static l b slot (l.height-1) t
  have hh : l.height ≤ 23 := by cases l <;> decide
  refine ⟨⟨w,w1,w2⟩,⟨n,n1,n2⟩,?_,?_,?_,?_⟩
  · simp [routedRead,route,hasOut,o,o1,o2]
  · simp only [routedRead,route,sizeIR,s]; omega
  · simp only [routedRead,route,cost,c]; omega
  · intro z hz
    have h0 := f z (by unfold crP; omega) (by unfold crOk; omega)
      (by unfold crK; omega) (by unfold crB; omega)
    have cp : ¬ Writes copyRow z := by
      simp [copyRow,crCopyG,crZeroG,crZeroBody,crCopyBody,Writes,Prim.dst,crQe,crCw,crNw,
        crV,crK,crMk,cr8,crWA,crTA,cTmp]; omega
    simp [routedRead,route,readRow,Writes,h0,cp,path_frame l b slot _ z hz]

end Packed674.Layer

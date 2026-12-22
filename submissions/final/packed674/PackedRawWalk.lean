import PackedRawFetch

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 320000
variable {c : Digest} {π : Proof} {L : Log}

theorem half_raw (r : Reader c π L) (s : St) (pos bit k : Nat) (h : Ready r pos s)
    (hp : pos < 2^64) (hb : bit + 1 < 64) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k))
    (hs : 64 ≤ L[k].1.size) :
    target (semXIR (crTape c π L) (half bit) s) =
      lanes (if pos / 2^bit % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32) := by
  let I := crTape c π L
  let a := XIR.blk [.const crHc (toWord (bit+1))]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a,WF,Prim.dst,crHc]) h.inv
  have rf (z : Nat) (hn : z ≠ crHc) : rd u.M z = rd s.M z := by
    simp [u,a,semXIR,runPrims,Prim.run,rd_set_ne,Ne.symm hn]
  have hc : rd u.M crHc = toWord (bit+1) := by
    have := h.inv.1
    simp only [u,a,semXIR,runPrims,List.foldl,Prim.run,rd_set_self
      (show crHc < s.M.size by unfold crHc regs at *; omega)]
  have addr := cr_child_sem I u hm hp hb ((rf crX (by decide)).trans hx)
    ((rf crP (by decide)).trans h.position) hc
  have ht := r.dom.posE_lt hk
  unfold half target
  rw [semXIR_seq,semXIR_seq,cr_ld4_sem I _ (inv_sem I cr_wf_child hm) (by omega) addr,
    cr_child_words_ge64 r.dom hk hs (by omega)]
  rfl

attribute [local irreducible] fetch half

def prefixWalk (l : Layer) (pre : Log) (p : Nat) (root : Digest) : Nat → Nat → Option Digest
  | _, 0 => some root
  | shift, d+1 => do
    let t ← l.prefixWalk pre p root (shift+1) d
    let e ← l.firstKey pre (l.leaf p / 2^(shift+1)) t
    return if l.leaf p / 2^shift % 2 = 0 then xWin e.1 0 else xWin e.1 32

def prefixRow (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Option ByteArray := do
  let t ← l.prefixWalk pre p root 0 (l.leaf p).log2
  let e ← l.firstKey pre (l.leaf p) t
  return e.1.extract 0 256

theorem walk_split (l : Layer) (r : Reader c π L) (p : Nat) (hp : p < l.count)
    (root : Digest) (shift d : Nat) (depth : shift+d = (l.leaf p).log2) :
    (l.prefixWalk (L.take r.cutoff) p root shift d = none ∧ ∀ s : St, Ready r (l.leaf p) s → target s = lanes root →
      rd (semXIR (crTape c π L) (l.walk r.base r.slot shift d) s).M crOk = 0) ∨
    ∃ t : Digest, l.prefixWalk (L.take r.cutoff) p root shift d = some t ∧ ∀ s : St, Ready r (l.leaf p) s → target s = lanes root →
      let u := semXIR (crTape c π L) (l.walk r.base r.slot shift d) s
      Ready r (l.leaf p) u ∧ target u = lanes t := by
  induction d generalizing shift with
  | zero =>
    right
    exact ⟨root,by rw [prefixWalk],fun s h ht => by rw [walk]; exact ⟨h,ht⟩⟩
  | succ d ih =>
    let I := crTape c π L
    let i := l.leaf p / 2^(shift+1)
    have hd : (l.leaf p).log2 < 64 := by
      rw [leaf_depth l p hp]; split <;> cases l <;> decide
    have hr := l.leaf_range p hp
    have big : 0 < l.leaf p := lt_of_lt_of_le (by cases l <;> decide) hr.1
    have size := (Nat.log2_eq_iff big.ne').mp rfl
    have div : 2^d ≤ i ∧ i < 2^(d+1) := by
      unfold i
      rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),← pow_add,← pow_add,
        show d+(shift+1) = (l.leaf p).log2 by omega,show d+1+(shift+1) = (l.leaf p).log2+1 by omega]
      exact size
    have hi : 0 < i := lt_of_lt_of_le (by positivity) div.1
    have di : i.log2 = d := (Nat.log2_eq_iff hi.ne').mpr div
    have inner : i < l.count := by
      unfold i; rw [pow_succ,← Nat.div_div_eq_div_mul]
      have := Nat.div_le_self (l.leaf p) (2^shift)
      omega
    let a := l.walk r.base r.slot (shift+1) d
    let b := l.fetch (shift+1) (l.nodeTag (2^d)) 0 r.base r.slot
    have wa := (walk_static l r.base r.slot (shift+1) d 0).1
    have wb := (fetch_static l (shift+1) (l.nodeTag (2^d)) 0 r.base r.slot 0).1
    have keep (s : St) (hs : Inv s.M) :
        rd (semXIR I (l.walk r.base r.slot shift (d+1)) s).M crOk =
        rd (semXIR I b (semXIR I a s)).M crOk := by
      rw [walk,semXIR_seq,semXIR_seq]
      obtain ⟨wf,_,_,_,_,_,nw⟩ := half_static shift 0
      exact frame I _ _ wf (inv_sem I wb (inv_sem I wa hs)) _ (by decide) (nw _ (by simp))
    rcases ih (shift+1) (by omega) with ⟨lost,dead⟩|⟨t,prev,hit⟩
    · exact .inl ⟨by simp [prefixWalk,lost],fun s h ht => (keep s h.inv).trans
        (fetch_zero l I _ (inv_sem I wa h.inv) (dead s h ht) _ _ _ _ _)⟩
    rcases fetch_split l r p (shift+1) i hp (by omega) rfl t (l.nodeTag (2^d))
        (by rw [← di]; exact inner_tag l i hi inner) 0 (by rw [ite_eq_left inner]) with
      ⟨missing,absent⟩|⟨k,hk,key,len,found⟩
    · exact .inl ⟨by simp only [prefixWalk,prev,bind,Option.bind_some]; rw [show l.leaf p / 2^(shift+1) = i from rfl,missing]; rfl,fun s h ht => (keep s h.inv).trans (absent _ (hit s h ht).1 (hit s h ht).2)⟩
    right
    refine ⟨if l.leaf p / 2^shift % 2 = 0 then xWin L[k].1 0 else xWin L[k].1 32,?_,?_⟩
    · simp only [prefixWalk,prev,bind,Option.bind_some]; rw [show l.leaf p / 2^(shift+1) = i from rfl,key]; rfl
    intro s h ht
    obtain ⟨ready,hx,_⟩ := found _ (hit s h ht).1 (hit s h ht).2
    rw [ite_eq_left inner] at len
    have lim : l.count ≤ 5242880 := by cases l <;> decide
    dsimp only
    rw [walk,semXIR_seq,semXIR_seq]
    exact ⟨ready.half_frame I shift, half_raw r _ _ shift k ready (by omega) (by omega) hk hx (by omega)⟩

end Packed674.Layer

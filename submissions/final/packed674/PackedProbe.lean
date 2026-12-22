import PackedRecoverLayer
import PackedCoordinate

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000
set_option maxHeartbeats 140000

def stageRoot : XIR := .blk [
  .op .or rQ0 212 212, .op .or rQ1 213 213, .op .or rQ2 214 214, .op .or rQ3 215 215]

def prime (k : Fin 3) : XIR := .seq (restore k) stageRoot

def locate (k : Fin 3) : XIR :=
  .seq (prime k) ((tree k).route ((tree k).path XB.mem6B pLSlot))

def logical : XIR := .blk [.op .or crP cursor cursor]

def probePrefix (k : Fin 3) : XIR :=
  .seq (locate k) (.seq logical (Rows.coordinate k))

theorem prime_static (k : Fin 3) (t : Nat) :
    WF (prime k) ∧ LoK (prime k) ∧ NoLoopT (prime k) ∧ hasOut (prime k) = false ∧
    sizeIR (prime k) ≤ 51 ∧ cost (prime k) t ≤ 51 ∧
    ∀ z ∈ [cursor,196,209], ¬ Writes (prime k) z := by
  simp +decide [prime,stageRoot,restore,reload,WF,LoK,NoLoopT,hasOut,Writes,Prim.dst,regs,crSep,
    cursor,rQ0,rQ1,rQ2,rQ3,sizeIR,cost,blkSteps]

theorem locate_static (k : Fin 3) (t : Nat) :
    WF (locate k) ∧ LoK (locate k) ∧ NoLoopT (locate k) ∧ hasOut (locate k) = false ∧
    sizeIR (locate k) ≤ 20500 ∧ cost (locate k) t ≤ 185000 ∧
    ∀ z ∈ [cursor,196,209], ¬ Writes (locate k) z := by
  let l := tree k
  obtain ⟨w,lo,n,o,sz,ct,f⟩ := prime_static k t
  obtain ⟨wp,lp,np,op,sp,cp,fp⟩ := prepare_static l t
  obtain ⟨w1,l1,n1,o1,_,s1,c1⟩ := path_static l XB.mem6B pLSlot l.height t
  obtain ⟨w2,l2,n2,o2,_,s2,c2⟩ := path_static l XB.mem6B pLSlot (l.height-1) t
  have hh : l.height ≤ 23 := by unfold l; fin_cases k <;> decide
  refine ⟨⟨w,wp,w1,w2⟩,⟨lo,lp,l1,l2⟩,⟨n,np,n1,n2⟩,?_,?_,?_,?_⟩
  · simp only [locate,route,hasOut,show tree k = l from rfl,o,op,o1,o2,Bool.or_self]
  · simp only [locate,route,sizeIR,show tree k = l from rfl,sp]; omega
  · simp only [locate,route,cost,show tree k = l from rfl,cp]; omega
  · intro z hz
    have high : 186 ≤ z := by simp [cursor] at hz; omega
    have a := fp z (by unfold crP; omega) (by unfold crOk; omega)
      (by unfold crK; omega) (by unfold crB; omega)
    simp [locate,route,Writes,f _ hz,show tree k = l from rfl,a,path_frame l _ _ _ z high]

theorem prefix_static (k : Fin 3) (t : Nat) :
    Rows.SafeProbe (probePrefix k) ∧ LoK (probePrefix k) ∧ ¬ Writes (probePrefix k) 209 ∧
    sizeIR (probePrefix k) ≤ 20530 ∧ cost (probePrefix k) t ≤ 185030 := by
  obtain ⟨w,lo,n,o,sz,ct,f⟩ := locate_static k t
  obtain ⟨⟨wc,_,nc,oc,fc,_⟩,sc,cc⟩ := Rows.coord_static k
  have cl : LoK (Rows.coordinate k) := by simp [Rows.coordinate,Rows.addresses,LoK,Prim.dst,regs]
  have fr (z : Nat) (hz : z ∈ [cursor,196,209]) : ¬ Writes (probePrefix k) z := by
    have high : 195 ≤ z := by simp [cursor] at hz; omega
    simp [probePrefix,Writes,f z hz,logical,Rows.coordinate,Rows.addresses,Prim.dst,crP]
    omega
  refine ⟨⟨⟨w,by simp [logical,WF,Prim.dst,crP],wc⟩,⟨n,trivial,nc⟩,?_,
    fr _ (by simp),fr _ (by simp)⟩,⟨lo,by simp [logical,LoK,Prim.dst,regs,crP],cl⟩,
    fr _ (by simp),?_,?_⟩
  · simp [probePrefix,logical,hasOut,o,oc]
  · simp [probePrefix,logical,sizeIR,blkSteps,sc]; omega
  · simp [probePrefix,logical,cost,blkSteps,cc]; omega

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest}

theorem Staged.outside {M N : Mem} (st : Staged k r root M) (out : Rows.Outside M N) :
    Staged k r root N := by
  obtain ⟨lo,_,_,hb⟩ := header_bounds k
  have he (j : Nat) : rd N (headerAddr k+j) = rd M (headerAddr k+j) :=
    out.2.2 _ (hb.trans (Nat.le_add_right ..)) (.inr (lo.trans (Nat.le_add_right ..)))
  refine ⟨st.mem.trans_eq out.1.symm,st.base,st.slot,?_,?_,(he 0).trans st.sep,?_⟩
  · exact (out.2.2 _ r.hs (.inl (by rw [st.slot]; decide))).trans st.ptr
  · intro j hj
    have hi : Rows.positions + 65554 ≤ r.base := by rw [st.base]; decide
    exact (out.2.2 _ (r.hb.trans (Nat.le_add_right ..))
      (.inr (hi.trans (Nat.le_add_right ..)))).trans (st.index j hj)
  · simp only [storedRoot,he]; exact st.rootWords

theorem stageRoot_sem (I : Array Word) (s : St) (hs : X.Inv s.M) :
    target (semXIR I stageRoot s) = savedRoot s.M := by
  rw [stageRoot,target,kc_blk_rd (by simp [Prim.dst,rQ0,rQ1,rQ2,rQ3]) I s hs.1]
  change [XOp.or.eval (rd s.M 212) (rd s.M 212),XOp.or.eval (rd s.M 213) (rd s.M 213),
    XOp.or.eval (rd s.M 214) (rd s.M 214),XOp.or.eval (rd s.M 215) (rd s.M 215)] = _
  simp only [or_self_eval,savedRoot]

theorem prime_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) :
    Primed r root j (semXIR I (prime k) s) := by
  obtain ⟨wf,lo,_,_,_,_,nw⟩ := prime_static k 0
  have high := hframeK I (prime k) s lo
  obtain ⟨hv,sep,dig,_⟩ := restore_sem k I s hs
  let v := semXIR I (restore k) s
  refine ⟨inv_sem I wf hs,(high _ r.hs).trans st.ptr,?_,fun a ha =>
    (high _ (r.hb.trans (Nat.le_add_right ..))).trans (st.index a ha),
    (frame I _ s wf hs _ (by decide) (nw _ (by simp))).trans hj,?_⟩
  · rw [prime,semXIR_seq]
    exact (frame I _ v wf.2 hv crSep (by decide)
      (by simp +decide [stageRoot,Writes])).trans (sep.trans st.sep)
  · rw [prime,semXIR_seq,stageRoot_sem _ _ hv]
    exact dig.trans st.rootWords

theorem locate_sem (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) (row : ByteArray)
    (op : (tree k).Opened root (L.take r.cutoff) j row) (hc : (tree k).Clear r root j) :
    let v := semXIR (crTape c π L) (locate k) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length,
      L[a].1 = row ++ (tree k).header ((tree k).leaf j) ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size := by
  let I := crTape c π L
  have h := prime_sem I s hs st j hj
  obtain ⟨ready,digest,_⟩ := prepared (tree k) r root j _ h op.1
  obtain ⟨hv,hq⟩ := path_sem (tree k) r j root hc row op _ ready digest
  rw [locate,semXIR_seq,route_sem _ _ _ _ h.inv j op.1 h.position,← st.base,← st.slot,
    ← leaf_depth _ _ op.1]
  exact ⟨hv.ok,hq⟩

theorem locate_reads (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) (row : ByteArray)
    (op : (tree k).Reads r root j row) :
    let v := semXIR (crTape c π L) (locate k) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length, ∃ suffix : ByteArray,
      L[a].1 = row ++ suffix ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size := by
  let I := crTape c π L
  have h := prime_sem I s hs st j hj
  obtain ⟨ready,digest,_⟩ := prepared (tree k) r root j _ h op.range
  obtain ⟨hv,hq⟩ := op.run _ ready digest
  rw [locate,semXIR_seq,route_sem _ _ _ _ h.inv j op.range h.position,← st.base,← st.slot,
    ← leaf_depth _ _ op.range]
  exact ⟨hv.ok,hq⟩

theorem logical_sem (I : Array Word) (s : St) (hs : X.Inv s.M) :
    rd (semXIR I logical s).M crP = rd s.M cursor := by
  rw [logical,kc_blk_rd (by simp [Prim.dst,crP]) I s hs.1]
  exact or_self_eval _

theorem prefix_sem (k : Fin 3) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (j : Position k) (hj : rd s.M cursor = toWord j.val) :
    let u := semXIR I (probePrefix k) s
    let v := semXIR I (locate k) s
    X.Inv u.M ∧ rd u.M crP = toWord j.val ∧
      (if (rd u.M 192).toNat = 1 then some (rd u.M 187).toNat else none) =
        DomainLog.point s.M k.val j.val ∧
      (∀ z ∈ [crX,crQn,crOk], rd u.M z = rd v.M z) ∧
      rd u.M 209 = rd s.M 209 ∧ ∀ z, regs ≤ z → rd u.M z = rd s.M z := by
  obtain ⟨⟨wf,_,_,_,_⟩,lo,nw,_,_⟩ := prefix_static k 0
  obtain ⟨wl,ll,_,_,_,_,fl⟩ := locate_static k 0
  let v := semXIR I (locate k) s
  let w := semXIR I logical v
  have hv : X.Inv v.M := inv_sem I wl hs
  have ww : WF logical := by simp [logical,WF,Prim.dst,crP]
  have hw : X.Inv w.M := inv_sem I ww hv
  have hpos : rd w.M crP = toWord j.val := (logical_sem I v hv).trans
    ((frame I _ s wl hs cursor (by decide) (fl _ (by simp))).trans hj)
  obtain ⟨point,low⟩ := Rows.coord_sem k I w hw hpos j.isLt
  have high (z : Nat) (hz : regs ≤ z) : rd w.M z = rd s.M z :=
    (hframe I logical v (by simp [logical,Lo,Prim.dst,crP,regs]) z hz).trans (hframeK I _ s ll z hz)
  refine ⟨inv_sem I wf hs,?_,?_,?_,frame I _ s wf hs 209 (by decide) nw,hframeK I _ s lo⟩
  · rw [probePrefix,semXIR_seq,semXIR_seq]
    exact (low crP (by decide)).trans hpos
  · rw [probePrefix,semXIR_seq,semXIR_seq]
    refine point.trans ?_
    have hb : regs ≤ DomainLog.slot k.val (j.val / 4) :=
      le_trans (show regs ≤ DomainLog.base k.val by unfold DomainLog.base regs; omega) (Nat.le_add_right ..)
    simp only [DomainLog.point,high _ (hb.trans (Nat.le_add_right _ 4)),
      high _ (hb.trans (Nat.le_add_right _ (j.val%4)))]
  · intro z hz
    rw [probePrefix,semXIR_seq,semXIR_seq]
    refine (low z ?_).trans (frame I logical v ww hv z ?_ ?_) <;>
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz <;>
      rcases hz with rfl|rfl|rfl <;> simp +decide [logical,Writes]

end Packed674.Machine

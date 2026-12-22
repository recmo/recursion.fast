import PackedRootSearch

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 5000

def saveCut (k : Fin 3) : XIR :=
  .seq (.blk [.const 210 (toWord (headerAddr k))]) (.store 210 crSep)

def findCut (k : Fin 3) : XIR :=
  .seq ((tree k).rootSearch XB.mem6B pLSlot) (saveCut k)

theorem findCut_static (k : Fin 3) (t : Nat) :
    SafeStage (findCut k) ∧ hasOut (findCut k) = false ∧
    sizeIR (findCut k) ≤ 40 + lookMchgDynSize 0 ∧ cost (findCut k) t ≤ 40 + lookMchgDynCost 0 := by
  obtain ⟨wf,_,nl,o,sz,ct⟩ := rootSearch_static (tree k) XB.mem6B pLSlot t
  have hw : WF (findCut k) ∧ NoLoopT (findCut k) := by
    exact ⟨⟨wf,by simp +decide [saveCut,WF,Prim.dst]⟩,nl,by simp [saveCut,NoLoopT]⟩
  refine ⟨⟨hw.1,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩,?_⟩
  simp [findCut,saveCut,hasOut,o,sizeIR,cost,blkSteps] at *
  omega

theorem saveCut_sem (k : Fin 3) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (mem : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (saveCut k) s
    X.Inv t.M ∧ rd t.M (headerAddr k) = rd s.M crSep ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let v := semXIR I (.blk [.const 210 (toWord (headerAddr k))]) s
  have hv : X.Inv v.M := inv_sem I (by simp [WF,Prim.dst]) hs
  have addr : rd v.M 210 = toWord (headerAddr k) := by
    unfold v
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  have fr (a : Nat) (ne : a ≠ 210) : rd v.M a = rd s.M a := by
    unfold v
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,ne]
  have hlt : headerAddr k < XB.mem6B := by fin_cases k <;> decide
  obtain ⟨e,h,i⟩ := store_sem I v hv (by decide : 210 ≠ cTmp) (by decide : crSep ≠ cTmp)
    addr (header_bounds k).2.2.2 (by fin_cases k <;> decide) (by simpa [v] using hlt.trans_le mem)
  rw [saveCut,semXIR_seq]
  refine ⟨i,e.trans (fr _ (by decide)),fun a ha ne => ?_⟩
  unfold regs at ha
  exact (h a ne (by unfold cTmp; omega)).trans (fr a (by omega))

variable {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3} {j : Fin L.length}

theorem findCut_sem (r : Reader c π L) (entry : RootEntry (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (ready : Ready r ((tree k).leaf 0) s)
    (ht : Layer.target s = lanes root) (base : r.base = XB.mem6B) (slot : r.slot = pLSlot)
    (mem : XB.mem6B ≤ s.M.size) (stored : storedRoot k s.M = lanes root) :
    let t := semXIR (crTape c π L) (findCut k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := entry.successor} root t.M ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let I := crTape c π L
  let v := semXIR I ((tree k).rootSearch r.base r.slot) s
  obtain ⟨hv,sep,fr⟩ := entry.search r bound s ready ht
  obtain ⟨inv,hdr,keep⟩ := saveCut_sem k I v hv (by simpa [v] using mem)
  have frame (a : Nat) (ha : regs ≤ a) (ne : a ≠ headerAddr k) :=
    (keep a ha ne).trans (fr a ha)
  dsimp only
  rw [findCut,semXIR_seq,← base,← slot]
  refine ⟨inv,⟨by simpa only [size_sem] using mem,base,slot,?_,?_,hdr.trans sep,?_⟩,frame⟩
  · exact (frame r.slot r.hs (by rw [slot]; fin_cases k <;> decide)).trans ready.ptr
  · intro a ha
    have low : headerAddr k < r.base := by rw [base]; fin_cases k <;> decide
    exact (frame (r.base+a) (r.hb.trans (Nat.le_add_right ..)) (by omega)).trans (ready.ix a ha)
  · have hb := (header_bounds k).2.2.2
    unfold storedRoot at stored ⊢
    rw [frame _ (by omega) (by omega),frame _ (by omega) (by omega),
      frame _ (by omega) (by omega),frame _ (by omega) (by omega)]
    exact stored

end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000

theorem findCut_lookup {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3}
    {j : Fin L.length} (r : Reader c π L) (entry : RootEntry (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (ready : Ready r ((tree k).leaf 0) s)
    (ht : Layer.target s = lanes root) (base : r.base = XB.mem6B) (slot : r.slot = pLSlot)
    (mem : XB.mem6B ≤ s.M.size) (stored : storedRoot k s.M = lanes root)
    {p : Nat} {row : ByteArray} (op : (tree k).Opened root L p row)
    (hc : (tree k).Clear {r with cutoff := j.val+1, hc := entry.successor} root p)
    (early : ∀ shift i, (tree k).leaf p / 2^shift = i → 0 < i →
      ¬ (tree k).LateEdge root L (j.val+1) i)
    (position : rd (semXIR (crTape c π L) (findCut k) s).M cursor = toWord p) :
    let v := semXIR (crTape c π L) (.seq (findCut k) (locate k)) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length,
      L[a].1 = row ++ (tree k).header ((tree k).leaf p) ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size := by
  obtain ⟨inv,stage,_⟩ := findCut_sem r entry bound s ready ht base slot mem stored
  rw [semXIR_seq]
  exact locate_sem _ inv stage p position row (op.freeze entry.early early) hc

end Packed674.Machine

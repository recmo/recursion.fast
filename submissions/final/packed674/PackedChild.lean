import PackedCopy

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 4000

-- Pair queries already contain the masked digests. The heap index
-- determines which of the two consecutive 32-byte windows is needed.
def half (bit : Nat) : XIR :=
  .seq (.blk [.const crHc (toWord (bit+1))]) (.seq (.blk crChildPs) crLd4)

theorem half_static (bit t : Nat) :
    WF (half bit) ∧ LoK (half bit) ∧ NoLoopT (half bit) ∧ hasOut (half bit) = false ∧
    sizeIR (half bit) ≤ 40 ∧ cost (half bit) t ≤ 40 ∧
    ∀ x ∈ [crP,crOk,crSep,crWA], ¬ Writes (half bit) x := by
  refine ⟨⟨by simp +decide [WF,Prim.dst,crHc],cr_wf_child,cr_wf_ld4⟩,?_,?_,?_,?_,?_,?_⟩
  · simp +decide [half,LoK,crChildPs,crLd4,Prim.dst,regs]
  · simp [half,NoLoopT,crLd4]
  · simp [half,hasOut,crLd4]
  · simp +decide [half,crChildPs,crLd4,sizeIR,blkSteps]
  · simp +decide [half,crChildPs,crLd4,cost,blkSteps]
  · simp +decide [half,crChildPs,crLd4,Writes,Prim.dst]

theorem halves (x y : Digest) (b : ByteArray) (i : Nat) :
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ b
    lanes (if i = 0 then xWin q 0 else xWin q 32) = lanes (if i = 0 then x else y) := by
  let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ b
  have he : xQb q = x.toList ++ (y.toList ++ b.data.toList) := by
    simp [q,xQb,ByteArray.data_append,Vector.toList]
  have hx : (xWin q 0).toList = x.toList := by
    rw [xWin,he,List.drop_zero,cr_xDg_toList (by simp)]
    simp
  have hy : (xWin q 32).toList = y.toList := by
    rw [xWin,he,show (x.toList ++ (y.toList ++ b.data.toList)).drop 32 =
        y.toList ++ b.data.toList by simp,
      cr_xDg_toList (by simp)]
    simp
  change lanes (if i = 0 then xWin q 0 else xWin q 32) = _
  unfold lanes
  split <;> simp only [hx,hy]

variable {c : Digest} {π : Proof} {L : Log}

theorem Ready.half_frame {r : Reader c π L} {pos : Nat} {s : St} (h : Ready r pos s)
    (I : Array Word) (bit : Nat) : Ready r pos (semXIR I (half bit) s) := by
  obtain ⟨wf,lo,_,_,_,_,nw⟩ := half_static bit 0
  have high := hframeK I _ s lo
  have low (x : Nat) (hx : x ∈ [crP,crOk,crSep,crWA]) :=
    frame I _ s wf h.inv x ((by decide : ∀ i ∈ [crP,crOk,crSep,crWA], i < regs) x hx) (nw x hx)
  exact ⟨inv_sem I wf h.inv,(high _ r.hs).trans h.ptr,(low crSep (by simp)).trans h.sep,
    fun j hj => (high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix j hj),
    (low crP (by simp)).trans h.position,(low crOk (by simp)).trans h.ok⟩

theorem half_sem (r : Reader c π L) (s : St) (pos bit k : Nat) (h : Ready r pos s)
    (hp : pos < 2^64) (hb : bit + 1 < 64) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k))
    (x y : Digest) (b : ByteArray)
    (he : L[k].1 = ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ b) :
    target (semXIR (crTape c π L) (half bit) s) =
      lanes (if pos / 2^bit % 2 = 0 then x else y) := by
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
  have hs : 64 ≤ L[k].1.size := by
    rw [he,ByteArray.size_append,ByteArray.size_append]
    change 64 ≤ x.toArray.size + y.toArray.size + b.size
    rw [x.size_toArray,y.size_toArray]; omega
  have ht := r.dom.posE_lt hk
  unfold half target
  rw [semXIR_seq,semXIR_seq,cr_ld4_sem I _ (inv_sem I cr_wf_child hm) (by omega) addr,
    cr_child_words_ge64 r.dom hk hs (by omega),he]
  exact halves x y b _
end Packed674.Layer

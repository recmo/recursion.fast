import PackedExtLayout
import PackedProbe

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def beginRoot (k : Fin 3) : XIR :=
  .seq (.blk [.const cursor 0]) (.seq (prime k) (tree k).prepare)

theorem beginRoot_static (k : Fin 3) (t : Nat) :
    WF (beginRoot k) ∧ LoK (beginRoot k) ∧ NoLoopT (beginRoot k) ∧ hasOut (beginRoot k) = false ∧
    sizeIR (beginRoot k) ≤ 72 ∧ cost (beginRoot k) t ≤ 72 := by
  obtain ⟨wf,lo,n,o,sz,ct,_⟩ := prime_static k t
  obtain ⟨a,b,c,d,e,f,_⟩ := prepare_static (tree k) t
  refine ⟨⟨by simp +decide [WF],wf,a⟩,⟨by simp +decide [LoK],lo,b⟩,
    ⟨trivial,n,c⟩,?_,?_,?_⟩
  · simp [beginRoot,hasOut,o,d]
  · simp [beginRoot,sizeIR,e,blkSteps]; omega
  · simp [beginRoot,cost,f,blkSteps]; omega

variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem Staged.keep {M N : Mem} (st : Staged k r root M) (size : N.size = M.size)
    (fr : ∀ a, regs ≤ a → (a < RowFold.coeffBase ∨ XB.mem6B ≤ a) → rd N a = rd M a) :
    Staged k r root N := by
  have ha := (header_bounds k).2.2.2
  have hb := (header_bounds k).2.1
  refine ⟨size.symm ▸ st.mem,st.base,st.slot,
    (fr _ r.hs (.inl (by rw [st.slot]; decide))).trans st.ptr,
    fun a h => (fr _ (r.hb.trans (Nat.le_add_right ..))
      (.inr (by rw [st.base]; omega))).trans (st.index a h),
    (fr _ ha (.inl (by omega))).trans st.sep,?_⟩
  unfold storedRoot
  rw [fr _ (by omega) (.inl (by omega)),fr _ (by omega) (.inl (by omega)),
    fr _ (by omega) (.inl (by omega)),fr _ (by omega) (.inl (by omega))]
  exact st.rootWords

theorem beginRoot_sem (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M) :
    let t := semXIR (crTape c pi L) (beginRoot k) s
    Ready r ((tree k).leaf 0) t ∧ Layer.target t = Multiproof.TruncatedMerkle.lanes root ∧
      Staged k r root t.M := by
  let I := crTape c pi L
  let a := XIR.blk [.const cursor 0]
  let u := semXIR I a s
  obtain ⟨wf,lo,_⟩ := beginRoot_static k 0
  have hu : X.Inv u.M := inv_sem I wf.1 hs
  have st' : Staged k r root u.M := st.keep (size_sem ..) (fun i hi _ => hframeK I a s lo.1 i hi)
  have hc : rd u.M cursor = toWord 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,cursor,toWord]
  obtain ⟨ready,digest,_⟩ := prepared (tree k) r root 0 _ (prime_sem I u hu st' 0 hc)
    (by cases tree k <;> decide)
  refine ⟨?_,?_,st.keep (size_sem ..) (fun i hi _ => hframeK I _ s lo i hi)⟩
  · rw [beginRoot,semXIR_seq,semXIR_seq]; exact ready
  · rw [beginRoot,semXIR_seq,semXIR_seq]; exact digest

end Packed674.Machine

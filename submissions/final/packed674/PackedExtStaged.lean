import PackedExtStage

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

open LeanVM.Parameters
variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

structure BeforeRoot (k : Fin 3) (r : Reader c pi L) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  base : r.base = XB.mem6B
  slot : r.slot = pLSlot
  ptr : rd M r.slot = toWord r.start
  index : ∀ a < L.length, rd M (r.base+a) = r.index a
  sep : rd M (headerAddr k) = toWord (posE4 r.start L r.cutoff)

theorem RootBytes.read (h : RootBytes k pi root) (s : St) (hs : X.Inv s.M)
    (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (readRoot k) s
    X.Inv t.M ∧ Staged k r root t.M ∧
      ∀ a, regs ≤ a → (a ≤ headerAddr k ∨ headerAddr k+5 ≤ a) → rd t.M a = rd s.M a := by
  obtain ⟨u,rfl,off,len,rfl⟩ := h.bytes
  obtain ⟨inv,out,frame⟩ := readRoot_sem k c u L s hs pre.mem len off
  have far : headerAddr k+5 ≤ XB.mem6B := by fin_cases k <;> decide
  refine ⟨inv,⟨by rw [size_sem]; exact pre.mem,pre.base,pre.slot,?_,?_,
    (frame _ (header_bounds k).2.2.2 (.inl le_rfl)).trans pre.sep,out⟩,frame⟩
  · exact (frame r.slot r.hs (by rw [pre.slot]; fin_cases k <;> decide)).trans pre.ptr
  · intro a ha
    exact (frame _ (r.hb.trans (Nat.le_add_right ..)) (.inr (by rw [pre.base]; omega))).trans
      (pre.index a ha)

theorem stageInputs_sem {j : Fin L.length} {p : Array FE2} (h : RootBytes k pi root)
    (high : HighBytes k pi p) (e : RootEntry (tree k) L root j) (bound : j.val < r.cutoff)
    (s : St) (hs : X.Inv s.M) (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (stageInputs k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := e.successor} root t.M ∧
    (∀ i < highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
    ∀ a, regs ≤ a → (a < headerAddr k ∨ headerAddr k+5 ≤ a) →
      (a < highBase k ∨ highBase k+2*highCount k ≤ a) → rd t.M a = rd s.M a := by
  let I := crTape c pi L
  let u := semXIR I (readRoot k) s
  let v := semXIR I (beginRoot k) u
  let w := semXIR I (findCut k) v
  obtain ⟨inv,st,f⟩ := h.read s hs pre
  obtain ⟨ready,target,sv⟩ := beginRoot_sem u inv st
  obtain ⟨iw,sw,g⟩ := findCut_sem r e bound v ready target pre.base pre.slot sv.mem sv.rootWords
  obtain ⟨it,hp,fr⟩ := high.read c L w iw sw.mem
  dsimp only [stageInputs,semXIR_seq]
  refine ⟨it,sw.keep (size_sem ..) ?_,hp,?_⟩
  · have low : RowFold.coeffBase ≤ highBase k := by fin_cases k <;> decide
    have top : highBase k+2*highCount k ≤ XB.mem6B := by fin_cases k <;> decide
    exact fun a ha h => fr a ha (by omega)
  · intro a ha hdr range
    exact (fr a ha range).trans ((g a ha (by omega)).trans
      ((hframeK I _ u (beginRoot_static k 0).2.1 a ha).trans (f a ha (by omega))))

end Packed674.Machine

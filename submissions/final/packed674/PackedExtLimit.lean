import PackedExtLast

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

open LeanVM.Parameters

def copyLimit (k : Fin 3) : XIR := .seq (reload (headerAddr 2) crSep) (saveCut k)
def setLimits : XIR := .seq dynPLIR (.seq lastWalk (.seq (copyLimit 1) (copyLimit 0)))

theorem copyLimit_sem (k : Fin 3) (I : Array Word) (s : St) (inv : X.Inv s.M)
    (room : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (copyLimit k) s
    X.Inv t.M ∧ rd t.M (headerAddr k) = rd s.M (headerAddr 2) ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let u := semXIR I (reload (headerAddr 2) crSep) s
  obtain ⟨hu,fr⟩ := reload_sem I s inv (headerAddr 2) crSep (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ht,out,keep⟩ := saveCut_sem k I u hu (by unfold u; rw [size_sem]; exact room)
  dsimp only [copyLimit,semXIR_seq]
  refine ⟨ht,out.trans ((fr crSep (by decide)).trans (ite_eq_left rfl)),?_⟩
  intro a ha ne
  exact (keep a ha ne).trans ((fr a (by unfold regs at ha; omega)).trans
    (ite_eq_right (by unfold regs at ha; unfold crSep; omega)))

theorem lastWalk_wf : WF lastWalk := by
  refine ⟨lastPre_wf.1,?_,?_,?_,lastBody_wf⟩ <;> simp +decide [Writes,lastBody,pinEntry,walkBody,ceil8Ps,rCW,regs,rP,rXA,rT1,rT2,rKc,rQL]

theorem setLimits_run (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (inv : X.Inv s.M)
    (room : XB.mem6B ≤ s.M.size) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I setLimits s
    BoundsOk I (extractorInput c π L).length setLimits s ∧ X.Inv t.M ∧
    rd t.M pLSlot = toWord (posL π.size) ∧
    (0 < L.length → ∀ k, rd t.M (headerAddr k) = toWord (posE4 (posL π.size) L (L.length-1))) ∧
    ∀ a, regs ≤ a → a ≠ pLSlot → (∀ k, a ≠ headerAddr k) → rd t.M a = rd s.M a := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I dynPLIR s
  let v := semXIR I lastWalk u
  let w := semXIR I (copyLimit 1) v
  have fit : pLSlot < XB.mem6B := by decide
  obtain ⟨hu,sz,_,f⟩ := dynPLIR_sem I s inv (fit.trans_le room) (sz := π.size)
    (by unfold outCap at hp; omega) (by rw [getD_toArray,tape_getD4])
  have ptr : rd u.M pLSlot = toWord (posL π.size) := (f _ (by decide : regs ≤ pLSlot)).trans (ite_eq_left rfl)
  have rv : XB.mem6B ≤ v.M.size := by unfold v u; rw [size_sem,sz]; exact room
  have hv : X.Inv v.M := inv_sem I lastWalk_wf hu
  obtain ⟨bounds,g⟩ := lastWalk_run c π L (posL π.size) rfl (by unfold posL; unfold outCap at hp; omega)
    hq ht u hu (lt_of_lt_of_le (by decide : headerAddr 2 < XB.mem6B) (by unfold u; rw [sz]; exact room)) ptr
  obtain ⟨hw,one,h⟩ := copyLimit_sem 1 I v hv rv
  obtain ⟨ht',zero,j⟩ := copyLimit_sem 0 I w hw (by unfold w; rw [size_sem]; exact rv)
  dsimp only [setLimits,semXIR_seq]
  have no (k) : NoLoopT (copyLimit k) := by simp [copyLimit,reload,saveCut,NoLoopT]
  refine ⟨⟨boundsOk_of_noLoopT' noLoop_dynPLIR _,bounds,boundsOk_of_noLoopT' (no 1) _,
    boundsOk_of_noLoopT' (no 0) _⟩,ht',?_,?_,?_⟩
  · exact (j _ (by decide : regs ≤ pLSlot) (by decide)).trans
      ((h _ (by decide) (by decide)).trans ((g _ (by decide)).trans ((ite_eq_right (by exact fun eq => (by decide : pLSlot ≠ headerAddr 2) eq.1)).trans ptr)))
  · intro nonempty k
    have last : rd v.M (headerAddr 2) = toWord (posE4 (posL π.size) L (L.length-1)) :=
      (g _ (by decide : regs ≤ headerAddr 2)).trans (ite_eq_left ⟨rfl,nonempty⟩)
    fin_cases k
    · exact zero.trans ((h _ (by decide) (by decide)).trans last)
    · exact (j _ (by decide) (by decide)).trans (one.trans last)
    · exact (j _ (by decide) (by decide)).trans ((h _ (by decide) (by decide)).trans last)
  · intro a ha ne ex
    exact (j a ha (ex 0)).trans ((h a ha (ex 1)).trans ((g a ha).trans
      ((ite_eq_right (fun eq => ex 2 eq.1)).trans ((f a ha).trans (ite_eq_right ne)))))

end Packed674.Machine

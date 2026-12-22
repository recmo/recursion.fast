import PackedExtChainExpand

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

abbrev crossAddr := denseBase + 164
def crossRead : XIR := .seq (recoverWord (8*6104) 5 rE) (.blk [.const 211 (toWord crossAddr)])
def crossMix : XIR := .blk [.const 214 4,.op .mul rE 214 rE,.op .add rE 212 rE]
def patch : XIR :=
  .seq crossRead (.seq (.load 212 211) (.seq crossMix (.store 211 rE)))

theorem patch_static : WF patch ∧ NoLoopT patch ∧ hasOut patch = false ∧
    sizeIR patch ≤ 80 ∧ ∀ t, cost patch t ≤ 80 := by
  simp +decide [patch,crossRead,crossMix,WF,NoLoopT,cost,blkSteps,
    recoverWord,joinedWord,readAt,maskWord,rDenseTmp,rE,rA]

theorem patch_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : crossAddr < s.M.size) :
    let t := semXIR I patch s
    rd t.M crossAddr = rd s.M crossAddr + 4 * restoredValue I (8*6104) 5 ∧
    ∀ z, regs ≤ z → z ≠ crossAddr → rd t.M z = rd s.M z := by
  let a := semXIR I (recoverWord (8*6104) 5 rE) s
  let b := semXIR I crossRead s
  let d := semXIR I (.load 212 211) b
  let e := semXIR I crossMix d
  have ha : Inv a.M := inv_sem I (recoverWord_wf _ _ _ (by decide)) hs
  have hb : Inv b.M := inv_sem I patch_static.1.1 hs
  have ba : rd b.M 211 = toWord crossAddr ∧ rd b.M rE = restoredValue I (8*6104) 5 := by
    change rd (semXIR I (.blk [.const 211 (toWord crossAddr)]) a).M 211 = _ ∧
      rd (semXIR I (.blk [.const 211 (toWord crossAddr)]) a).M rE = _
    rw [kc_blk_rd (by simp [Prim.dst]) I a ha.1]
    simp only [kcEval]
    exact ⟨rfl,recoverWord_reads _ _ _ _ hs (by decide)⟩
  have frameB := hframeK I crossRead s
    (show LoK crossRead from ⟨recoverWord_lo ..,by simp [LoK,Prim.dst,regs]⟩)
  obtain ⟨value,fd,hd⟩ := load_sem I b hb (d := 212) (by decide) (by decide) ba.1 (by decide)
  have he : Inv e.M := inv_sem I patch_static.1.2.2.1 hd
  have addr : rd e.M 211 = toWord crossAddr :=
    (frame I crossMix d patch_static.1.2.2.1 hd 211 (by decide)
      (by simp [crossMix,Writes,Prim.dst,rE])).trans ((fd 211 (by decide)).trans ba.1)
  have result : rd e.M rE = rd s.M crossAddr + 4 * restoredValue I (8*6104) 5 := by
    have old : rd d.M 212 = rd s.M crossAddr := value.trans (frameB _ (by decide))
    have high : rd d.M rE = restoredValue I (8*6104) 5 := (fd _ (by decide)).trans ba.2
    unfold e crossMix
    rw [kc_blk_rd (by simp [Prim.dst,rE]) I d hd.1]
    simp [kcEval,kcStep,upd,XOp.eval,rE] at old high ⊢
    rw [old,high]
  have fit : crossAddr < e.M.size := by simp only [e,d,b,size_sem]; exact hz
  obtain ⟨put,fr,_⟩ := store_sem I e he (v := rE) (by decide) (by decide) addr (by decide)
    (by decide) fit
  refine ⟨put.trans result,?_⟩
  intro z hr hn
  exact (fr z hn (by unfold regs at hr; unfold cTmp; omega)).trans
    ((hframeK I crossMix d (by simp [crossMix,LoK,Prim.dst,rE,regs]) z hr).trans
      ((fd z (by unfold regs at hr; omega)).trans (frameB z hr)))

end Packed674.Machine.Chain

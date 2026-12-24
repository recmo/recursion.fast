import PackedExtChainDense

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
def lengthTest : XIR := .seq (readAt 222 4)
  (.blk [.const 223 (toWord 18264),.op .ltu 223 222 223])

theorem lengthTest_static : WF lengthTest ∧ Lo lengthTest ∧ NoLoopT lengthTest ∧
    hasOut lengthTest = false ∧ sizeIR lengthTest = 7 ∧ ∀ t, cost lengthTest t = 7 := by
  simp [lengthTest,readAt,WF,Lo,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,regs,rA]

theorem lengthTest_sem (c : Digest) (π : Proof) (log : Log) (s : St) (hs : Inv s.M)
    (hp : π.size < 2^64) :
    let t := semXIR (crTape c π log) lengthTest s
    Inv t.M ∧ (rd t.M 223 = 0 ↔ 18264 ≤ π.size) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π log
  obtain ⟨hw,hl,_⟩ := lengthTest_static
  refine ⟨inv_sem _ hw hs,?_,hframe _ _ _ hl⟩
  obtain ⟨he,_,hz⟩ := kc_readAt I s hs.1 (d := 222) (pos := 4) (by decide) (by decide)
  have he' : I.getD 4 0 = toWord π.size := (getD_toArray _ _).trans (tape_getD4 c π log)
  rw [he'] at he
  rw [lengthTest,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ hz,he]
  simp [kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord hp,
    toNat_toWord (by decide : 18264 < 2^64)]

def startReplay : XIR := .seq dynPLIR resetDenseB

theorem startReplay_sem (c : Digest) (π : Proof) (log : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π log) startReplay s
    Inv t.M ∧ rd t.M pLSlot = toWord (posL π.size) ∧ DenseScratchZero t ∧
    ∀ z, regs ≤ z → z ≠ pLSlot → rd t.M z = rd s.M z := by
  let I := crTape c π log
  have hp7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hi : I.getD 4 0 = toWord π.size := (getD_toArray _ _).trans (tape_getD4 c π log)
  obtain ⟨hv,_,_,fv⟩ := dynPLIR_sem I s hs (lt_of_lt_of_le (by decide) hz) hp7 hi
  let v := semXIR I dynPLIR s
  refine ⟨inv_sem I wf_resetDenseB hv,?_,resetScratchB I v hv,?_⟩
  · exact (resetHeapB I v _ (by decide : regs ≤ pLSlot)).trans (by simpa using fv pLSlot (by decide))
  · intro z hr hn
    exact (resetHeapB I v z hr).trans (by simpa only [ite_eq_right hn] using fv z hr)

def scanReplay (tab : List Word) : XIR :=
  .seq startReplay (Dense.denseChainDyn 336 tab sd6)

def guardedScan (tab : List Word) : XIR :=
  .seq lengthTest (.ite 223 (.blk []) (scanReplay tab))

theorem guarded_static (tab : List Word) (ht : tab.length = 1348) :
    WF (guardedScan tab) ∧ hasOut (guardedScan tab) = false ∧ sizeIR (guardedScan tab) ≤ 14200 ∧
    ∀ t, cost (guardedScan tab) t ≤ 12500 + 240*t := by
  obtain ⟨a,_,_,b,c,d⟩ := lengthTest_static
  have hw := Dense.wf_denseChainDyn 336 tab
  have hs := Dense.hasOut_denseChainDyn 336 tab
  have hz := Dense.size_denseChainDyn_le 336 tab
  refine ⟨⟨a,by simp [WF,scanReplay,startReplay,wf_dynPLIR,wf_resetDenseB,hw]⟩,?_,?_,?_⟩
  · simp [guardedScan,scanReplay,startReplay,hasOut,b,hasOut_dynPLIR,hasOut_resetDenseB,hs]
  · simp only [guardedScan,scanReplay,startReplay,sizeIR,c,sizeIR_dynPLIR,sizeIR_resetDenseB,
      blkSteps,List.length_nil,ite_true]; omega
  · intro t
    have := Dense.cost_denseChainDyn_le 336 tab t
    simp only [guardedScan,scanReplay,startReplay,cost,d,cost_dynPLIR,cost_resetDenseB,
      blkSteps,List.length_nil,ite_true]; omega

theorem guarded_safe (tab : List Word) (ht : tab.length = 1348) : SafeStage (guardedScan tab) := by
  refine ⟨(guarded_static tab ht).1,?_⟩
  intro c π log s hp hq htop hs hz
  let I := crTape c π log
  let u := semXIR I lengthTest s
  obtain ⟨hu,short,_⟩ := lengthTest_sem c π log s hs (by unfold outCap at hp; omega)
  rw [guardedScan,BoundsOk]
  refine ⟨boundsOk_of_noLoopT' lengthTest_static.2.2.1 _,?_⟩
  rw [BoundsOk]
  split
  next he =>
    have len : 18264 ≤ π.size := short.mp he
    have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
    obtain ⟨hv,off,zero,_⟩ := startReplay_sem c π log u hp hu size
    let v := semXIR I startReplay u
    have sz : chEnd ≤ v.M.size := by
      unfold v; rw [size_sem]; exact le_trans (by decide) size
    have nl : NoLoopT startReplay := ⟨noLoop_dynPLIR,noLoop_resetDenseB⟩
    exact ⟨boundsOk_of_noLoopT' nl _,
      Dense.bounds_denseChainDyn c π log 336 tab (by omega) len hq htop v
        (Dense.virtualOf_model c π log v len hv zero) sz off⟩
  next => trivial
end Packed674.Machine.Chain

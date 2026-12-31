import PublicChain76
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine RowFold Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

structure Prefix where
  code : XIR
  replayPrefix : Digest → Proof → Log → ByteArray
  static : SafeStage code ∧ hasOut code = false ∧ sizeIR code ≤ 85500 ∧
    ∀ t, cost code t ≤ 128000 + 1500*t
  replay_size : ∀ c π L, (replayPrefix c π L).size = 16384
  virtual_prefix : ∀ (c : Digest) (π : Proof) (L : Log) (s : St),
    19638 ≤ π.size → π.size ≤ 8*outCap → (∀ x ∈ L, x.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → X.Inv s.M → XB.mem6B ≤ s.M.size →
    rd s.M pLSlot = toWord (posL π.size) → ¬ FullBad L →
    (∃ p, _root_.Trial.Entry.recoverPrefix true c π L = some p) →
    let t := semXIR (crTape c π L) code s
    (∃ b : ByteArray, Dense.virtualOf π t = replayPrefix c π L ++ b) ∧
    rd t.M pLSlot = toWord (posL π.size) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z

variable (pre : Prefix)

def stage : XIR := .seq pre.code (.seq (Chain.guardedScan replayTab) (cpsIR copies))

theorem stage_static : SafeStage (stage pre) ∧ hasOut (stage pre) = false ∧
    sizeIR (stage pre) ≤ 101000 ∧ ∀ t, cost (stage pre) t ≤ 142000 + 1740*t := by
  obtain ⟨ha,or',sr,cr⟩ := pre.static
  obtain ⟨_,og,sg,cg⟩ := Chain.guarded_static _ replayTab_length
  have b : SafeStage (cpsIR copies) :=
    ⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩
  refine ⟨ha.seq ((Chain.guarded_safe _ replayTab_length).seq b),?_,?_,?_⟩
  · simp only [stage,hasOut,or',og,hasOut_cpsIR,Bool.or_self]
  · have u := sizeIR_cpsIR copies
    rw [copies_static.1] at u
    simp only [stage,sizeIR]; omega
  · intro t
    have u := cost_cpsIR t copies
    rw [copies_static.1] at u
    have := cr t
    have := cg t
    simp only [stage,cost]; omega

theorem live_span (p : Nat) : (span p).1 + (span p).2 ≤ 16384 := by
  unfold span
  by_cases h : p < schedule.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp live _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

theorem target_prefix (c : Digest) (p b : Proof) (L : Log) :
    target (pre.replayPrefix c p L ++ b) = target (pre.replayPrefix c p L) := by
  funext i d
  have bound : (span i).1 + (span i).2 ≤ (pre.replayPrefix c p L).size := by
    rw [pre.replay_size]; exact live_span i
  unfold target
  split
  · rfl
  · rw [Machine.Chain.piece,Machine.Chain.piece,ByteArray.extract_append_left_exact _ _ _ _ bound]

attribute [local irreducible] copies replayTab semXIR

theorem stage_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : 19638 ≤ π.size)
    (clean : ¬ FullBad L) (prior : ∃ p, _root_.Trial.Entry.recoverPrefix true c π L = some p)
    (cs : Fin 3 → Array (FE2 × FE2))
    (history : ∀ k, Captured L (pre.replayPrefix c π L) k (cs k)) :
    let t := semXIR (crTape c π L) (stage pre) s
    X.Inv t.M ∧ (∀ k, Challenges k (cs k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I pre.code s
  let v := semXIR I (Machine.Chain.guardedScan replayTab) u
  have hu : X.Inv u.M := inv_sem I pre.static.1.wf hs
  have hv : X.Inv v.M := inv_sem I (Machine.Chain.guarded_safe _ replayTab_length).wf hu
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨⟨b,eq⟩,pl,fu⟩ := pre.virtual_prefix c π L s len hp hq ht hs hz slot clean prior
  obtain ⟨ans,fv⟩ := guarded_sem c π L u hp (by omega) hq ht
    (BipBridge.notStateHit_of_notFullBad clean) hu zu pl
  change Dense.virtualOf π u = pre.replayPrefix c π L ++ b at eq
  rw [Answers,eq,target_prefix] at ans
  obtain ⟨put,fr,_⟩ := cpsIR_sem I _ _ copies v hv zv copies_static.2.1 copies_static.2.2
  have inv := inv_sem I (stage_static pre).1.wf hs
  dsimp only
  rw [stage,semXIR_seq,semXIR_seq] at inv ⊢
  exact ⟨inv,fun k => copied_level ans (history k) put,fun z hr hc hd ho =>
    (fr z hr (outside_copy ho)).trans ((fv z hr hc).trans (fu z hr hc hd ho))⟩

end Packed674.Columns14.PublicChain

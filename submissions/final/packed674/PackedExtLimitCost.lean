import PackedExtLimit

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

open LeanVM.Parameters

theorem setLimits_static (t : Nat) :
    SafeStage setLimits ∧ hasOut setLimits = false ∧ sizeIR setLimits ≤ 160 ∧
    cost setLimits t ≤ 160 + 10*t := by
  have wf (k) : WF (copyLimit k) := by
    simp +decide [copyLimit,reload,saveCut,WF,Prim.dst,crSep]
  refine ⟨⟨⟨wf_dynPLIR,lastWalk_wf,wf 1,wf 0⟩,
    fun c π L s hp hq ht inv sz =>
      (setLimits_run c π L s hp hq ht inv ((Nat.le_add_right ..).trans sz)).1⟩,?_⟩
  simp [setLimits,copyLimit,reload,saveCut,lastWalk,lastPre,lastBody,pinEntry,walkBody,ceil8Ps,
    sizeIR,cost,blkSteps,Aff.eval,hasOut,hasOut_dynPLIR,sizeIR_dynPLIR,cost_dynPLIR]
  omega

def terminalProgram (chain : XIR) :=
  indexed (ingest (stagedSetup (prepareInputs (.seq setLimits chain)))) finish

theorem terminalProgram_ok (chain : XIR) (safe : SafeStage chain) (quiet : hasOut chain = false)
    (size : sizeIR chain ≤ 216475) (steps : ∀ t, cost chain t ≤ 257899999959749 + 299*t) :
    TerminalOk (terminalProgram chain) ∧ sizeIR (terminalProgram chain) ≤ 793000 := by
  obtain ⟨sf,hq,sz,_⟩ := setLimits_static 0
  refine terminal_resources _ (sf.seq safe) (by simp [hasOut,hq,quiet]) ?_ ?_
  · rw [sizeIR]; omega
  · intro t
    have := (setLimits_static t).2.2.2
    specialize steps t
    rw [cost]; omega

end Packed674.Machine

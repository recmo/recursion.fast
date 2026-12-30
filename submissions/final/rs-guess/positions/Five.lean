import PackedBundle0341

namespace Packed674.BEEP.Five
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674.Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

-- Keep the full-length degree envelope and truncate the first probe path.
def firstPath : ProbePath 2 6 :=
  .step 1 1395 6889 (.step 1 2955 6889 (.last 6261))

theorem wellFormed : valid firstPath := by simp [firstPath, valid]

theorem prices :
    1395 + 2 + 6889 = 8286 ∧ 2955 + 2 + 6889 = 9846 ∧
    6261 + 2 ≤ 13152 := by decide

theorem spare :
    mass 32773 (2^65) firstPath + 1 / 2^256 ≤ ProbePath.reserve 6889 := by
  norm_num [mass,firstPath,seedRate,tripleCount,tripleFloor,
    ProbePath.reserve,ProbePath.cutoff,card_E2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

def probes (d : Fin 24 → E2) : ProbeVector 3 6 := fun i =>
  ((packProbes 2 6 d i).1,Fin.cons (packPadding 2 6 d i) (packProbes 2 6 d i).2)

theorem probes_inj : Function.Injective probes := by
  intro d e h
  apply pack_inj 2 6
  refine Prod.ext (funext fun i => Prod.ext ?_ (funext fun j => ?_)) (funext fun i => ?_)
  · simpa only [probes] using congrArg Prod.fst (congrFun h i)
  · simpa only [probes,Fin.cons_succ] using congrFun (congrArg Prod.snd (congrFun h i)) j.succ
  · simpa only [probes,Fin.cons_zero] using congrFun (congrArg Prod.snd (congrFun h i)) 0

-- Conditional on the original agreement and label bounds.
theorem first_ticket :
    ((130000+658+20)*2^17)^17 * 267698353477 * 2^139 ≤ 1895 * 2^(40*17+64) := by
  decide +kernel

-- At the fourth layer only the first four segments remain. Remove
-- segment four's input evaluation from the incoming claim.
theorem remove_short (long short : E2) : (long + short) + short = long := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
end
end Packed674.BEEP.Five

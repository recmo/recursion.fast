import PackedBEEPConflicts
import PackedLift

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath Layer
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

theorem spare (k : Fin 3) :
    mass (Recovery.degree k) (2^listBits k) (path k) + 1 / 2^256 ≤
      ProbePath.reserve (Wire.seedPrice (tree k)) := by
  fin_cases k <;>
    norm_num [mass,path,cuts,tree,Wire.seedPrice,Recovery.degree,listBits,
      seedRate,tripleCount,tripleFloor,ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
    norm_num

def fullProbes (d : Fin 30 → E2) : ProbeVector 4 6 := fun i =>
  ((packProbes 3 6 d i).1,Fin.cons (packPadding 3 6 d i) (packProbes 3 6 d i).2)

theorem full_inj : Function.Injective fullProbes := by
  intro d e h
  apply pack_inj 3 6
  refine Prod.ext (funext fun i => Prod.ext ?_ (funext fun j => ?_)) (funext fun i => ?_)
  · simpa only [fullProbes] using congrArg Prod.fst (congrFun h i)
  · simpa only [fullProbes,Fin.cons_succ] using congrFun (congrArg Prod.snd (congrFun h i)) j.succ
  · simpa only [fullProbes,Fin.cons_zero] using congrFun (congrArg Prod.snd (congrFun h i)) 0

theorem window_mem {n : Nat} {α : Type} (f : (Fin n → E2) → α) (S : Finset α) (z : Fin n → E2) :
    z ∈ window f S ↔ f z ∈ S := by simp only [window,mem_filter,mem_univ,true_and]

variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

theorem conflict_rate (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) :
    density (window fullProbes (conflicts x data)) ≤ 1 / 2^256 := by
  have bound : (window fullProbes (conflicts x data)).card ≤ (conflicts x data).card :=
    card_le_card_of_injOn _ (fun d hd => (window_mem _ _ _).mp hd) full_inj.injOn
  rw [density,Fintype.card_fun,Fintype.card_fin,card_E2,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h := bound.trans (conflict_count x data hm hr)
  rw [card_E2] at h
  exact_mod_cast (Nat.mul_le_mul_right (2^256) h).trans (show _ ≤ (2^128)^30 by decide)

end
end Packed674.BEEP

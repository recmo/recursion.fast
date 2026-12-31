import OpeningTrace76Domain

namespace Trial.Entry.Opening.Trace.Domain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters
open Packed674 Machine BEEP ProbePath
open Machine.Charts (domain)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def sites : Later.Stage → Nat | .middle => 6029312 | .last => 2490368
def marks : Later.Stage → Nat | .middle => 6000 | .last => 590

-- Keep the support condition on the complete array. It may be chosen
-- after seeing the coordinates, as in the recovered list bound.
theorem first_card (x : Fin 12582912 → Word) (data : Fin 12582912 → ByteArray)
    (s : State (univ.image x).card 4) (A : Nat) (ha : 69000 ≤ A+1)
    (hm : ¬ Marked x 24837 69000 80) (hr : ¬ Repeats 16 x) :
    (First.joint (domain x) A s (candidates x 24837 69000 data)).card * 2^128 ≤
      Opening.seedPrice .first * (2^128)^35 := by
  obtain ⟨big,size⟩ := dimensions x 24837 (by decide) (by decide) hr
  exact First.joint_card _ _ _ _ big size
    (path_lists x hm _ (by decide) _ _ ha) (candidate_bound x hm hr (by decide) data)

theorem later_card (l : Later.Stage) (x : Fin (sites l) → Word) (data : Fin (sites l) → ByteArray)
    (s : State (univ.image x).card 4) (A : Nat) (ha : marks l ≤ A+1)
    (hm : ¬ Marked x (Later.degree l) (marks l) (Later.bits l)) (hr : ¬ Repeats 16 x) :
    (Later.joint (domain x) A s (candidates x (Later.degree l) (marks l) data) l).card * 2^128 ≤
      Opening.seedPrice (Later.layer l) * (2^128)^30 := by
  obtain ⟨big,size⟩ := dimensions x (Later.degree l) (by cases l <;> decide) (by cases l <;> decide) hr
  exact Later.joint_card _ _ _ _ l big size
    (path_lists x hm _ (by decide) _ _ ha) (candidate_bound x hm hr (by cases l <;> decide) data)

end
end Trial.Entry.Opening.Trace.Domain

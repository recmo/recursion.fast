import OpeningTrace76SeedRoute

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (Future frozenPrefix)
open Machine.Charts (domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit gridSpan First.joint Later.joint Auth.data Domain.initial

variable {L : Log} {j : Fin L.length} {root : Digest} {u : Assignment keys} {e : Events}

theorem firstAssigned (live : Live e L u) (fixed : SeedFixed e) (b : First)
    (place : SeedPlace L .first root b.seed.query) (atRoot : L[j.val].2 = root)
    {R : Finset (Fin (sites .first))} (mem : R ∈ Machine.Charts.choices (points u .first)) :
    b.seed.Assigned L (chartPlan u .first e R) (seedPrice .first)
      (firstLoss (points u .first) (Auth.data .first (L.take (j.val+1)) root) R) := by
  obtain ⟨t,h,n⟩ := place.prior
  obtain ⟨hm,_,_,hr⟩ := clean_points live.good
  refine Route.History.fields (n := 34) (s := b.seed) h live.safe.clean
    (issue e u (slot u .first R)) _ _ (Domain.first_card _ _ _ _ (by decide) hm (hr .first)) ?_
  intro pre tail eq
  simp only [fixed _ _ _ _ _ .first n place.aligned,seedAt,chart_slot _ _ (hr .first) mem,
    place.data live.safe.clean eq atRoot,firstSeed]
  split
  case isFalse h => exact (h (And.intro hm (hr .first))).elim
  rfl

theorem middleAssigned (live : Live e L u) (fixed : SeedFixed e) (b : BEEP.Block)
    (place : SeedPlace L .middle root b.seed.query) (atRoot : L[j.val].2 = root)
    {R : Finset (Fin (sites .middle))} (mem : R ∈ Machine.Charts.choices (points u .middle)) :
    b.seed.Assigned L (chartPlan u .middle e R) (seedPrice .middle)
      (laterLoss .middle (points u .middle) (Auth.data .middle (L.take (j.val+1)) root) R) := by
  obtain ⟨t,h,n⟩ := place.prior
  obtain ⟨_,hm,_,hr⟩ := clean_points live.good
  refine Route.History.fields (n := 29) (s := b.seed) h live.safe.clean
    (issue e u (slot u .middle R)) _ _ (Domain.later_card .middle _ _ _ _ (by decide) hm (hr .middle)) ?_
  intro pre tail eq
  simp only [fixed _ _ _ _ _ .middle n place.aligned,seedAt,chart_slot _ _ (hr .middle) mem,
    place.data live.safe.clean eq atRoot,laterSeed]
  split
  case isFalse h => exact (h (And.intro hm (hr .middle))).elim
  rfl

theorem lastAssigned (live : Live e L u) (fixed : SeedFixed e) (b : BEEP.Block)
    (place : SeedPlace L .last root b.seed.query) (atRoot : L[j.val].2 = root)
    {R : Finset (Fin (sites .last))} (mem : R ∈ Machine.Charts.choices (points u .last)) :
    b.seed.Assigned L (chartPlan u .last e R) (seedPrice .last)
      (laterLoss .last (points u .last) (Auth.data .last (L.take (j.val+1)) root) R) := by
  obtain ⟨t,h,n⟩ := place.prior
  obtain ⟨_,_,hm,hr⟩ := clean_points live.good
  refine Route.History.fields (n := 29) (s := b.seed) h live.safe.clean
    (issue e u (slot u .last R)) _ _ (Domain.later_card .last _ _ _ _ (by decide) hm (hr .last)) ?_
  intro pre tail eq
  simp only [fixed _ _ _ _ _ .last n place.aligned,seedAt,chart_slot _ _ (hr .last) mem,
    place.data live.safe.clean eq atRoot,laterSeed]
  split
  case isFalse h => exact (h (And.intro hm (hr .last))).elim
  rfl

end
end Packed674.Opening76Domain

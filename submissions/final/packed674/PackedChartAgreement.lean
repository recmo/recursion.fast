import PackedChartList
import PackedProbeRun

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

namespace Charts
variable {k : Fin 3} (x : Position k → Word)

def representative (R : Finset (Position k)) (i : Fin (univ.image x).card) :=
  chooseRow x R ((coords x).symm i)

theorem index_rep (R : Finset (Position k)) (i : Fin (univ.image x).card) :
    index x (representative x R i) = i := by
  apply (coords x).symm.injective
  rw [index,Equiv.symm_apply_apply]
  apply Subtype.ext
  change x (chooseRow x R _) = _
  unfold chooseRow
  split
  next h => exact h.choose_spec.2
  next => exact (mem_filter.mp (min'_mem _ (exists_row x ((coords x).symm i)))).2

theorem retained (hr : ¬ Repeats 16 x) (R S : Finset (Position k)) :
    S.card ≤ (univ.filter fun i => representative x R i ∈ S).card + 15 := by
  let f := representative x R
  let hit := univ.filter fun i => f i ∈ S
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have inj : Function.Injective f := Function.LeftInverse.injective (index_rep x R)
  have miss : (univ \ hit).image f ⊆ univ \ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have b := card_le_card miss
  rw [card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at b
  have c := card_le_univ S
  rw [← card_univ] at c
  change S.card ≤ hit.card + 15
  omega

theorem folded_agreement (hr : ¬ Repeats 16 x) (R S : Finset (Position k))
    (large : agreement k + 21 ≤ S.card) (data : Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (count : cs.size = 4) (P : E2[X])
    (hit : ∀ j ∈ S, RowFold.result (x j) cs (data j) = P.eval (embed (x j))) :
    agreement k + 6 ≤ (agree (domain x) (fun _ => P)
      (foldsQ (domain x) (m := 0) 4 (cs.toList.map roundOf) (lanesWord (rows x data R)))).card := by
  have h := retained x hr R S
  refine le_trans (b := (univ.filter fun i => representative x R i ∈ S).card)
    (by omega) (card_le_card ?_)
  intro i hi
  have e := (at_index x (representative x R i)).symm
  rw [index_rep] at e
  apply (mem_agree _ _ _ _).mpr
  intro b
  rw [lane0_eq b,← packed_fold _ _ _ (RowFold.pointK (x (representative x R i))) e.symm cs count]
  rw [← e]
  exact (hit _ (mem_filter.mp hi).2).symm

end Charts
end
end Packed674.Machine

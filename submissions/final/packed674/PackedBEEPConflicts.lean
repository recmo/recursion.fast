import PackedBEEPWindows
import PackedLift

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath Layer
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

-- A seed is sampled once per commitment. Include every representative choice
-- so the polynomial selected by the seed cannot depend on the later chart.
def candidates : Finset (Tup E2 4) :=
  (Charts.choices x).biUnion fun R =>
    tupleList (Charts.domain x) (lanesWord (Charts.rows x data R)) (agreement k) (Recovery.degree k)

theorem candidate_deg {T : Tup E2 4} (h : T ∈ candidates x data) : DegLE (Recovery.degree k) T := by
  obtain ⟨R,_,mem⟩ := mem_biUnion.mp h
  exact ((mem_tupleList _ _ _ _ _).mp mem).1

theorem candidate_count (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) :
    (candidates x data).card ≤ 2^85 := by
  refine le_trans (card_biUnion_le_card_mul _ _ (2^listBits k) ?_)
    ((Nat.mul_le_mul_right _ (Charts.bound x hr)).trans (by fin_cases k <;> decide))
  exact fun R _ => Charts.list_bound x hm (by decide : 4 ≤ 6) (lanesWord (Charts.rows x data R)) _
    (fun P hp => (mem_tupleList _ _ _ _ _).mp hp)

def conflicts : Finset (ProbeVector 4 6) :=
  (((candidates x data) ×ˢ (candidates x data)).filter fun p => p.1 ≠ p.2).biUnion
    fun p => Fintype.piFinset fun _ => collisionsAt p.1 p.2

theorem conflict_count (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) :
    (conflicts x data).card ≤ (2^85 * 2^85) * ((2^16) * Fintype.card E2 ^ 4)^6 := by
  have cap := candidate_count x data hm hr
  have prod : ((candidates x data) ×ˢ (candidates x data)).card ≤ 2^85 * 2^85 := by
    rw [card_product]
    exact Nat.mul_le_mul cap cap
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans prod))
  intro p hp
  obtain ⟨mem,ne⟩ := mem_filter.mp hp
  obtain ⟨left,right⟩ := mem_product.mp mem
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left ((collision_bound _ _ (candidate_deg x data left)
    (candidate_deg x data right) ne).trans (Nat.mul_le_mul_right _ (by fin_cases k <;> decide))) _

theorem distinguish {t : ProbeVector 4 6} (safe : t ∉ conflicts x data)
    {P Q : Tup E2 4} (hp : P ∈ candidates x data) (hq : Q ∈ candidates x data)
    (eq : ∀ i, probeValue P (t i) = probeValue Q (t i)) : P = Q := by
  by_contra ne
  exact safe (mem_biUnion.mpr ⟨(P,Q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ne⟩,
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,eq i⟩⟩)

end
end Packed674.BEEP

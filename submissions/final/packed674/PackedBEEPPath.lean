import PackedBEEPProbes
import PackedChartAgreement
import PackedRounds
import PackedSeed

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def cuts : Fin 3 → Fin 4 → Nat
  | 0 => ![1395,2955,6261,13265]
  | 1 => ![9,26,81,257]
  | 2 => ![2,4,10,28]

def path (k : Fin 3) : ProbePath 3 6 :=
  .step 1 (cuts k 0) (Wire.seedPrice (tree k))
    (.step 1 (cuts k 1) (Wire.seedPrice (tree k))
      (.step 1 (cuts k 2) (Wire.seedPrice (tree k)) (.last (cuts k 3))))

theorem path_valid (k : Fin 3) : valid (path k) := by
  fin_cases k <;> simp [path,valid,cuts,tree,Wire.seedPrice]

theorem prices (k : Fin 3) (i : Fin 4) :
    Wire.priceAt (tree k) i.val =
      cuts k i + 2 + (if i.val < 3 then Wire.seedPrice (tree k) else 0) := by
  fin_cases k <;> fin_cases i <;> decide

theorem path_mass (k : Fin 3) :
    mass (Recovery.degree k) (2^listBits k) (path k) ≤ ProbePath.reserve (Wire.seedPrice (tree k)) := by
  fin_cases k <;>
    norm_num [mass,path,cuts,tree,Wire.seedPrice,Recovery.degree,listBits,
      seedRate,tripleCount,tripleFloor,ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> norm_num

variable {k : Fin 3} (x : Position k → Word)

theorem dimensions (hr : ¬ Repeats 16 x) :
    Recovery.degree k + 3 ≤ (univ.image x).card ∧
    (univ.image x).card * (univ.image x).card ≤ 2 * Fintype.card E2 := by
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have base : Recovery.degree k + 3 + 15 ≤ domainSize k := by fin_cases k <;> decide
  rw [card_univ,Fintype.card_fin] at large
  refine ⟨by omega,?_⟩
  have sz : (univ.image x).card ≤ domainSize k :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  exact (Nat.mul_le_mul sz sz).trans (by rw [card_E2]; fin_cases k <;> decide)

theorem path_lists (hm : ¬ MarkedFamily x) {m t : Nat} (p : ProbePath m t) (h : m ≤ 6)
    (Q : Wd E2 (univ.image x).card (m+1)) (A : Nat) (ha : agreement k ≤ A) :
    lists (Charts.domain x) (Recovery.degree k) (2^listBits k) p Q A := by
  have bound {r : Nat} (hr : r ≤ 6) (V : Wd E2 (univ.image x).card (r+1))
      (a : Nat) (hh : agreement k ≤ a) (t : ChallengePair) :
      (foldList (Charts.domain x) V a (Recovery.degree k) t).card ≤ 2^listBits k := by
    refine Charts.list_bound x hm hr (foldQ (Charts.domain x) t.1 t.2 V) _ ?_
    intro P hp
    obtain ⟨deg,count⟩ := (mem_tupleList _ _ _ _ _).mp hp
    exact ⟨deg,hh.trans count⟩
  induction p generalizing A with
  | last c => exact bound h Q A ha
  | step j c g tail ih => exact ⟨bound h Q A ha,fun _ => ih (by omega) _ _ (by omega)⟩

theorem seed_rate (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (Q : Wd E2 (univ.image x).card 4) (A : Nat) (ha : agreement k ≤ A) :
    density (bad (Charts.domain x) (Recovery.degree k) (path k) Q A) ≤
      ProbePath.reserve (Wire.seedPrice (tree k)) := by
  obtain ⟨big,size⟩ := dimensions x hr
  exact (path_bound _ _ _ _ big size (path_valid k) (path_lists x hm _ (by decide) Q A ha)).trans
    (path_mass k)

end
end Packed674.BEEP

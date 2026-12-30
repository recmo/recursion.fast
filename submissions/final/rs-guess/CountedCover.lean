import ColumnCharges

namespace Lvm6.Balanced.Adaptive.DensePrefix.Guess
open Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 2048

/-- Unlike a Cover, this certificate reports the exact number of bands
to the caller. The joint bound pays for every band across all three layers. -/
structure CountedCover (n q d m N W : Nat) (ε : ℝ) where
  count : Nat
  mix : Fin count → Mixture
  valid : ∀ i, (mix i).Valid n q d m N W ε
  covers : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ∃ i, (mix i).lo ≤ y ∧ y ≤ (mix i).hi

def countedLayerCover (L : Layer) (W : Nat) (bands : List RawBand) (adj : bandsChain 0 bands = true)
    (checks : bands.all (fun b => b.check L W) = true) : CountedCover L.n (2^64) L.d L.m L.N W (fineLoss L) := by
  rw [List.all_eq_true] at checks
  refine ⟨bands.length,fun i => (bands.get i).mix,?_,?_⟩
  · intro i
    exact RawBand.valid (bands.get i) L W (checks _ (List.get_mem bands i))
  · intro y low high
    obtain ⟨b,mem,hit⟩ := bandsChain_covers adj (by simpa using low) high
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by rw [hi]; exact hit⟩

variable {F I J : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {d m N W : Nat} {ε : ℝ}

theorem count_witnesses_counted [instJ : DecidableEq J] (v : I ↪ F)
    (C : CountedCover (Fintype.card J) (Fintype.card I) d m N W ε)
    (bad : Finset (J → I))
    (wit : ∀ x ∈ bad, ∃ P p, P.card ≤ W ∧ Witness v x P p d m N ε) :
    bad.card * 2^264 ≤ C.count * Fintype.card (J → I) := by
  have he : instJ = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst instJ
  choose! P p data using wit
  have good := fun x hx => (data x hx).2
  let event := fun i => bad.filter fun x => ∀ j,
    (j ∈ P x → (C.mix i).lo ≤ p x j) ∧ (j ∉ P x → p x j ≤ (C.mix i).hi)
  suffices h : bad.card * 2^264 ≤ (univ : Finset (Fin C.count)).card * Fintype.card (J → I) by
    simpa only [card_univ,Fintype.card_fin] using h
  refine band_union_exact bad univ event ?_ ?_
  · intro x hx
    obtain ⟨y,lo,hi,split⟩ := cutoff (P x) (p x) (good x hx).2.2.2.2.1 (good x hx).2.2.2.2.2
    obtain ⟨i,left,right⟩ := C.covers y lo hi
    refine ⟨i,mem_univ _,mem_filter.mpr ⟨hx,fun j => ?_⟩⟩
    exact ⟨fun h => left.trans ((split j).1 h),fun h => ((split j).2 h).trans right⟩
  · intro i _ ne
    exact mixture_bound v _ ne P p (fun x hx => (data x (mem_filter.mp hx).1).1) (fun x hx => good x (mem_filter.mp hx).1)
      (C.mix i) (C.valid i) (fun _ hx => (mem_filter.mp hx).2)

end
end Lvm6.Balanced.Adaptive.DensePrefix.Guess

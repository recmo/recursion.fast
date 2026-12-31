import OpeningTrace76Joint

-- Domain-independent chart arguments adapted from PackedBundle0333 and
-- PackedBundle0339. Use the actual recovered mark and list parameters.
namespace Trial.Entry.Opening.Trace.Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine BEEP ProbePath Packed674.Layer
open Machine.Charts (coords domain)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {n : Nat} (x : Fin n → Word)

def Marked (d marks bits : Nat) : Prop :=
  ∃ m ≤ 6, ∃ P : Fin (2^bits + 1) ↪ Tup E2 m, ∃ W : Wd E2 n m,
    ∃ D : Finset (Fin n), ∃ S : Fin (2^bits + 1) → Finset (Fin n),
      Set.InjOn x ↑D ∧ ∀ t, DegLE d (P t) ∧ S t ⊆ D ∧ (S t).card = marks ∧
        ∀ i ∈ S t, ∀ b, (P t b).eval (embed (x i)) = W b i

variable {d marks bits : Nat}

def index (j : Fin n) : Fin (univ.image x).card :=
  coords x ⟨x j,mem_image_of_mem x (mem_univ _)⟩

theorem at_index (j : Fin n) : domain x (index x j) = embed (x j) := by
  change embed ((coords x).symm (coords x ⟨x j,_⟩)).val = _
  rw [Equiv.symm_apply_apply]

theorem section_exists : ∃ f : Fin (univ.image x).card ↪ Fin n,
    ∀ i, index x (f i) = i := by
  have sur : Function.Surjective (index x) := by
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp ((coords x).symm i).property
    refine ⟨j,(coords x).symm.injective ?_⟩
    rw [index,Equiv.symm_apply_apply]
    exact Subtype.ext hj
  choose f hf using sur
  exact ⟨⟨f,Function.RightInverse.injective hf⟩,hf⟩

-- The marked event is uniform over all words and all intermediate arities.
theorem list_bound (hm : ¬ Marked x d marks bits) {m : Nat} (hm₆ : m ≤ 6)
    (W : Wd E2 (univ.image x).card m) (C : Finset (Tup E2 m))
    (ok : ∀ P ∈ C, DegLE (d) P ∧
      marks ≤ (agree (domain x) P W).card) : C.card ≤ 2^bits := by
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^bits+1)) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  obtain ⟨f,hf⟩ := section_exists x
  choose S sub count using fun t => exists_subset_card_eq (ok _ (pick t).property).2
  apply hm
  refine ⟨m,hm₆,pick.trans (Function.Embedding.subtype _),fun b j => W b (index x j),
    univ.map f,fun t => (S t).map f,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    have e : index x (f a) = index x (f b) := congrArg (coords x) (Subtype.ext he)
    rw [hf,hf] at e
    exact congrArg f e
  · intro t
    refine ⟨(ok _ (pick t).property).1,map_subset_map.mpr (subset_univ _),
      (card_map _).trans (count t),?_⟩
    intro i hi b
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change ((pick t).val b).eval (embed (x (f j))) = W b (index x (f j))
    rw [← at_index,hf]
    exact (mem_agree _ _ _ _).mp (sub t hj) b

theorem dimensions (d : Nat) (space : d+3+15 ≤ n) (limit : n ≤ 2^24) (hr : ¬ Repeats 16 x) :
    d + 3 ≤ (univ.image x).card ∧
    (univ.image x).card * (univ.image x).card ≤ 2 * Fintype.card E2 := by
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  rw [card_univ,Fintype.card_fin] at large
  refine ⟨by omega,?_⟩
  have sz : (univ.image x).card ≤ n :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  exact (Nat.mul_le_mul (sz.trans limit) (sz.trans limit)).trans (by rw [card_E2]; decide)

theorem path_lists (hm : ¬ Marked x d marks bits) {m t : Nat} (p : ProbePath m t) (h : m ≤ 6)
    (Q : Wd E2 (univ.image x).card (m+1)) (A : Nat) (ha : marks ≤ A) :
    lists (domain x) (d) (2^bits) p Q A := by
  have bound {r : Nat} (hr : r ≤ 6) (V : Wd E2 (univ.image x).card (r+1))
      (a : Nat) (hh : marks ≤ a) (t : ChallengePair) :
      (foldList (domain x) V a (d) t).card ≤ 2^bits := by
    refine list_bound x hm hr (foldQ (domain x) t.1 t.2 V) _ ?_
    intro P hp
    obtain ⟨deg,count⟩ := (mem_tupleList _ _ _ _ _).mp hp
    exact ⟨deg,hh.trans count⟩
  induction p generalizing A with
  | last c => exact bound h Q A ha
  | step j c g tail ih => exact ⟨bound h Q A ha,fun _ => ih (by omega) _ _ (by omega)⟩


def candidates (d marks : Nat) (data : Fin n → ByteArray) : Finset (Tup E2 4) :=
  (Charts.choices x).biUnion fun R =>
    tupleList (domain x) (lanesWord (Charts.rows x data R)) marks d

theorem candidate_bound (hm : ¬ Marked x d marks bits) (hr : ¬ Repeats 16 x)
    (cap : bits ≤ 80) (data : Fin n → ByteArray) : Candidates d (candidates x d marks data) := by
  constructor
  · have size : 2^15 * 2^bits ≤ 2^96 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine le_trans (card_biUnion_le_card_mul _ _ (2^bits) ?_)
      ((Nat.mul_le_mul_right _ (Charts.bound x hr)).trans size)
    exact fun R _ => list_bound x hm (by decide : 4 ≤ 6) (lanesWord (Charts.rows x data R)) _
      (fun P hp => (mem_tupleList _ _ _ _ _).mp hp)
  · intro P hp
    obtain ⟨R,_,mem⟩ := mem_biUnion.mp hp
    exact ((mem_tupleList _ _ _ _ _).mp mem).1

end
end Trial.Entry.Opening.Trace.Domain

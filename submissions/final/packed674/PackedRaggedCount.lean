import PackedRaggedPositions

namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}


-- Adapted from the capped depth count in #674.
theorem hits_le {L : Log} (h28 : ¬ ragBadTop28 L) (hM : ¬ ragBadMchg L)
    {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree) :
    ragMchgNodeHits tree d L ≤ cap tree d - 1 := by
  by_cases hlt : bytes tree d < mchgTopBytes
  · have hmem := ragMem_mchgTruncDepths ht hd1 hd2 hlt
    have hnot : ¬ cap tree d ≤ ragMchgNodeHits tree d L := fun hge => hM ⟨(tree, d), hmem, hge⟩
    omega
  · have h28eq : bytes tree d = mchgTopBytes := by
      have hle : bytes tree d ≤ mchgTopBytes := by
        have hcheck : (List.range 3).all (fun t =>
            (List.range (height t)).all (fun k => decide (bytes t (k + 1) ≤ mchgTopBytes))) = true := by decide +kernel
        have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht)
        have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr (by omega))
        have hd' : d - 1 + 1 = d := by omega
        rw [hd'] at h2
        exact of_decide_eq_true h2
      omega
    have hempty : ragMchgHitNodes tree d L = ∅ := by
      unfold ragMchgHitNodes
      rw [Finset.filter_eq_empty_iff]
      intro j _ ⟨t, htl, hm⟩
      rw [List.getElem?_eq_getElem htl] at hm
      obtain ⟨isInt, hmq, hmem⟩ := hm
      exact h28 ⟨t, htl, tree, d, hd1, h28eq, isInt, j, hmq, hmem⟩
    simp [ragMchgNodeHits, hempty]

theorem exceptions_card (l : Layer) (top : ¬ragBadTop28 L) (low : ¬ragBadMchg L) :
    (exceptions l L).card ≤ Machine.Future.slack l := by
  have sub : (exceptions l L).image (slot l) ⊆ expandedHits l L := by
    intro x h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2
  rw [← card_image_of_injective _ (slot_inj l)]
  refine (card_le_card sub).trans ?_
  have eq : ∑ k ∈ range (height l.idx), (cap l.idx (k+1)-1)*2^(height l.idx-(k+1)) =
      Machine.Future.slack l := by
    have sum_eq (n : Nat) (f : Nat → Nat) : ∑ k ∈ range n, f k = ((List.range n).map f).sum := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ,List.range_succ,List.map_append,List.sum_append,ih]; simp
    rw [sum_eq]
    cases l <;> decide +kernel
  rw [← eq]
  unfold expandedHits
  refine card_biUnion_le.trans (sum_le_sum fun k hk => ?_)
  have lt := mem_range.mp hk
  refine (card_biUnion_le_card_mul _ _ (2^(height l.idx-(k+1))) fun _ _ => ?_).trans ?_
  · exact card_image_le.trans (by rw [card_range])
  · exact Nat.mul_le_mul_right _ (hits_le top low (by cases l <;> decide) (by omega) (by omega))

end
end Packed674.Binding

import PackedRaggedParent

open private Lvm.Bip.hMchg_drift_le from BipartiteMerkle

-- Specialized from #674 BipartiteMerkle for the packed heap addresses.
namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

open Classical in
theorem ragHMchgCell_step_self {tree d : ℕ} {L : Log} {q : ByteArray}
    (hp : (tree, d) ∈ ragMchgTruncDepths) (hl : L.length < logCap)
    (hm : ∃ isInt j bw, classify q = some (isInt, tree, d, j, bw)) :
    ∑ a : Digest, ragHMchgCell tree d (L ++ [(q, a)]) ≤
      (ragHMchgCell tree d L + (drift tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
  obtain ⟨isInt, j, bw, hmq⟩ := hm
  have hok := ragMchgTruncDepths_ok (tree, d) hp
  have hb := classify_bounds hmq
  have hj_lt : j < 2 ^ d := hb.2.2.1
  set b := bytes tree d
  set C := cap tree d
  set k := ragMchgNodeHits tree d L
  set s := ragMchgPairCount tree d L
  set u' := logCapBound - (s + 1)
  set g0 := psiG0 b C
  set B0 : ℝ≥0 := g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))
  set B1 : ℝ≥0 := g0 * (1 - (C : ℝ≥0) * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0))
  have hs_lt : s < logCapBound := lt_of_lt_of_le (lt_of_le_of_lt (ragMchgPairCount_le_length hok.2.1 L) hl) logCap_le_bound
  have hu_eq : logCapBound - s = u' + 1 := by omega
  have hpair : ∀ a, ragMchgPairCount tree d (L ++ [(q, a)]) = s + 1 := fun a => by
    rw [ragMchgPairCount_snoc hok.2.1, hmq]; simp [s]
  have hbw_ge : 23 ≤ b := (bytes_range hok.1 hok.2.2.1).1
  have hbw_le : b ≤ 32 := (bytes_range hok.1 hok.2.2.1).2
  have hpool : ∀ a j', (ragMchgNodePool tree d j' (L ++ [(q, a)]) : ℝ≥0) =
      Function.update (fun x => (ragMchgNodePool tree d x L : ℝ≥0)) j ((ragMchgNodePool tree d j L : ℝ≥0) + 1) j' := by
    intro a j'
    rw [ragMchgNodePool_snoc hok.2.1, hmq]; dsimp only
    by_cases hje : j' = j
    · subst hje; rw [if_pos ⟨rfl, rfl, rfl⟩, Function.update_self]; push_cast; rfl
    · have hne1 : ¬ (tree = tree ∧ d = d ∧ j = j') := fun h => hje h.2.2.symm
      have hne2 : ¬ (isInt = true ∧ tree = tree ∧ d = d - 1 ∧ j = j' / 2) := by have := hok.2.1; omega
      rw [if_neg hne1, if_neg hne2, add_zero, Function.update_of_ne hje]
  have hsum_psi : ∑ a : Digest, ragPsiCell tree d (L ++ [(q, a)]) ≤ ragPsiCell tree d L * 2 ^ 256 := by
    by_cases hdone : C ≤ k
    · have h1 : ragPsiCell tree d L = 1 := by
        unfold ragPsiCell; have hr0 : C - k = 0 := by omega
        change psiDisj _ (C - k) _ _ _ = 1; rw [hr0, psiDisj_zero_r]
      have h2 : ∀ a, ragPsiCell tree d (L ++ [(q, a)]) = 1 := fun a => by
        unfold ragPsiCell
        have hge : C ≤ ragMchgNodeHits tree d (L ++ [(q, a)]) := hdone.trans (ragMchgNodeHits_mono tree d)
        have hr0 : C - ragMchgNodeHits tree d (L ++ [(q, a)]) = 0 := by omega
        change psiDisj _ (C - ragMchgNodeHits tree d (L ++ [(q, a)])) _ _ _ = 1; rw [hr0, psiDisj_zero_r]
      simp_rw [h2]; rw [h1, one_mul, Finset.sum_const, Finset.card_univ, fintype_card_digest,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · push Not at hdone
      set S := (Finset.range (2 ^ d)) \ ragMchgHitNodes tree d L
      set p : ℕ → ℝ≥0 := fun x => (ragMchgNodePool tree d x L : ℝ≥0)
      by_cases hjm : j ∈ ragMchgHitNodes tree d L
      · -- `j` was already hit: `ragMchgHitNodes` is unchanged and `j ∉ S`, so only `u → u - 1`
        have heach : ∀ a : Digest, ragPsiCell tree d (L ++ [(q, a)]) ≤ ragPsiCell tree d L := fun a => by
          have hnodes : ragMchgHitNodes tree d (L ++ [(q, a)]) = ragMchgHitNodes tree d L := by
            by_cases hh : ragIsMchgHitAtNode L tree d j q a
            · rw [ragMchgHitNodes_snoc_hit hj_lt hh, Finset.insert_eq_of_mem hjm]
            · refine ragMchgHitNodes_snoc_nohit fun j' hj' => ?_
              rcases hj' with ⟨isInt', hmq', hmem'⟩
              have hmq_eq := hmq'.symm.trans hmq
              simp only [Option.some.injEq, Prod.mk.injEq] at hmq_eq
              obtain ⟨_, _, _, rfl, _⟩ := hmq_eq
              exact hh ⟨isInt', hmq', hmem'⟩
          have hnh : ragMchgNodeHits tree d (L ++ [(q, a)]) = ragMchgNodeHits tree d L := by
            unfold ragMchgNodeHits; rw [hnodes]
          have hcongr : psiDisj (8 * b) (C - k) u' S (fun x => (ragMchgNodePool tree d x (L ++ [(q, a)]) : ℝ≥0)) =
              psiDisj (8 * b) (C - k) u' S p := by
            refine psiDisj_congr fun x hx => ?_
            rw [hpool a x]
            exact Function.update_of_ne (f := p) (fun h : x = j => (Finset.mem_sdiff.mp hx).2 (h ▸ hjm)) _
          unfold ragPsiCell
          rw [hnh, hnodes, hpair a]
          change psiDisj (8 * b) (C - k) u' S (fun x => (ragMchgNodePool tree d x (L ++ [(q, a)]) : ℝ≥0)) ≤
            psiDisj (8 * b) (C - k) (logCapBound - s) S p
          rw [hcongr]
          exact psiDisj_mono_u (by omega) S p
        calc ∑ a : Digest, ragPsiCell tree d (L ++ [(q, a)])
            ≤ ∑ _a : Digest, ragPsiCell tree d L := Finset.sum_le_sum fun a _ => heach a
          _ = ragPsiCell tree d L * 2 ^ 256 := by
              rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
                Nat.cast_pow, Nat.cast_ofNat]
      · -- `j` is NOT yet hit (`j ∈ S`): split by `ragIsMchgHitAtNode L tree d j q a`
        have hjS : j ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj_lt, hjm⟩
        set hit : Digest → Prop := fun a => ragIsMchgHitAtNode L tree d j q a
        have hval : ∀ a : Digest, ragPsiCell tree d (L ++ [(q, a)]) ≤
            (if hit a then psiDisj (8 * b) (C - k - 1) u' (S.erase j) p else 0) +
              psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1)) := fun a => by
          by_cases hh : hit a
          · rw [ite_eq_left hh]
            have hnodes : ragMchgHitNodes tree d (L ++ [(q, a)]) = insert j (ragMchgHitNodes tree d L) :=
              ragMchgHitNodes_snoc_hit hj_lt hh
            have hcard_ins : ragMchgNodeHits tree d (L ++ [(q, a)]) = k + 1 := by
              unfold ragMchgNodeHits; rw [hnodes, Finset.card_insert_of_notMem hjm]; rfl
            have hsdiff : (Finset.range (2 ^ d)) \ insert j (ragMchgHitNodes tree d L) = S.erase j := by
              ext x; simp [S]; tauto
            have hpsi_eq : ragPsiCell tree d (L ++ [(q, a)]) = psiDisj (8 * b) (C - k - 1) u' (S.erase j) p := by
              unfold ragPsiCell
              rw [hcard_ins, hnodes, hsdiff, hpair a]
              have hr_sub : C - (k + 1) = C - k - 1 := by omega
              change psiDisj (8 * b) (C - (k + 1)) u' (S.erase j) _ = _
              rw [hr_sub]
              exact psiDisj_congr fun x hx => by
                rw [hpool a x]
                exact Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
            rw [hpsi_eq]; exact le_self_add
          · rw [ite_eq_right hh, zero_add]
            have hnodes : ragMchgHitNodes tree d (L ++ [(q, a)]) = ragMchgHitNodes tree d L := by
              refine ragMchgHitNodes_snoc_nohit fun j' hj' => ?_
              rcases hj' with ⟨isInt', hmq', hmem'⟩
              have hmq_eq := hmq'.symm.trans hmq
              simp only [Option.some.injEq, Prod.mk.injEq] at hmq_eq
              obtain ⟨_, _, _, rfl, _⟩ := hmq_eq
              exact hh ⟨isInt', hmq', hmem'⟩
            have hnh : ragMchgNodeHits tree d (L ++ [(q, a)]) = k := by
              unfold ragMchgNodeHits; rw [hnodes]; rfl
            unfold ragPsiCell
            rw [hnh, hnodes, hpair a]
            exact le_of_eq (psiDisj_congr (fun x _ => hpool a x))
        have hcard : (satisfying hit).card ≤ ragMchgNodePool tree d j L * 2 ^ (256 - 8 * b) := by
          have hsub : satisfying hit ⊆ satisfying fun a => trimMchg b a ∈ ragExposedMchg L tree d j := by
            intro a ha; rw [mem_satisfying]
            obtain ⟨_, _, hmem⟩ := (mem_satisfying _ a).mp ha
            exact hmem
          calc (satisfying hit).card
              ≤ (satisfying fun a => trimMchg b a ∈ ragExposedMchg L tree d j).card := Finset.card_le_card hsub
            _ ≤ (ragExposedMchg L tree d j).card * 2 ^ (8 * (32 - b)) :=
                card_filter_mem_le _ _ _ (card_trimMchg_fiber hbw_ge)
            _ ≤ ragMchgNodePool tree d j L * 2 ^ (256 - 8 * b) := by
                rw [show 8 * (32 - b) = 256 - 8 * b by omega]
                exact Nat.mul_le_mul_right _ ragCard_exposedMchg_le_nodePool
        have hcard_mul : ((satisfying hit).card : ℝ≥0) ≤ (p j / (2 : ℝ≥0) ^ (8 * b)) * 2 ^ 256 := by
          have h256 : (2 : ℝ≥0) ^ 256 = (2 : ℝ≥0) ^ (256 - 8 * b) * (2 : ℝ≥0) ^ (8 * b) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have h8b0 : (2 : ℝ≥0) ^ (8 * b) ≠ 0 := by positivity
          have hcR : ((satisfying hit).card : ℝ≥0) ≤ p j * (2 : ℝ≥0) ^ (256 - 8 * b) := by
            simpa [p] using (Nat.cast_le (α := ℝ≥0).mpr hcard)
          refine hcR.trans_eq ?_
          rw [h256, div_eq_mul_inv]
          calc p j * (2 : ℝ≥0) ^ (256 - 8 * b)
              = p j * (2 : ℝ≥0) ^ (256 - 8 * b) * (((2 : ℝ≥0) ^ (8 * b))⁻¹ * (2 : ℝ≥0) ^ (8 * b)) := by
                  rw [inv_mul_cancel₀ h8b0, mul_one]
            _ = _ := by ring
        calc ∑ a : Digest, ragPsiCell tree d (L ++ [(q, a)])
            ≤ ∑ a : Digest, ((if hit a then psiDisj (8 * b) (C - k - 1) u' (S.erase j) p else 0) +
                psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1))) :=
              Finset.sum_le_sum fun a _ => hval a
          _ = ((satisfying hit).card : ℝ≥0) * psiDisj (8 * b) (C - k - 1) u' (S.erase j) p +
                psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1)) * 2 ^ 256 := by
              rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, nsmul_eq_mul,
                mul_comm ((2 ^ 256 : ℕ) : ℝ≥0), Nat.cast_pow, Nat.cast_ofNat]
              rfl
          _ ≤ ((p j / (2 : ℝ≥0) ^ (8 * b)) * 2 ^ 256) * psiDisj (8 * b) (C - k - 1) u' (S.erase j) p +
                psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1)) * 2 ^ 256 :=
              add_le_add (mul_le_mul_of_nonneg_right hcard_mul bot_le) le_rfl
          _ = (psiDisj (8 * b) (C - k) u' S (Function.update p j (p j + 1)) +
                (p j / (2 : ℝ≥0) ^ (8 * b)) * psiDisj (8 * b) (C - k - 1) u' (S.erase j) p) * 2 ^ 256 := by ring
          _ ≤ psiDisj (8 * b) (C - k) (u' + 1) S p * 2 ^ 256 :=
              mul_le_mul_of_nonneg_right (psiDisj_step_self_unhit (by omega) hjS p) bot_le
          _ = ragPsiCell tree d L * 2 ^ 256 := by unfold ragPsiCell; rw [← hu_eq]
  have hsum_sub : ∑ a : Digest, (ragPsiCell tree d (L ++ [(q, a)]) - B1) ≤
      ((ragPsiCell tree d L - B0) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) * 2 ^ 256 := by
    have hadd : ∑ a : Digest, (ragPsiCell tree d (L ++ [(q, a)]) - B1) + B1 * 2 ^ 256 =
        ∑ a : Digest, ragPsiCell tree d (L ++ [(q, a)]) := by
      have hB1sum : B1 * 2 ^ 256 = ∑ _a : Digest, B1 := by
        rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [hB1sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ht := ragPsiCell_ge_tangent (L := L ++ [(q, a)]) hp (by rw [hpair a]; omega)
      rw [hpair a] at ht
      exact tsub_add_cancel_of_le ht
    refine le_of_add_le_add_right (a := B1 * 2 ^ 256) ?_
    rw [hadd]
    calc ∑ a : Digest, ragPsiCell tree d (L ++ [(q, a)])
        ≤ ragPsiCell tree d L * 2 ^ 256 := hsum_psi
      _ ≤ ((ragPsiCell tree d L - B0) + B0) * 2 ^ 256 := mul_le_mul_of_nonneg_right le_tsub_add bot_le
      _ ≤ ((ragPsiCell tree d L - B0) + (B1 + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0))) * 2 ^ 256 :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl (ragBaseline_step_le g0 (C : ℝ≥0) s)) bot_le
      _ = ((ragPsiCell tree d L - B0) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) * 2 ^ 256 + B1 * 2 ^ 256 := by ring
  unfold ragHMchgCell
  dsimp only
  simp_rw [hpair]
  rw [← Finset.sum_div]
  calc (∑ a : Digest, (ragPsiCell tree d (L ++ [(q, a)]) - B1)) / (1 - g0)
      ≤ (((ragPsiCell tree d L - B0) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) * 2 ^ 256) / (1 - g0) :=
        div_le_div_of_nonneg_right hsum_sub bot_le
    _ = ((ragPsiCell tree d L - B0) / (1 - g0) + (g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) / (1 - g0)) * 2 ^ 256 := by
        rw [mul_div_right_comm, add_div]
    _ ≤ ((ragPsiCell tree d L - B0) / (1 - g0) + (drift tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
        rw [ragMchgDeltaAt_eq_of_mem hp]
        exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (Lvm.Bip.hMchg_drift_le hok.2.2.2.1 hok.2.2.2.2)) bot_le

end Packed674.Binding

import PackedRaggedCell

open private Lvm.Bip.psiG0_lt_one from BipartiteMerkle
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
/-- Scaled supporting-tangent potential cell `H_C(L) = (Ψ(L) - g_0·(1 - C·s/n)) / (1 - g_0)`. -/
noncomputable def ragHMchgCell (tree d : ℕ) (L : Log) : ℝ≥0 :=
  let b := bytes tree d
  let C := cap tree d
  let g0 := psiG0 b C
  let s := ragMchgPairCount tree d L
  (ragPsiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) / (1 - g0)

theorem ragHMchgCell_nil (tree d : ℕ) : ragHMchgCell tree d [] = 0 := by
  unfold ragHMchgCell
  simp [ragPsiCell_nil, ragMchgPairCount_nil]

theorem ragHMchgCell_ge_one {tree d : ℕ} {L : Log} (hp : (tree, d) ∈ ragMchgTruncDepths)
    (hk : cap tree d ≤ ragMchgNodeHits tree d L) : 1 ≤ ragHMchgCell tree d L := by
  have hok := ragMchgTruncDepths_ok (tree, d) hp
  have hg0_lt : psiG0 (bytes tree d) (cap tree d) < 1 :=
    Lvm.Bip.psiG0_lt_one hok.2.2.2.1 hok.2.2.2.2
  have h1sub_pos : (0 : ℝ≥0) < 1 - psiG0 (bytes tree d) (cap tree d) :=
    tsub_pos_of_lt hg0_lt
  unfold ragHMchgCell
  dsimp only
  have hpsi1 : ragPsiCell tree d L = 1 := by
    unfold ragPsiCell
    have hr0 : cap tree d - ragMchgNodeHits tree d L = 0 := by omega
    rw [hr0, psiDisj_zero_r]
  rw [hpsi1, one_le_div h1sub_pos]
  refine tsub_le_tsub_left ?_ 1
  calc psiG0 (bytes tree d) (cap tree d) * (1 - _)
      ≤ psiG0 (bytes tree d) (cap tree d) * 1 :=
        mul_le_mul_of_nonneg_left tsub_le_self bot_le
    _ = psiG0 (bytes tree d) (cap tree d) := mul_one _

theorem ragMchgDeltaAt_eq_of_mem {tree d : ℕ} (hp : (tree, d) ∈ ragMchgTruncDepths) :
    drift tree d = mchgDeltaU (bytes tree d) := by
  have hok := ragMchgTruncDepths_ok (tree, d) hp
  rfl
theorem ragBaseline_step_le (g0 C : ℝ≥0) (s : ℕ) :
    g0 * (1 - C * (s : ℝ≥0) / (logCapBound : ℝ≥0)) ≤
      g0 * (1 - C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + g0 * C / (logCapBound : ℝ≥0) := by
  have h1 : (1 : ℝ≥0) - C * (s : ℝ≥0) / (logCapBound : ℝ≥0) ≤
      (1 - C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + C / (logCapBound : ℝ≥0) := by
    rw [tsub_le_iff_right]
    have hadd : C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0) =
        C / (logCapBound : ℝ≥0) + C * (s : ℝ≥0) / (logCapBound : ℝ≥0) := by
      push_cast; ring
    rw [add_assoc, ← hadd]
    exact le_tsub_add
  calc g0 * (1 - C * (s : ℝ≥0) / (logCapBound : ℝ≥0))
      ≤ g0 * ((1 - C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + C / (logCapBound : ℝ≥0)) :=
        mul_le_mul_of_nonneg_left h1 bot_le
    _ = g0 * (1 - C * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + g0 * C / (logCapBound : ℝ≥0) := by ring

open Classical in
theorem ragHMchgCell_step_parent {tree d : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hp : (tree, d) ∈ ragMchgTruncDepths) (hl : L.length < logCap)
    (hm : ∃ j_p bw, classify q = some (true, tree, d - 1, j_p, bw)) :
    ragHMchgCell tree d (L ++ [(q, a)]) ≤ ragHMchgCell tree d L + (drift tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
  obtain ⟨j_p, bw, hmq⟩ := hm
  have hok := ragMchgTruncDepths_ok (tree, d) hp
  set b := bytes tree d
  set C := cap tree d
  set g0 := psiG0 b C
  set s := ragMchgPairCount tree d L
  have hs_lt : s < logCapBound := lt_of_lt_of_le (lt_of_le_of_lt (ragMchgPairCount_le_length hok.2.1 L) hl) logCap_le_bound
  have hnohit : ∀ j, ¬ ragIsMchgHitAtNode L tree d j q a := by
    rintro j ⟨_, hmq', _⟩
    rw [hmq, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq'
    have := hok.2.1; omega
  have hnodes : ragMchgHitNodes tree d (L ++ [(q, a)]) = ragMchgHitNodes tree d L :=
    ragMchgHitNodes_snoc_nohit hnohit
  have hpair : ragMchgPairCount tree d (L ++ [(q, a)]) = s + 1 := by
    rw [ragMchgPairCount_snoc hok.2.1, hmq]; dsimp only
    have hne : ¬ (tree = tree ∧ d - 1 = d) := by have := hok.2.1; omega
    rw [if_neg hne, if_pos ⟨rfl, rfl, rfl⟩]
  have hpool : ∀ j, (ragMchgNodePool tree d j (L ++ [(q, a)]) : ℝ≥0) =
      Function.update (Function.update (fun j' => (ragMchgNodePool tree d j' L : ℝ≥0))
        (2 * j_p) ((ragMchgNodePool tree d (2 * j_p) L : ℝ≥0) + 1))
        (2 * j_p + 1) ((ragMchgNodePool tree d (2 * j_p + 1) L : ℝ≥0) + 1) j := by
    intro j
    rw [ragMchgNodePool_snoc hok.2.1, hmq]; dsimp only
    have hne1 : ¬ (tree = tree ∧ d - 1 = d ∧ j_p = j) := by have := hok.2.1; omega
    rw [if_neg hne1]
    by_cases h2 : j = 2 * j_p + 1
    · subst h2
      rw [if_pos ⟨rfl, rfl, rfl, by omega⟩, Function.update_self]; push_cast; rfl
    · rw [Function.update_of_ne h2]
      by_cases h1 : j = 2 * j_p
      · subst h1
        rw [if_pos ⟨rfl, rfl, rfl, by omega⟩, Function.update_self]; push_cast; rfl
      · rw [Function.update_of_ne h1, if_neg (by intro ⟨_, _, _, hd⟩; omega), add_zero]
  have hpsi_le : ragPsiCell tree d (L ++ [(q, a)]) ≤ ragPsiCell tree d L := by
    unfold ragPsiCell
    simp only [ragMchgNodeHits, hnodes, hpair]
    have hu_eq : logCapBound - s = (logCapBound - (s + 1)) + 1 := by omega
    rw [hu_eq]
    rw [psiDisj_congr (fun j _ => hpool j)]
    exact psiDisj_step_parent _ (by omega : 2 * j_p ≠ 2 * j_p + 1) _
  have hnum : ragPsiCell tree d (L ++ [(q, a)]) - g0 * (1 - (C : ℝ≥0) * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) ≤
      (ragPsiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0) := by
    rw [tsub_le_iff_right]
    calc ragPsiCell tree d (L ++ [(q, a)])
        ≤ ragPsiCell tree d L := hpsi_le
      _ ≤ (ragPsiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) +
            g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0)) := le_tsub_add
      _ ≤ (ragPsiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) +
            (g0 * (1 - (C : ℝ≥0) * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0)) + g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) :=
          add_le_add le_rfl (ragBaseline_step_le g0 (C : ℝ≥0) s)
      _ = _ := by ring
  unfold ragHMchgCell
  dsimp only
  rw [hpair]
  calc (ragPsiCell tree d (L ++ [(q, a)]) - g0 * (1 - (C : ℝ≥0) * ((s + 1 : ℕ) : ℝ≥0) / (logCapBound : ℝ≥0))) / (1 - g0)
      ≤ ((ragPsiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) +
          g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) / (1 - g0) := div_le_div_of_nonneg_right hnum bot_le
    _ = (ragPsiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) / (1 - g0) +
          (g0 * (C : ℝ≥0) / (logCapBound : ℝ≥0)) / (1 - g0) := add_div _ _ _
    _ ≤ (ragPsiCell tree d L - g0 * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0))) / (1 - g0) +
          (drift tree d : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
        rw [ragMchgDeltaAt_eq_of_mem hp]
        exact add_le_add le_rfl (Lvm.Bip.hMchg_drift_le hok.2.2.2.1 hok.2.2.2.2)

end Packed674.Binding

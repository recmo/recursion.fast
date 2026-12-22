import PackedRaggedPool

open private Lvm.Bip.tangent_phiDisj from BipartiteMerkle
open private Lvm.Bip.one_sub_pow_ge_one_eighth from BipartiteMerkle
open private Lvm.Bip.mchgDepthOK_unpack from BipartiteMerkle
open private Lvm.Bip.psiG0_eq_num_div_den from BipartiteMerkle
open private Lvm.Bip.psiG0_lt_one from BipartiteMerkle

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
/-- Log-evaluated `PHI-DISJ-E1` potential for cell `(tree, d)`. -/
noncomputable def ragPsiCell (tree d : ℕ) (L : Log) : ℝ≥0 :=
  psiDisj (8 * bytes tree d) (cap tree d - ragMchgNodeHits tree d L)
    (logCapBound - ragMchgPairCount tree d L)
    ((Finset.range (2 ^ d)) \ ragMchgHitNodes tree d L)
    (fun j => (ragMchgNodePool tree d j L : ℝ≥0))

theorem ragPsiCell_nil (tree d : ℕ) : ragPsiCell tree d [] = psiG0 (bytes tree d) (cap tree d) := by
  unfold ragPsiCell psiDisj psiG0
  simp only [ragMchgNodeHits_nil, Nat.sub_zero, ragMchgPairCount_nil, ragMchgHitNodes_nil, Finset.sdiff_empty,
    ragMchgNodePool_nil, Nat.cast_zero]
  rw [Finset.sum_range_succ']
  have hz : ∀ a ∈ Finset.range (cap tree d),
      esym (Finset.range (2 ^ d)) (fun _ => 0) (a + 1) * psiCoeff (8 * bytes tree d) (cap tree d) logCapBound (a + 1) = 0 := by
    intro a _
    suffices esym (Finset.range (2 ^ d)) (fun _ => 0) (a + 1) = 0 by rw [this, zero_mul]
    unfold esym
    refine Finset.sum_eq_zero fun T hT => ?_
    have hcard : T.card = a + 1 := (Finset.mem_powersetCard.mp hT).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact Finset.prod_eq_zero hx rfl
  rw [Finset.sum_eq_zero hz, zero_add, esym_zero, one_mul]

open Classical in
theorem ragPsiCell_ge_tangent {tree d : ℕ} {L : Log} (hp : (tree, d) ∈ ragMchgTruncDepths)
    (hs : ragMchgPairCount tree d L ≤ logCapBound) :
    psiG0 (bytes tree d) (cap tree d) *
        (1 - (cap tree d : ℝ≥0) * (ragMchgPairCount tree d L : ℝ≥0) / (logCapBound : ℝ≥0)) ≤
      ragPsiCell tree d L := by
  have hok := ragMchgTruncDepths_ok (tree, d) hp
  obtain ⟨hC2, h30, hr8, _⟩ := Lvm.Bip.mchgDepthOK_unpack hok.2.2.2.1 hok.2.2.2.2
  set b := bytes tree d
  set C := cap tree d
  set k := ragMchgNodeHits tree d L
  set s := ragMchgPairCount tree d L
  set u := logCapBound - s
  set S := (Finset.range (2 ^ d)) \ ragMchgHitNodes tree d L
  set p : ℕ → ℝ≥0 := fun j => (ragMchgNodePool tree d j L : ℝ≥0)
  have hg0_lt : psiG0 b C < 1 := Lvm.Bip.psiG0_lt_one hok.2.2.2.1 hok.2.2.2.2
  by_cases h1le : 1 ≤ (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0)
  · rw [tsub_eq_zero_of_le h1le, mul_zero]; exact bot_le
  · push Not at h1le
    by_cases hkC : C ≤ k
    · have hr0 : C - k = 0 := by omega
      have h1 : ragPsiCell tree d L = 1 := by unfold ragPsiCell; change psiDisj _ (C - k) _ _ _ = 1; rw [hr0, psiDisj_zero_r]
      rw [h1]
      calc psiG0 b C * (1 - _) ≤ psiG0 b C * 1 := mul_le_mul_of_nonneg_left tsub_le_self bot_le
        _ ≤ 1 := by rw [mul_one]; exact hg0_lt.le
    · push Not at hkC
      set t : ℝ := (s : ℝ) / (logCapBound : ℝ)
      have hlogpos : (0 : ℝ) < (logCapBound : ℝ) := by unfold logCapBound; positivity
      have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg s) hlogpos.le
      have ht1 : t ≤ 1 := (div_le_one hlogpos).mpr (by exact_mod_cast hs)
      have hCt1 : (C : ℝ) * t < 1 := by
        have : (((C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0) : ℝ≥0) : ℝ) < 1 := by exact_mod_cast h1le
        simpa [t, mul_div_assoc] using this
      have huR : (u : ℝ) / (logCapBound : ℝ) = 1 - t := by
        have : (u : ℝ) = (logCapBound : ℝ) - (s : ℝ) := Nat.cast_sub hs
        rw [this, sub_div, div_self hlogpos.ne']
      by_cases hk0 : k = 0
      · -- `k = 0`: keep `a = 0` and `a = 1` terms of `psiDisj`
        have hhit_empty : ragMchgHitNodes tree d L = ∅ := Finset.card_eq_zero.mp hk0
        have hS_eq : S = Finset.range (2 ^ d) := by simp [S, hhit_empty]
        have he1_ge : (s : ℝ≥0) ≤ esym S p 1 := by
          rw [esym_one, hS_eq]
          have hle := ragMchgPairCount_le_sum_nodePool (tree := tree) hok.2.1 L
          simpa [p, s] using (Nat.cast_le (α := ℝ≥0).mpr hle)
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (C - k + 1) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rw [Finset.mem_range]; omega
        have hge2 : esym S p 0 * psiCoeff (8 * b) C u 0 + esym S p 1 * psiCoeff (8 * b) C u 1 ≤ ragPsiCell tree d L := by
          unfold ragPsiCell
          change _ ≤ psiDisj (8 * b) (C - k) u S p
          rw [hk0, Nat.sub_zero]
          have hsum2 : ∑ a ∈ ({0, 1} : Finset ℕ), esym S p a * psiCoeff (8 * b) C u a =
              esym S p 0 * psiCoeff (8 * b) C u 0 + esym S p 1 * psiCoeff (8 * b) C u 1 := by
            rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
          rw [← hsum2]
          exact Finset.sum_le_sum_of_subset (by simpa [hk0] using hsub)
        refine le_trans ?_ hge2
        rw [esym_zero, one_mul]
        refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right he1_ge bot_le))
        rw [← NNReal.coe_le_coe]
        rw [NNReal.coe_mul, NNReal.coe_sub h1le.le, NNReal.coe_one, NNReal.coe_div, NNReal.coe_mul,
          NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_natCast]
        have h0_eq : ((psiCoeff (8 * b) C u 0 : ℝ≥0) : ℝ) = ((psiG0 b C : ℝ≥0) : ℝ) * (1 - t) ^ (2 * C) := by
          unfold psiG0 psiCoeff
          simp only [Nat.sub_zero, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
            NNReal.coe_ofNat]
          rw [← huR, div_pow]
          have hlp : (logCapBound : ℝ) ^ (2 * C) ≠ 0 := pow_ne_zero _ hlogpos.ne'
          field_simp [hlp]
        have h1_eq : ((s : ℝ≥0) : ℝ) * ((psiCoeff (8 * b) C u 1 : ℝ≥0) : ℝ) =
            ((psiG0 b C : ℝ≥0) : ℝ) * ((C : ℝ) * t * (1 - t) ^ (2 * C - 1)) := by
          unfold psiG0 psiCoeff
          simp only [Nat.sub_zero, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
            NNReal.coe_ofNat]
          rw [← huR, div_pow]
          have hCeq : C = (C - 1) + 1 := by omega
          have h2Ceq : 2 * C = (2 * C - 1) + 1 := by omega
          have hfac : (Nat.factorial (2 * C) : ℝ) = (2 * (C : ℝ)) * (Nat.factorial (2 * C - 1) : ℝ) := by
            conv_lhs => rw [h2Ceq, Nat.factorial_succ]
            push_cast
            have : ((2 * C - 1 : ℕ) : ℝ) + 1 = 2 * (C : ℝ) := by
              have h1 : 2 * C - 1 + 1 = 2 * C := by omega
              exact_mod_cast h1
            rw [this]
          have hpow2 : (2 : ℝ) ^ C = 2 * (2 : ℝ) ^ (C - 1) := by conv_lhs => rw [hCeq, pow_succ']
          have hpowL : (logCapBound : ℝ) ^ (2 * C) = (logCapBound : ℝ) * (logCapBound : ℝ) ^ (2 * C - 1) := by
            conv_lhs => rw [h2Ceq, pow_succ']
          have hf0 : (Nat.factorial (2 * C - 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
          have h2B0 : (2 : ℝ) ^ (8 * b * C) ≠ 0 := by positivity
          have hlp0 : (logCapBound : ℝ) ^ (2 * C - 1) ≠ 0 := pow_ne_zero _ hlogpos.ne'
          have hC0 : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
          rw [hfac, hpow2, hpowL]
          dsimp only [t]
          field_simp [hf0, h2B0, hlp0, hlogpos.ne', hC0]
        rw [NNReal.coe_add, NNReal.coe_mul, h0_eq, h1_eq, ← mul_add]
        have hC_cast : ((C : ℝ) * (s : ℝ) / (logCapBound : ℝ)) = (C : ℝ) * t := by dsimp [t]; ring
        rw [hC_cast]
        refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
        have hfac_rhs : (1 - t) ^ (2 * C) + (C : ℝ) * t * (1 - t) ^ (2 * C - 1) =
            (1 - t) ^ (2 * C - 1) * (1 + ((C - 1 : ℕ) : ℝ) * t) := by
          have h2Ceq : 2 * C = (2 * C - 1) + 1 := by omega
          have hC1 : ((C - 1 : ℕ) : ℝ) = (C : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          conv_lhs => arg 1; rw [h2Ceq, pow_succ]
          rw [hC1]; ring
        rw [hfac_rhs]
        exact Lvm.Bip.tangent_phiDisj t ht0 ht1 C (by omega)
      · -- `1 ≤ k < C`: keep `a = 0` term, giving `g_0(r) * (1 - t)^(2r) ≥ g_0(r) / 8 ≥ g_0(C)`
        set r := C - k
        have hr_lt : r < C := by omega
        have hge0 : psiCoeff (8 * b) r u 0 ≤ ragPsiCell tree d L := by
          unfold ragPsiCell
          change _ ≤ psiDisj (8 * b) r u S p
          have h0mem : (0 : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          have h1 := Finset.single_le_sum (f := fun a => esym S p a * psiCoeff (8 * b) r u a)
            (fun _ _ => zero_le) h0mem
          simpa [esym_zero, psiDisj] using h1
        refine le_trans ?_ hge0
        rw [← NNReal.coe_le_coe]
        have h0_eq : ((psiCoeff (8 * b) r u 0 : ℝ≥0) : ℝ) = ((psiG0 b r : ℝ≥0) : ℝ) * (1 - t) ^ (2 * r) := by
          unfold psiG0 psiCoeff
          simp only [Nat.sub_zero, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
            NNReal.coe_ofNat]
          rw [← huR, div_pow]
          have hlp : (logCapBound : ℝ) ^ (2 * r) ≠ 0 := pow_ne_zero _ hlogpos.ne'
          field_simp [hlp]
        rw [h0_eq]
        have h8 : 8 * ((psiG0 b C : ℝ≥0) : ℝ) ≤ ((psiG0 b r : ℝ≥0) : ℝ) := by
          rw [Lvm.Bip.psiG0_eq_num_div_den, Lvm.Bip.psiG0_eq_num_div_den]
          push_cast
          have hdC : (0 : ℝ) < (Nat.factorial (2 * C) : ℝ) * (2 : ℝ) ^ (8 * b * C) := by
            have := Nat.factorial_pos (2 * C); positivity
          have hdr : (0 : ℝ) < (Nat.factorial (2 * r) : ℝ) * (2 : ℝ) ^ (8 * b * r) := by
            have := Nat.factorial_pos (2 * r); positivity
          rw [mul_div_assoc', div_le_div_iff₀ hdC hdr]
          have hnat := hr8 r hr_lt
          have hR : (8 : ℝ) * (2 : ℝ) ^ (mchgExpMul * C) * ((Nat.factorial (2 * r) : ℝ) * (2 : ℝ) ^ (8 * b * r)) ≤
              ((Nat.factorial (2 * C) : ℝ) * (2 : ℝ) ^ (8 * b * C)) * (2 : ℝ) ^ (mchgExpMul * r) := by
            exact_mod_cast (by simpa [mul_assoc] using hnat)
          linarith
        have hpow8 := Lvm.Bip.one_sub_pow_ge_one_eighth hC2 hr_lt ht0 hCt1
        calc ((psiG0 b C * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0)) : ℝ≥0) : ℝ)
            ≤ ((psiG0 b C : ℝ≥0) : ℝ) := by
              have : psiG0 b C * (1 - (C : ℝ≥0) * (s : ℝ≥0) / (logCapBound : ℝ≥0)) ≤ psiG0 b C * 1 :=
                mul_le_mul_of_nonneg_left tsub_le_self bot_le
              simpa [mul_one] using (NNReal.coe_le_coe.mpr this)
          _ ≤ ((psiG0 b r : ℝ≥0) : ℝ) * ((1 : ℝ) / 8) := by linarith
          _ ≤ ((psiG0 b r : ℝ≥0) : ℝ) * (1 - t) ^ (2 * r) :=
              mul_le_mul_of_nonneg_left hpow8 (NNReal.coe_nonneg _)

end Packed674.Binding

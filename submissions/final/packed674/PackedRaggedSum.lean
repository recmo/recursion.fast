import PackedRaggedSelf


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

/-- Sum of scaled supporting-tangent `PHI-DISJ-E1` potentials across the truncated depths. -/
noncomputable def ragSumHMchg (L : Log) : ℝ≥0 :=
  ∑ i : Fin ragMchgTruncDepths.length, ragHMchgCell (ragMchgTruncDepths[i]).1 (ragMchgTruncDepths[i]).2 L

theorem ragSumHMchg_nil : ragSumHMchg [] = 0 := by
  unfold ragSumHMchg
  simp [ragHMchgCell_nil]

theorem ragNot_badMchg_of_sumHMchg_lt_one {L : Log} (h : ragSumHMchg L < 1) : ¬ ragBadMchg L := by
  rintro ⟨p, hp, hge⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  set idx : Fin ragMchgTruncDepths.length := ⟨i, hi⟩
  have h1 : (1 : ℝ≥0) ≤ ragHMchgCell (ragMchgTruncDepths[idx]).1 (ragMchgTruncDepths[idx]).2 L :=
    ragHMchgCell_ge_one (List.getElem_mem hi) hge
  set f : Fin ragMchgTruncDepths.length → ℝ≥0 := fun j =>
    ragHMchgCell (ragMchgTruncDepths[j]).1 (ragMchgTruncDepths[j]).2 L
  have hle : f idx ≤ ragSumHMchg L := Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ idx)
  exact not_lt.mpr (h1.trans hle) h

/-- Coupled `(d, d + 1)` per-query `ragSumHMchg` drift ceiling in units of `2^-139`. -/
def ragStepDeltaH (q : ByteArray) : ℕ :=
  match classify q with
  | some (_, tree, d, _, _) => drift tree d + drift tree (d + 1)
  | none => 0

theorem ragHMchgCell_snoc_unchanged {tree d : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hd1 : 1 ≤ d)
    (h1 : ∀ isInt j bw, classify q ≠ some (isInt, tree, d, j, bw))
    (h2 : ∀ j bw, classify q ≠ some (true, tree, d - 1, j, bw)) :
    ragHMchgCell tree d (L ++ [(q, a)]) = ragHMchgCell tree d L := by
  have hnohit : ∀ j, ¬ ragIsMchgHitAtNode L tree d j q a := by
    rintro j ⟨isInt, hmq, _⟩; exact h1 isInt j (bytes tree d) hmq
  have hnodes : ragMchgHitNodes tree d (L ++ [(q, a)]) = ragMchgHitNodes tree d L :=
    ragMchgHitNodes_snoc_nohit hnohit
  have hpair : ragMchgPairCount tree d (L ++ [(q, a)]) = ragMchgPairCount tree d L := by
    rw [ragMchgPairCount_snoc hd1]
    cases hm : classify q with
    | none => simp
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      dsimp only
      have ha : ¬ (t = tree ∧ d' = d) := by rintro ⟨rfl, rfl⟩; exact h1 isInt j' bw hm
      have hb : ¬ (isInt = true ∧ t = tree ∧ d' = d - 1) := by rintro ⟨rfl, rfl, rfl⟩; exact h2 j' bw hm
      rw [if_neg ha, if_neg hb, add_zero]
  have hpool : ∀ j, ragMchgNodePool tree d j (L ++ [(q, a)]) = ragMchgNodePool tree d j L := by
    intro j; rw [ragMchgNodePool_snoc hd1]
    cases hm : classify q with
    | none => simp
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      dsimp only
      have ha : ¬ (t = tree ∧ d' = d ∧ j' = j) := by rintro ⟨rfl, rfl, _⟩; exact h1 isInt j' bw hm
      have hb : ¬ (isInt = true ∧ t = tree ∧ d' = d - 1 ∧ j' = j / 2) := by
        rintro ⟨rfl, rfl, rfl, _⟩; exact h2 j' bw hm
      rw [if_neg ha, if_neg hb, add_zero]
  unfold ragHMchgCell ragPsiCell
  simp only [ragMchgNodeHits, hnodes, hpair]
  congr 2
  exact psiDisj_congr fun j _ => congrArg Nat.cast (hpool j)

theorem ragSumHMchg_snoc_of_none {L : Log} {q : ByteArray} (hm : classify q = none) (a : Digest) :
    ragSumHMchg (L ++ [(q, a)]) = ragSumHMchg L := by
  unfold ragSumHMchg
  refine Finset.sum_congr rfl fun i _ => ?_
  have hok := ragMchgTruncDepths_ok ragMchgTruncDepths[i] (List.getElem_mem i.isLt)
  exact ragHMchgCell_snoc_unchanged hok.2.1 (fun _ _ _ h => by rw [hm] at h; cases h)
    (fun _ _ h => by rw [hm] at h; cases h)

theorem ragSum_ite_nodup_le {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup) (x : α) (c : ℝ≥0) :
    (∑ i : Fin l.length, if l[i] = x then c else 0) ≤ c := by
  by_cases hx : ∃ i : Fin l.length, l[i] = x
  · obtain ⟨i₀, hi₀⟩ := hx
    have huniq : ∀ i : Fin l.length, l[i] = x → i = i₀ := fun i hi =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hi.trans hi₀.symm))
    calc (∑ i : Fin l.length, if l[i] = x then c else 0)
        = ∑ i : Fin l.length, if i = i₀ then c else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases h : i = i₀
            · subst h; rw [ite_eq_left hi₀, ite_eq_left rfl]
            · have hne : l[i] ≠ x := fun heq => h (huniq i heq)
              rw [ite_eq_right hne, ite_eq_right h]
      _ = c := by simp
      _ ≤ c := le_rfl
  · push Not at hx
    have hz : ∀ i : Fin l.length, (if l[i] = x then c else 0) = 0 := fun i => ite_eq_right (hx i)
    rw [Finset.sum_congr rfl fun i _ => hz i, Finset.sum_const_zero]
    exact zero_le

open Classical in
/-- Master one-step drift bound for `ragSumHMchg`: at most `(drift tree d + drift tree (d+1)) * 2^-139`! -/
theorem ragSumHMchg_step {L : Log} {q : ByteArray} (hl : L.length < logCap) :
    ∑ a : Digest, ragSumHMchg (L ++ [(q, a)]) ≤
      (ragSumHMchg L + (ragStepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
  cases hm : classify q with
  | none =>
    simp_rw [ragSumHMchg_snoc_of_none hm]
    unfold ragStepDeltaH; rw [hm]
    rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    unfold ragSumHMchg
    rw [Finset.sum_comm]
    have hcell : ∀ i : Fin ragMchgTruncDepths.length,
        ∑ a : Digest, ragHMchgCell (ragMchgTruncDepths[i]).1 (ragMchgTruncDepths[i]).2 (L ++ [(q, a)]) ≤
          (ragHMchgCell (ragMchgTruncDepths[i]).1 (ragMchgTruncDepths[i]).2 L +
            ((if ragMchgTruncDepths[i] = (tree, d) then (drift tree d : ℝ≥0) else 0) +
             (if ragMchgTruncDepths[i] = (tree, d + 1) then (drift tree (d + 1) : ℝ≥0) else 0)) *
              (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
      intro i
      set p := ragMchgTruncDepths[i]
      have hmem : p ∈ ragMchgTruncDepths := List.getElem_mem i.isLt
      have hok := ragMchgTruncDepths_ok p hmem
      by_cases hself : p = (tree, d)
      · have hne : p ≠ (tree, d + 1) := by rw [hself]; simp
        rw [if_pos hself, if_neg hne, add_zero]
        have hp1 : p.1 = tree := congrArg Prod.fst hself
        have hp2 : p.2 = d := congrArg Prod.snd hself
        rw [← hp1, ← hp2]
        exact ragHMchgCell_step_self hmem hl ⟨isInt, j, bw, by rwa [hp1, hp2]⟩
      · by_cases hpar : p = (tree, d + 1)
        · rw [if_neg hself, if_pos hpar, zero_add]
          have hp1 : p.1 = tree := congrArg Prod.fst hpar
          have hp2 : p.2 = d + 1 := congrArg Prod.snd hpar
          have hstep_a : ∀ a : Digest, ragHMchgCell p.1 p.2 (L ++ [(q, a)]) ≤
              ragHMchgCell p.1 p.2 L + (drift tree (d + 1) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := fun a => by
            cases isInt with
            | false =>
              rw [ragHMchgCell_snoc_unchanged hok.2.1
                (fun _ _ _ h => by rw [hm] at h; cases h; exact hself rfl)
                (fun _ _ h => by rw [hm] at h; cases h)]
              exact le_self_add
            | true =>
              rw [← hp1, ← hp2]
              exact ragHMchgCell_step_parent hmem hl ⟨j, bw, by rwa [hp1, hp2, Nat.add_sub_cancel]⟩
          calc ∑ a : Digest, ragHMchgCell p.1 p.2 (L ++ [(q, a)])
              ≤ ∑ _a : Digest, (ragHMchgCell p.1 p.2 L + (drift tree (d + 1) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) :=
                Finset.sum_le_sum fun a _ => hstep_a a
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
                  Nat.cast_pow, Nat.cast_ofNat]
        · rw [if_neg hself, if_neg hpar, add_zero, zero_mul, add_zero]
          have hsame : ∀ a : Digest, ragHMchgCell p.1 p.2 (L ++ [(q, a)]) = ragHMchgCell p.1 p.2 L := fun a =>
            ragHMchgCell_snoc_unchanged hok.2.1
              (fun _ _ _ h => by rw [hm] at h; cases h; exact hself rfl)
              (fun _ _ h => by
                rw [hm] at h; cases h
                exact hpar (Prod.ext rfl (by have := hok.2.1; omega)))
          simp_rw [hsame]
          rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
            Nat.cast_pow, Nat.cast_ofNat]
    calc ∑ i : Fin ragMchgTruncDepths.length, _
        ≤ ∑ i : Fin ragMchgTruncDepths.length,
            ((ragHMchgCell (ragMchgTruncDepths[i]).1 (ragMchgTruncDepths[i]).2 L +
              ((if ragMchgTruncDepths[i] = (tree, d) then (drift tree d : ℝ≥0) else 0) +
               (if ragMchgTruncDepths[i] = (tree, d + 1) then (drift tree (d + 1) : ℝ≥0) else 0)) *
                (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256) := Finset.sum_le_sum fun i _ => hcell i
      _ = (∑ i : Fin ragMchgTruncDepths.length, ragHMchgCell (ragMchgTruncDepths[i]).1 (ragMchgTruncDepths[i]).2 L +
            ((∑ i : Fin ragMchgTruncDepths.length,
                if ragMchgTruncDepths[i] = (tree, d) then (drift tree d : ℝ≥0) else 0) +
             (∑ i : Fin ragMchgTruncDepths.length,
                if ragMchgTruncDepths[i] = (tree, d + 1) then (drift tree (d + 1) : ℝ≥0) else 0)) *
              (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ (∑ i : Fin ragMchgTruncDepths.length, ragHMchgCell (ragMchgTruncDepths[i]).1 (ragMchgTruncDepths[i]).2 L +
            (ragStepDeltaH q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
          unfold ragStepDeltaH; rw [hm]; push_cast
          exact mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (add_le_add (ragSum_ite_nodup_le ragMchgTruncDepths ragMchgTruncDepths_nodup (tree, d) _)
                (ragSum_ite_nodup_le ragMchgTruncDepths ragMchgTruncDepths_nodup (tree, d + 1) _)) bot_le)) bot_le

end Packed674.Binding

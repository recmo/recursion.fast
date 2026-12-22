import PackedRaggedTop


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

/-- `q` is a query at node `(tree, d, j)` whose trimmed answer hits `ragExposedMchg L tree d j`. -/
def ragIsMchgHitAtNode (L : Log) (tree d j : ℕ) (q : ByteArray) (a : Digest) : Prop :=
  ∃ isInt, classify q = some (isInt, tree, d, j, bytes tree d) ∧
    trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j

open Classical in
/-- Distinct nodes `j < 2^d` at `(tree, d)` that experienced an MCHG hit along `L`. -/
noncomputable def ragMchgHitNodes (tree d : ℕ) (L : Log) : Finset ℕ :=
  (Finset.range (2 ^ d)).filter fun j =>
    ∃ t < L.length, match L[t]? with
      | some (q, a) => ragIsMchgHitAtNode (L.take t) tree d j q a
      | none => False

open Classical in
/-- Number of distinct hit nodes at `(tree, d)` along `L`. -/
noncomputable def ragMchgNodeHits (tree d : ℕ) (L : Log) : ℕ := (ragMchgHitNodes tree d L).card

theorem ragMchgHitNodes_nil (tree d : ℕ) : ragMchgHitNodes tree d [] = ∅ := by
  simp [ragMchgHitNodes]

theorem ragMchgNodeHits_nil (tree d : ℕ) : ragMchgNodeHits tree d [] = 0 := by
  simp [ragMchgNodeHits, ragMchgHitNodes_nil]

open Classical in
theorem ragMchgHitNodes_snoc_hit {tree d j : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hj : j < 2 ^ d) (hhit : ragIsMchgHitAtNode L tree d j q a) :
    ragMchgHitNodes tree d (L ++ [(q, a)]) = insert j (ragMchgHitNodes tree d L) := by
  ext j'
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hj', t, ht, hm⟩
    by_cases htl : t < L.length
    · right
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)] at hm
      exact ⟨hj', t, htl, hm⟩
    · have hteq : t = L.length := by omega
      subst hteq
      rw [List.getElem?_concat_length, List.take_left] at hm
      obtain ⟨_, hmq1, _⟩ := hhit
      obtain ⟨_, hmq2, _⟩ := hm
      rw [hmq1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq2
      left; exact hmq2.2.2.2.1.symm
  · rintro (rfl | ⟨hj', t, htl, hm⟩)
    · refine ⟨hj, L.length, by omega, ?_⟩
      rw [List.getElem?_concat_length, List.take_left]
      exact hhit
    · refine ⟨hj', t, by omega, ?_⟩
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
      exact hm

open Classical in
theorem ragMchgHitNodes_snoc_nohit {tree d : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hno : ∀ j, ¬ ragIsMchgHitAtNode L tree d j q a) :
    ragMchgHitNodes tree d (L ++ [(q, a)]) = ragMchgHitNodes tree d L := by
  ext j'
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hj', t, ht, hm⟩
    by_cases htl : t < L.length
    · rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)] at hm
      exact ⟨hj', t, htl, hm⟩
    · have hteq : t = L.length := by omega
      subst hteq
      rw [List.getElem?_concat_length, List.take_left] at hm
      exact (hno j' hm).elim
  · rintro ⟨hj', t, htl, hm⟩
    refine ⟨hj', t, by omega, ?_⟩
    rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
    exact hm

open Classical in
theorem ragMchgHitNodes_subset_append (tree d : ℕ) {L suffix : Log} :
    ragMchgHitNodes tree d L ⊆ ragMchgHitNodes tree d (L ++ suffix) := by
  intro j hj
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range] at hj ⊢
  obtain ⟨hj2, t, htl, hm⟩ := hj
  refine ⟨hj2, t, by simp; omega, ?_⟩
  rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
  exact hm

theorem ragMchgNodeHits_mono (tree d : ℕ) {L suffix : Log} :
    ragMchgNodeHits tree d L ≤ ragMchgNodeHits tree d (L ++ suffix) :=
  Finset.card_le_card (ragMchgHitNodes_subset_append tree d)

/-- Count of queries in `L` at depth `d` or parent depth `d - 1` of `tree`. -/
def ragMchgPairCount (tree d : ℕ) (L : Log) : ℕ :=
  (L.filter fun e => match classify e.1 with
    | some (_, t, d', _, _) => decide (t = tree ∧ d' = d)
    | none => false).length +
  (L.filter fun e => match classify e.1 with
    | some (true, t, d', _, _) => decide (t = tree ∧ d' = d - 1)
    | _ => false).length

theorem ragMchgPairCount_nil (tree d : ℕ) : ragMchgPairCount tree d [] = 0 := rfl

theorem ragMchgPairCount_le_length {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    ragMchgPairCount tree d L ≤ L.length := by
  unfold ragMchgPairCount
  have h := ragCountP_disjoint_add
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (_, t, d', _, _) => decide (t = tree ∧ d' = d) | none => false)
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (true, t, d', _, _) => decide (t = tree ∧ d' = d - 1) | _ => false)
    (fun _ => true)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun e he => by
      cases hm : classify e.1 with
      | none => simp [hm] at he
      | some v =>
        rcases v with ⟨isInt, t, d', j', bw⟩
        simp only [hm, decide_eq_true_eq] at he
        cases isInt <;> simp; omega) L
  simpa using h

theorem ragMchgPairCount_snoc {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) (q : ByteArray) (a : Digest) :
    ragMchgPairCount tree d (L ++ [(q, a)]) = ragMchgPairCount tree d L +
      match classify q with
      | some (isInt, t, d', _, _) =>
        if t = tree ∧ d' = d then 1
        else if isInt = true ∧ t = tree ∧ d' = d - 1 then 1
        else 0
      | none => 0 := by
  unfold ragMchgPairCount
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  cases hm : classify q with
  | none => simp [hm]
  | some v =>
    rcases v with ⟨isInt, t, d', j', bw⟩
    by_cases h1 : t = tree ∧ d' = d
    · have hne : d' ≠ d - 1 := by omega
      obtain ⟨rfl, rfl⟩ := h1
      cases isInt <;> simp [hm, hne] <;> omega
    · cases isInt
      · simp [hm, h1]
      · by_cases h2 : t = tree ∧ d' = d - 1
        · obtain ⟨rfl, rfl⟩ := h2
          have hne : d - 1 ≠ d := by omega
          simp [hm, hne]; omega
        · simp [hm, h1, h2]

/-- Un-deduplicated query pool count at `(tree, d, j)`: self queries at `(tree, d, j)` plus
parent internal queries at `(tree, d - 1, j / 2)`. -/
def ragMchgNodePool (tree d j : ℕ) (L : Log) : ℕ :=
  (L.filter fun e => match classify e.1 with
    | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
    | none => false).length +
  (L.filter fun e => match classify e.1 with
    | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
    | _ => false).length

theorem ragMchgNodePool_nil (tree d j : ℕ) : ragMchgNodePool tree d j [] = 0 := rfl

open Classical in
theorem ragCard_exposedMchg_le_nodePool {L : Log} {tree d j : ℕ} :
    (ragExposedMchg L tree d j).card ≤ ragMchgNodePool tree d j L := by
  unfold ragExposedMchg ragMchgNodePool
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add ?_ ?_
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map] <;> exact le_rfl
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map] <;> exact le_rfl

theorem ragMchgNodePool_snoc {tree d j : ℕ} (hd1 : 1 ≤ d) (L : Log) (q : ByteArray) (a : Digest) :
    ragMchgNodePool tree d j (L ++ [(q, a)]) = ragMchgNodePool tree d j L +
      match classify q with
      | some (isInt, t, d', j', _) =>
        if t = tree ∧ d' = d ∧ j' = j then 1
        else if isInt = true ∧ t = tree ∧ d' = d - 1 ∧ j' = j / 2 then 1
        else 0
      | none => 0 := by
  unfold ragMchgNodePool
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  cases hm : classify q with
  | none => simp [hm]
  | some v =>
    rcases v with ⟨isInt, t, d', j', bw⟩
    by_cases h1 : t = tree ∧ d' = d ∧ j' = j
    · have hne : d' ≠ d - 1 := by omega
      obtain ⟨rfl, rfl, rfl⟩ := h1
      cases isInt <;> simp [hm, hne] <;> omega
    · cases isInt
      · simp [hm, h1]
      · by_cases h2 : t = tree ∧ d' = d - 1 ∧ j' = j / 2
        · obtain ⟨rfl, rfl, rfl⟩ := h2
          have hne : d - 1 ≠ d := by omega
          simp [hm, hne]; omega
        · simp [hm, h1, h2]

theorem ragMchgPairCount_le_sum_nodePool {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    ragMchgPairCount tree d L ≤ ∑ j ∈ Finset.range (2 ^ d), ragMchgNodePool tree d j L := by
  induction L using List.reverseRecOn with
  | nil => simp [ragMchgPairCount_nil, ragMchgNodePool_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q, a⟩
    rw [ragMchgPairCount_snoc hd1]
    have hge_each : ∀ j ∈ Finset.range (2 ^ d), ragMchgNodePool tree d j L ≤ ragMchgNodePool tree d j (L ++ [(q, a)]) :=
      fun j _ => by rw [ragMchgNodePool_snoc hd1]; omega
    cases hm : classify q with
    | none =>
      simp only [hm, add_zero]
      exact ih.trans (Finset.sum_le_sum hge_each)
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      have hb := classify_bounds hm
      by_cases h1 : t = tree ∧ d' = d
      · obtain ⟨rfl, rfl⟩ := h1
        have hj' : j' ∈ Finset.range (2 ^ d') := Finset.mem_range.mpr hb.2.2.1
        have hstep : ragMchgNodePool t d' j' (L ++ [(q, a)]) = ragMchgNodePool t d' j' L + 1 := by
          rw [ragMchgNodePool_snoc hd1, hm]; simp
        have hsum_add : (∑ j ∈ Finset.range (2 ^ d'), ragMchgNodePool t d' j L) + 1 ≤
            ∑ j ∈ Finset.range (2 ^ d'), ragMchgNodePool t d' j (L ++ [(q, a)]) := by
          rw [← Finset.add_sum_erase _ _ hj', ← Finset.add_sum_erase _ (fun j => ragMchgNodePool t d' j (L ++ [(q, a)])) hj',
            hstep]
          have herase := Finset.sum_le_sum (s := (Finset.range (2 ^ d')).erase j')
            (fun j hj => hge_each j (Finset.mem_of_mem_erase hj))
          omega
        simp only [hm, and_self, ↓reduceIte]
        omega
      · by_cases h2 : isInt = true ∧ t = tree ∧ d' = d - 1
        · obtain ⟨rfl, rfl, rfl⟩ := h2
          have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
            rw [← pow_succ', show d - 1 + 1 = d by omega]
          have hj0 : 2 * j' ∈ Finset.range (2 ^ d) := Finset.mem_range.mpr (by have := hb.2.2.1; omega)
          have hdiv : (2 * j') / 2 = j' := by omega
          have hstep : ragMchgNodePool t d (2 * j') (L ++ [(q, a)]) = ragMchgNodePool t d (2 * j') L + 1 := by
            rw [ragMchgNodePool_snoc hd1, hm]; dsimp only
            have hne1 : ¬ (t = t ∧ d - 1 = d ∧ j' = 2 * j') := by omega
            rw [if_neg hne1, if_pos ⟨rfl, rfl, rfl, hdiv.symm⟩]
          have hsum_add : (∑ j ∈ Finset.range (2 ^ d), ragMchgNodePool t d j L) + 1 ≤
              ∑ j ∈ Finset.range (2 ^ d), ragMchgNodePool t d j (L ++ [(q, a)]) := by
            rw [← Finset.add_sum_erase _ _ hj0, ← Finset.add_sum_erase _ (fun j => ragMchgNodePool t d j (L ++ [(q, a)])) hj0,
              hstep]
            have herase := Finset.sum_le_sum (s := (Finset.range (2 ^ d)).erase (2 * j'))
              (fun j hj => hge_each j (Finset.mem_of_mem_erase hj))
            omega
          have hne_pair : ¬ (t = t ∧ d - 1 = d) := by omega
          dsimp only; rw [ite_eq_right hne_pair, ite_eq_left ⟨rfl, rfl, rfl⟩]
          omega
        · simp only [hm, h1, h2, ↓reduceIte, add_zero]
          exact ih.trans (Finset.sum_le_sum hge_each)
/-- Truncated MCHG depth list `(tree, d)` across all 3 trees with `bytes tree d < mchgTopBytes`. -/
def ragMchgTruncDepths : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun tree =>
    ((List.range (height tree)).map fun k => (tree, k + 1)).filter fun p =>
      decide (bytes p.1 p.2 < mchgTopBytes)

theorem ragMchgTruncDepths_length_le : ragMchgTruncDepths.length ≤ 64 := by decide +kernel

theorem ragMchgTruncDepths_nodup : ragMchgTruncDepths.Nodup := by decide +kernel

theorem ragMchgTruncDepths_ok : ∀ p ∈ ragMchgTruncDepths,
    p.1 < 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ height p.1 ∧ bytes p.1 p.2 < mchgTopBytes ∧
      mchgDepthOK (bytes p.1 p.2) (cap p.1 p.2) = true := by
  have h : ragMchgTruncDepths.all (fun p =>
      decide (p.1 < 3 ∧ 1 ≤ p.2 ∧ p.2 ≤ height p.1 ∧ bytes p.1 p.2 < mchgTopBytes) &&
        mchgDepthOK (bytes p.1 p.2) (cap p.1 p.2)) = true := by decide +kernel
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2, h1.2⟩

theorem ragMem_mchgTruncDepths {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree)
    (hlt : bytes tree d < mchgTopBytes) : (tree, d) ∈ ragMchgTruncDepths := by
  unfold ragMchgTruncDepths
  rw [List.mem_flatMap]
  refine ⟨tree, List.mem_range.mpr ht, ?_⟩
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by ext <;> dsimp <;> omega⟩,
    decide_eq_true hlt⟩

/-- MCHG multi-collision bad event across the truncated depths: `≥ C(tree, d)` distinct hit nodes. -/
def ragBadMchg (L : Log) : Prop :=
  ∃ p ∈ ragMchgTruncDepths, cap p.1 p.2 ≤ ragMchgNodeHits p.1 p.2 L

theorem ragNot_badMchg_nil : ¬ ragBadMchg [] := by
  rintro ⟨p, hp, hge⟩
  rw [ragMchgNodeHits_nil] at hge
  have hok := (ragMchgTruncDepths_ok p hp).2.2.2.2
  have hlt := (ragMchgTruncDepths_ok p hp).2.2.2.1
  unfold mchgDepthOK at hok
  have hne : (bytes p.1 p.2 == mchgTopBytes) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
  omega

theorem ragBadMchg_mono {L suffix : Log} (h : ragBadMchg L) : ragBadMchg (L ++ suffix) := by
  obtain ⟨p, hp, hge⟩ := h
  exact ⟨p, hp, hge.trans (ragMchgNodeHits_mono p.1 p.2)⟩

/-! ### Supporting-tangent potential `H_C` for `PHI-DISJ-E1` (`ragSumHMchg`) -/

end Packed674.Binding

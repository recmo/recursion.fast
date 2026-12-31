import OpeningTrace76BankCount

section ScopePackedMeanBank

namespace Packed674.Opening76Bank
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

def baseAllow (t : ℕ) : ℕ := if t = 0 then 69020 else if t = 1 then 6020 else 610
def drawsOf (t : ℕ) : ℕ := if t = 0 then 14 else if t = 1 then 11 else 9

theorem baseAllow_pos (t : ℕ) : 0 < baseAllow t := by
  unfold baseAllow; split_ifs <;> decide

noncomputable def εDraw : ℝ≥0 := 1895 * (2 : ℝ≥0)⁻¹ ^ 139

noncomputable def bankMult (t H : ℕ) : ℝ≥0 :=
  (((baseAllow t + H : ℕ) : ℝ≥0) / (baseAllow t : ℝ≥0)) ^ drawsOf t

theorem bankMult_zero (t : ℕ) : bankMult t 0 = 1 := by
  unfold bankMult
  have hp : (baseAllow t : ℝ≥0) ≠ 0 := by exact_mod_cast (baseAllow_pos t).ne'
  simp [hp]

theorem one_le_bankMult (t H : ℕ) : 1 ≤ bankMult t H := by
  unfold bankMult
  have hp : (0 : ℝ≥0) < (baseAllow t : ℝ≥0) := by exact_mod_cast baseAllow_pos t
  refine one_le_pow₀ ((one_le_div hp).mpr ?_)
  exact_mod_cast Nat.le_add_right (baseAllow t) H

theorem bankMult_mono (t : ℕ) {H₁ H₂ : ℕ} (h : H₁ ≤ H₂) : bankMult t H₁ ≤ bankMult t H₂ := by
  unfold bankMult
  gcongr

theorem bankMult_add_le (t H w : ℕ) :
    bankMult t (H + w) ≤ bankMult t H * (1 + (bankMult t w - 1)) := by
  rw [add_tsub_cancel_of_le (one_le_bankMult t w)]
  unfold bankMult
  rw [← mul_pow]
  refine pow_le_pow_left' ?_ _
  have hp : (0 : ℝ≥0) < (baseAllow t : ℝ≥0) := by exact_mod_cast baseAllow_pos t
  rw [div_mul_div_comm, div_le_div_iff₀ hp (mul_pos hp hp)]
  have hnat : (baseAllow t + (H + w)) * (baseAllow t * baseAllow t) ≤
      (baseAllow t + H) * (baseAllow t + w) * baseAllow t := by
    calc (baseAllow t + (H + w)) * (baseAllow t * baseAllow t)
        = baseAllow t ^ 3 + baseAllow t ^ 2 * H + baseAllow t ^ 2 * w := by ring
      _ ≤ baseAllow t ^ 3 + baseAllow t ^ 2 * H + baseAllow t ^ 2 * w + baseAllow t * H * w :=
          Nat.le_add_right _ _
      _ = (baseAllow t + H) * (baseAllow t + w) * baseAllow t := by ring
  exact_mod_cast hnat

open Classical in
/-- Weighted leaf count of truncated (`bytes < 31`) node collisions in tree `t`. -/
noncomputable def truncHitWeight (t : ℕ) (L : Log) : ℕ :=
  ∑ k ∈ (Finset.range (height t)).filter (fun k => bytes t (k + 1) < 31),
    ragMchgNodeHits t (k + 1) L * 2 ^ (height t - (k + 1))

open Classical in
/-- Per-tree draw excess at log `L`. -/
noncomputable def treeExcess (t : ℕ) (L : Log) : ℝ≥0 :=
  εDraw * (bankMult t (truncHitWeight t L) - 1)

open Classical in
/-- Total Mean-Charging draw excess across all three Merkle trees at log `L`. -/
noncomputable def logExcess (L : Log) : ℝ≥0 :=
  ∑ t ∈ Finset.range 3, treeExcess t L

open Classical in
/-- Mean-Charging bank `(logCap - |L|) * logExcess L`. -/
noncomputable def bankMchg (L : Log) : ℝ≥0 :=
  ((logCap - L.length : ℕ) : ℝ≥0) * logExcess L

theorem truncHitWeight_nil (t : ℕ) : truncHitWeight t [] = 0 := by
  simp [truncHitWeight, ragMchgNodeHits_nil]

theorem logExcess_nil : logExcess [] = 0 := by
  simp [logExcess, treeExcess, truncHitWeight_nil, bankMult_zero]

theorem bankMchg_nil : bankMchg [] = 0 := by
  simp [bankMchg, logExcess_nil]

theorem treeExcess_le_logExcess {t : ℕ} (ht : t < 3) (L : Log) :
    treeExcess t L ≤ logExcess L :=
  Finset.single_le_sum (f := fun x => treeExcess x L) (fun _ _ => zero_le) (Finset.mem_range.mpr ht)

theorem truncHitWeight_single (t : ℕ) (q : ByteArray) (a : Digest) :
    truncHitWeight t [(q, a)] = 0 := by
  have hno : ∀ k, ragMchgHitNodes t (k + 1) [(q, a)] = ∅ := fun k => by
    have h0 : ∀ j, ¬ ragIsMchgHitAtNode [] t (k + 1) j q a := by
      rintro j ⟨_, _, hmem⟩
      simp [ragExposedMchg] at hmem
    simpa [List.nil_append, ragMchgHitNodes_nil] using
      (ragMchgHitNodes_snoc_nohit (L := []) (q := q) (a := a) h0)
  unfold truncHitWeight ragMchgNodeHits
  simp [hno]

theorem bankMchg_single (q : ByteArray) (a : Digest) : bankMchg [(q, a)] = 0 := by
  simp [bankMchg, logExcess, treeExcess, truncHitWeight_single, bankMult_zero]

theorem truncHitWeight_snoc_unchanged {t : ℕ} {L : Log} {q : ByteArray} (a : Digest)
    (hno : ∀ isInt d j bw, classify q = some (isInt, t, d, j, bw) → ¬ (1 ≤ d ∧ d ≤ height t ∧ bytes t d < 31)) :
    truncHitWeight t (L ++ [(q, a)]) = truncHitWeight t L := by
  unfold truncHitWeight
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk_lt, hk_bw⟩ := Finset.mem_filter.mp hk
  have hk_r := Finset.mem_range.mp hk_lt
  have h0 : ∀ j, ¬ ragIsMchgHitAtNode L t (k + 1) j q a := by
    rintro j ⟨isInt, hmq, _⟩
    exact hno isInt (k + 1) j (bytes t (k + 1)) hmq ⟨by omega, by omega, hk_bw⟩
  unfold ragMchgNodeHits
  rw [ragMchgHitNodes_snoc_nohit h0]

theorem logExcess_snoc_of_none {L : Log} {q : ByteArray} (hm : classify q = none) (a : Digest) :
    logExcess (L ++ [(q, a)]) = logExcess L := by
  unfold logExcess treeExcess
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [truncHitWeight_snoc_unchanged a (fun _ _ _ _ h => by rw [hm] at h; cases h)]

theorem bankMchg_snoc_release {L : Log} {q : ByteArray} (hl : L.length < logCap)
    (hm : classify q = none) (a : Digest) :
    bankMchg (L ++ [(q, a)]) + logExcess L = bankMchg L := by
  unfold bankMchg
  rw [List.length_append, List.length_singleton, logExcess_snoc_of_none hm]
  have hsub : logCap - L.length = (logCap - (L.length + 1)) + 1 := by omega
  rw [hsub]
  push_cast
  ring

open Classical in
theorem bankMchg_sum_release {L : Log} {q : ByteArray} (hl : L.length < logCap)
    (hm : classify q = none) :
    (∑ a : Digest, bankMchg (L ++ [(q, a)])) + logExcess L * 2 ^ 256 = bankMchg L * 2 ^ 256 := by
  have h1 : ∑ a : Digest, (bankMchg (L ++ [(q, a)]) + logExcess L) =
      ∑ _a : Digest, bankMchg L :=
    Finset.sum_congr rfl fun a _ => bankMchg_snoc_release hl hm a
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    fintype_card_digest, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (logExcess L),
    mul_comm _ (bankMchg L), Nat.cast_pow, Nat.cast_ofNat] at h1
  exact h1

theorem ragMchgNodePool_le_length {tree d j : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    ragMchgNodePool tree d j L ≤ L.length := by
  unfold ragMchgNodePool
  have h := ragCountP_disjoint_add
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j) | none => false)
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2) | _ => false)
    (fun _ => true)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun e he => by
      cases hm : classify e.1 with
      | none => simp [hm] at he
      | some v =>
        rcases v with ⟨isInt, t, d', j', bw⟩
        simp only [hm, decide_eq_true_eq] at he
        cases isInt <;> simp; omega) L
  simpa using! h


end Packed674.Opening76Bank
end ScopePackedMeanBank

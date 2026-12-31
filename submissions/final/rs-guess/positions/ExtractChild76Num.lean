import ExtractChild76Segment
import ExtractChild76Goal
import ExtractChild76Split
namespace Packed674.ExtractChild76
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open Lvm6.Inner4Ary.XDesc
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
open Lvm6.BipBridge (notStateHit_of_notFullBad)
open scoped ENNReal

open _root_.Trial.Ladder (initial lastStd)
theorem num4_1 :
    ((last.gs).map GroupX.nr).sum = 6 ∧ 128 ≤ nc4 1 6 ∧ 1 ≤ 517 ∧
    (∀ k ≤ 6, regs ≤ buffer1 k ∧ buffer1 k + bsz 20 0 6 k ≤ 2 ^ 36 ∧ wB4 0 ≤ buffer1 k) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → buffer1 k + bsz 20 0 6 k ≤ buffer1 k' ∨ buffer1 k' + bsz 20 0 6 k' ≤ buffer1 k) ∧
    (∀ k ≤ 6, 1 ≤ k → cutoff ≤ buffer1 k ∧ buffer1 k + bsz 20 0 6 k ≤ columns1) ∧
    (∀ k ≤ 6, (tables1 + 12 ≤ buffer1 k ∨ buffer1 k + bsz 20 0 6 k ≤ tables1) ∧
      ((tables1 + 16) + 12 ≤ buffer1 k ∨ buffer1 k + bsz 20 0 6 k ≤ (tables1 + 16))) ∧
    cutoff ≤ tables1 ∧ tables1 + 12 ≤ (tables1 + 16) ∧ (tables1 + 16) + 13 < scratch1 ∧ cutoff ≤ scratch1 ∧
    fdEnd (scratch1) 20 ≤ columns1 ∧ columns1 + str4 1 * 128 ≤ 2 ^ 36 ∧ buffer1 0 = wB4 1 := by
  decide +kernel

theorem num4_0 :
    ((first.gs).map GroupX.nr).sum = 7 ∧ 256 ≤ nc4 0 7 ∧ 1 ≤ 32774 ∧
    (∀ k ≤ 7, regs ≤ buffer k ∧ buffer k + bsz 22 0 7 k ≤ 2 ^ 36 ∧
      columns1 + str4 1 * 128 ≤ buffer k ∧ buffer k + bsz 22 0 7 k ≤ columns) ∧
    (∀ k ≤ 7, ∀ k' ≤ 7, k ≠ k' → buffer k + bsz 22 0 7 k ≤ buffer k' ∨ buffer k' + bsz 22 0 7 k' ≤ buffer k) ∧
    (∀ k ≤ 7, (tables + 14 ≤ buffer k ∨ buffer k + bsz 22 0 7 k ≤ tables) ∧
      ((tables + 16) + 14 ≤ buffer k ∨ buffer k + bsz 22 0 7 k ≤ (tables + 16))) ∧
    tables + 14 ≤ (tables + 16) ∧ (tables + 16) + 15 < scratch ∧ fdEnd (scratch) 22 ≤ columns ∧
    columns + str4 0 * 256 ≤ 2 ^ 36 ∧ rows + 97 * 2 ^ 22 ≤ cutoff := by
  decide +kernel

theorem groups0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (7) 0 (tables) ((tables + 16)) (buffer) (7))
    (hL : ∀ r < 7, (sbList M₀ (ht4 0 + 1) (ht4 0) (32774) ((tables + 16)) r
      (colsL M₀ (ht4 0 + 1) (ht4 0) (32774) (tables) ((tables + 16)) C₀ r)).length = 32774 + 3) :
    GrpsOK M₀ (ht4 0 + 1) (ht4 0) (scratch) (columns) (str4 0) (32774) (tables) ((tables + 16)) C₀ (nc4 0) sz (first.gs) 0 := by
  have hbf : ∀ k ≤ 7, buffer k < 2 ^ 64 := fun k hk ↦ by
    interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 7 → (sbList M₀ (ht4 0 + 1) (ht4 0) (32774) ((tables + 16)) (r + j)
      (colsL M₀ (ht4 0 + 1) (ht4 0) (32774) (tables) ((tables + 16)) C₀ (r + j))).length = 32774 + 3 :=
    fun r j h ↦ hL (r + j) h
  · simp only [first, GrpsOK]
    refine ⟨?_, ?_, trivial⟩
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [group] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' 0 j (by simp only [group] at hj ⊢; omega))
    · refine grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ by simp only [group] at hj; interval_cases j <;> decide +kernel)
        (fun j hj ↦ hL' (0 + 4) j (by simp only [group] at hj ⊢; omega))

theorem groups1 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (6) 0 (tables1) ((tables1 + 16)) (buffer1) (6))
    (hL : ∀ r < 6, (sbList M₀ (ht4 1 + 1) (ht4 1) (517) ((tables1 + 16)) r
      (colsL M₀ (ht4 1 + 1) (ht4 1) (517) (tables1) ((tables1 + 16)) C₀ r)).length = 517 + 3) :
    GrpsOK M₀ (ht4 1 + 1) (ht4 1) (scratch1) (columns1) (str4 1) (517) (tables1) ((tables1 + 16)) C₀ (nc4 1) sz (last.gs) 0 := by
  have hbf : ∀ k ≤ 6, buffer1 k < 2 ^ 64 := fun k hk ↦ by
    interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (sbList M₀ (ht4 1 + 1) (ht4 1) (517) ((tables1 + 16)) (r + j)
      (colsL M₀ (ht4 1 + 1) (ht4 1) (517) (tables1) ((tables1 + 16)) C₀ (r + j))).length = 517 + 3 :=
    fun r j h ↦ hL (r + j) h
  · simp only [last, GrpsOK]
    refine ⟨grpOK_of hT hbf (by decide) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
      (fun j hj ↦ by simp only [lastGroup] at hj; interval_cases j <;> decide +kernel)
      (fun j hj ↦ hL' 0 j (by simp only [lastGroup] at hj ⊢; omega)), trivial⟩

theorem bitsToNat_whir_eq {κ : ℕ} (u : Fin κ → Bool) :
    Lvm6.Subfield32.Whir.bitsToNat u = bitsToNat u := rfl

theorem holdsW_rows4_1 {M : Mem} {capBytes : ByteArray} {L : Log}
    (hrow : ∀ p < 2 ^ 20, ∀ t < 128, rdK M (wB4 1 + 128 * p + t) = (word4Of L capBytes 20 1024 p).getD t 0)
    (c0 : ℕ × ℕ × LeanVM.Protocol.Compile.Word) :
    HoldsW M (wB4 1) 20 (0 + 6) (lastStd.word ([c0, (20, 128, word4Of L capBytes 20 1024)].take (lastStd.i + 1))) := by
  intro p u
  have hu : bitsToNat u < 64 := bitsToNat_lt u
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by omega)
  show Lvm6.X.rdE2 M (wB4 1 + 2 * (↑p * 2 ^ 6 + bitsToNat u)) =
    word4K lane4E2 1 (0 + 6) 20 ([c0, (20, 128, word4Of L capBytes 20 1024)].take 2) u p
  simp only [word4K, List.take_succ_cons, List.take_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
    lane4E2, Nat.mod_eq_of_lt hp, bitsToNat_whir_eq]
  rw [show wB4 1 + 2 * (↑p * 2 ^ 6 + bitsToNat u) = wB4 1 + 128 * ↑p + 2 * bitsToNat u by ring,
    Lvm6.X.rdE2, show wB4 1 + 128 * (p : ℕ) + 2 * bitsToNat u + 1 = wB4 1 + 128 * p + (2 * bitsToNat u + 1) by omega,
    a0, a1]

theorem dec4_of_rep {Tc : CT E2 (0 + 7)} {U : Tup E2 (0 + 7)} (hR : RepT (32774) Tc U) (x : ℕ) :
    Packed674.ExtractChild76.dec4 U x = (Tc (fun i ↦ x.testBit (15 + i)) (bitsToNat fun i : Fin 15 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 15 - 1 + 7 + 1), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) := hR
  set u : Fin (0 + 7) → Bool := fun i ↦ x.testBit (15 + i)
  have hs : ∑ j ∈ Finset.range (2 ^ 15 + 7), Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2) =
      ∑ j ∈ Finset.range (2 ^ 15 + 7), Polynomial.C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (Finset.mem_range.1 hj) (by norm_num))]
  simp only [Packed674.ExtractChild76.dec4]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM ptK j : Polynomial E2)) (2 ^ 15 - 1 + 7 + 1),
    show 2 ^ 15 - 1 + 7 + 1 = 2 ^ 15 + 7 by norm_num, hs, lowMsgF_sum_novelF (by norm_num) (by norm_num)]

theorem fdep4_bounds (i k : ℕ) (hi : i < 2) (hk : k < 8) :
    (∀ o < 4, regs ≤ FDep4.ch i k + o ∧ FDep4.ch i k + o < cutoff ∧ FDep4.ch i k + o < columns1) ∧
    FDep4.ch i k + 4 < 2 ^ 64 ∧ FDep4.ch i k + 4 ≤ wB4 0 ∧ FDep4.ch i k + 4 ≤ cutoff := by
  interval_cases i <;> interval_cases k <;> decide +kernel

theorem fdep4_hi_bounds (k : ℕ) (hk : k < 7) :
    regs ≤ FDep4.hi 0 + 2 * k ∧ FDep4.hi 0 + 2 * k < cutoff ∧
    regs ≤ FDep4.hi 0 + 2 * k + 1 ∧ FDep4.hi 0 + 2 * k + 1 < cutoff := by
  interval_cases k <;> decide +kernel

theorem fin4_par_facts :
    (∀ s, lastStd.t₀ ≤ s → s + 1 < lastStd.t₀ + 6 →
      (lastStd.par s).A ≤ (lastStd.par (s + 1)).A - 1) ∧
    (0 < 6 → 24162 - 6 ≤ (lastStd.par lastStd.t₀).A - 1) ∧
    (∀ t, lastStd.t₀ ≤ t → t < lastStd.t₀ + 6 → lastStd.Fv.d + 3 ≤ (lastStd.par t).A) := by
  refine ⟨fun s h1 h2 => ?_, by decide +kernel, fun t h1 h2 => ?_⟩
  · change 1 ≤ s at h1; change s + 1 < 7 at h2
    have hs : s < 6 := by omega
    interval_cases s <;> decide +kernel
  · change 1 ≤ t at h1; change t < 7 at h2
    interval_cases t <;> decide +kernel

theorem mid4_par_facts :
    (∀ s, initial.t₀ ≤ s → s + 1 < initial.t₀ + 7 →
      (initial.par s).A ≤ (initial.par (s + 1)).A - 1) ∧
    (0 < 7 → 373500 - 7 ≤ (initial.par initial.t₀).A - 1) ∧
    (∀ t, initial.t₀ ≤ t → t < initial.t₀ + 7 →
      initial.L.d + 3 ≤ (initial.par t).A) := by
  · refine ⟨fun s h1 h2 => ?_, by decide +kernel, fun t h1 h2 => ?_⟩
    · change 1 ≤ s at h1; change s + 1 < 8 at h2; have hs : s < 7 := by omega
      interval_cases s <;> decide +kernel
    · change 1 ≤ t at h1; change t < 8 at h2
      interval_cases t <;> decide +kernel

end Packed674.ExtractChild76

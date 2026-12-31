import OpeningTrace76Pool
import BitGrade
import PackedIndexKeys
import BipartiteBank
import Batteries.Tactic.OpenPrivate

section ScopePackedRagged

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

-- Adapt JointBinding to the 224-byte leaves, new heights and grade table.
abbrev IsMerkleSize (n : Nat) : Prop := n = 69 ∨ n = 229 ∨ n = 261

namespace Grade

def code (t r : Nat) : Nat :=
  if t < 3 ∧ r < 16 then
    let bits := ((Recovered.grades true)[t]!)[r]!
    if bits = 248 then 31 else bits - 225
  else 31

theorem range (t r : Nat) :
    (4 ≤ code t r ∧ code t r < 23) ∨ code t r = 31 := by
  by_cases h : t < 3 ∧ r < 16
  · have all : ∀ i : Fin 3, ∀ j : Fin 16,
        (4 ≤ code i j ∧ code i j < 23) ∨ code i j = 31 := by decide +kernel
    exact all ⟨t,h.1⟩ ⟨r,h.2⟩
  · simp [code,h]

theorem top (t r : Nat) (h : code t r = 31) : code t (r+1) = 31 := by
  by_cases inTable : t < 3 ∧ r < 16
  · have all : ∀ i : Fin 3, ∀ j : Fin 16, code i j = 31 → code i (j.val+1) = 31 := by decide +kernel
    exact all ⟨t,inTable.1⟩ ⟨r,inTable.2⟩ h
  · rw [code,ite_eq_right (by omega)]

end Grade

-- Classify malformed requests too. The extractor indexes them by length and header.
def height (t : Nat) := if t = 0 then 24 else if t = 1 then 23 else 22
def bytes (t d : Nat) :=
  if d = 0 then 32 else Grade.code t (height t - d)

theorem bytes_ok (t d : Nat) :
    (4 ≤ bytes t d ∧ bytes t d < 23) ∨ bytes t d = 31 ∨ bytes t d = 32 := by
  unfold bytes
  split
  · exact .inr (.inr rfl)
  · exact (Grade.range _ _).imp_right Or.inl

def classify (q : ByteArray) : Option (Bool × Nat × Nat × Nat × Nat) := do
  guard (IsMerkleSize q.size)
  let (_,n) ← mchgHdr5Parts q
  let t := n / 2^29
  let i := n % 2^29
  let d := i.log2
  guard (t < 3 ∧ 1 ≤ i ∧ d ≤ height t ∧ i - 2^d < 2^d)
  return (decide (q.size = 69),t,d,i - 2^d,bytes t d)

theorem classify_bounds {q : ByteArray} {isInt : Bool} {tree d j bw : ℕ}
    (h : classify q = some (isInt, tree, d, j, bw)) :
    tree < 3 ∧ d ≤ height tree ∧ j < 2 ^ d ∧ bw = bytes tree d ∧
      (IsMerkleSize q.size) := by
  simp only [classify,guard,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  split_ifs at h <;> simp_all [Prod.mk.injEq]
  grind

theorem parent_top : ∀ tree d, tree < 3 → 1 ≤ d → d ≤ height tree →
    bytes tree d = mchgTopBytes → mchgTopBytes ≤ bytes tree (d - 1) := by
  intro t d ht hd hi eq
  change bytes t d = 31 at eq
  change 31 ≤ bytes t (d-1)
  rw [bytes,ite_eq_right (by omega)] at eq
  rw [bytes]
  split
  · decide
  · rw [show height t - (d-1) = height t - d + 1 by omega,Grade.top _ _ eq]

end Packed674.Opening76Bank

end ScopePackedRagged

section ScopePackedRaggedTop

-- Specialized from #674 BipartiteMerkle for the packed heap addresses.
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

open Classical in
/-- Digests exposed at MCHG node `(tree, d, j)` (`1 ≤ d ≤ H`, width `bw = bytes tree d`) by log `L`:
all earlier answers at `(tree, d, j)` plus child `j % 2` of all earlier parent queries at `(tree, d - 1, j / 2)`. -/
noncomputable def ragExposedMchg (L : Log) (tree d j : ℕ) : Finset Digest :=
  let bw := bytes tree d
  ((L.filter fun e => match classify e.1 with
      | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
      | none => false).map fun e => trimMchg bw e.2).toFinset ∪
  ((L.filter fun e => match classify e.1 with
      | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
      | _ => false).map fun e => childMchg bw e.1 (j % 2)).toFinset

/-- Predicate: query `q` is a top-band MCHG query (`bw ≥ mchgTopBytes`, i.e., `d = 0` or `bw = mchgTopBytes`). -/
def ragIsTopMchg (q : ByteArray) : Bool :=
  match classify q with
  | some (_, _, _, _, bw) => decide (mchgTopBytes ≤ bw)
  | none => false

/-- Count of top-band MCHG queries (`bw ∈ {32, mchgTopBytes}`) in `L`. -/
def ragMTop (L : Log) : ℕ := (L.filter fun e => ragIsTopMchg e.1).length

@[simp] theorem mTop_nil : ragMTop [] = 0 := rfl

theorem ragMTop_snoc (L : Log) (q : ByteArray) (a : Digest) :
    ragMTop (L ++ [(q, a)]) = ragMTop L + if ragIsTopMchg q = true then 1 else 0 := by
  unfold ragMTop; rw [List.filter_append, List.length_append]
  cases h : ragIsTopMchg q <;> simp [h]

theorem ragMTop_le_length (L : Log) : ragMTop L ≤ L.length := List.length_filter_le _ _

/-- Step `t` of `L` is a hit at MCHG node `(tree, d)` (`1 ≤ d ≤ H`). -/
def ragIsMchgHitAt (Lprev : Log) (tree d : ℕ) (q : ByteArray) (a : Digest) : Prop :=
  ∃ isInt j, classify q = some (isInt, tree, d, j, bytes tree d) ∧
    trimMchg (bytes tree d) a ∈ ragExposedMchg Lprev tree d j

/-- Top-band `mchgTopBytes` bad event: any step in `L` hits an exposed target at a top-band depth (`C = 1`). -/
def ragBadTop28 (L : Log) : Prop :=
  ∃ t : ℕ, ∃ (ht : t < L.length), ∃ tree d,
    1 ≤ d ∧ bytes tree d = mchgTopBytes ∧ ragIsMchgHitAt (L.take t) tree d L[t].1 L[t].2

theorem ragNot_badTop28_nil : ¬ ragBadTop28 [] := by
  rintro ⟨_, ht, _⟩; simp at ht

theorem ragNot_badTop28_of_append {L suffix : Log} (h : ¬ ragBadTop28 (L ++ suffix)) : ¬ ragBadTop28 L := by
  rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
  apply h
  refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
  rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]

theorem ragBadTop28_snoc_iff {L : Log} {q : ByteArray} {a : Digest} :
    ragBadTop28 (L ++ [(q, a)]) ↔
      ragBadTop28 L ∨ ∃ tree d, 1 ≤ d ∧ bytes tree d = mchgTopBytes ∧ ragIsMchgHitAt L tree d q a := by
  constructor
  · rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
    have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
    by_cases hlt : t < L.length
    · left
      rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt] at hhit
      exact ⟨t, hlt, tree, d, hd1, h28, hhit⟩
    · right
      have htL : t = L.length := by omega
      subst t
      rw [List.take_left, List.getElem_concat_length rfl] at hhit
      exact ⟨tree, d, hd1, h28, hhit⟩
  · rintro (⟨t, ht, tree, d, hd1, h28, hhit⟩ | ⟨tree, d, hd1, h28, hhit⟩)
    · refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
      rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]
    · refine ⟨L.length, by simp, tree, d, hd1, h28, ?_⟩
      rwa [List.take_left, List.getElem_concat_length rfl]

theorem ragCountP_disjoint_add {α : Type} (p q r : α → Bool)
    (hp : ∀ x, p x = true → r x = true)
    (hq : ∀ x, q x = true → r x = true)
    (hdisj : ∀ x, p x = true → q x = false) :
    ∀ l : List α, (l.filter p).length + (l.filter q).length ≤ (l.filter r).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := ragCountP_disjoint_add p q r hp hq hdisj xs
    cases hpx : p x
    · cases hqx : q x
      · simp only [List.filter_cons, hpx, hqx, Bool.false_eq_true, ↓reduceIte]
        cases r x <;> simp <;> omega
      · have hrx := hq x hqx
        simp only [List.filter_cons, hpx, hqx, hrx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    · have hqx := hdisj x hpx
      have hrx := hp x hpx
      simp only [List.filter_cons, hpx, hqx, hrx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

open Classical in
theorem ragCard_exposedMchg_le_mTop {L : Log} {tree d j : ℕ}
    (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree) (h28 : bytes tree d = mchgTopBytes) :
    (ragExposedMchg L tree d j).card ≤ ragMTop L := by
  unfold ragExposedMchg ragMTop
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add ((List.toFinset_card_le _).trans (by rw [List.length_map]))
    ((List.toFinset_card_le _).trans (by rw [List.length_map]))).trans ?_
  refine ragCountP_disjoint_add _ _ _ ?_ ?_ ?_ L
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hb := (classify_bounds hm).2.2.2.1
      unfold ragIsTopMchg; rw [hm, hb, h28]; exact decide_eq_true le_rfl
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      cases isInt
      · simp [hm] at he
      · simp only [hm, decide_eq_true_eq] at he
        obtain ⟨rfl, hd', rfl⟩ := he
        have hb := (classify_bounds hm).2.2.2.1
        have hge : mchgTopBytes ≤ bytes t (d - 1) := parent_top t d ht hd1 hd2 h28
        unfold ragIsTopMchg; rw [hm, hb, hd']; exact decide_eq_true hge
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      cases isInt <;> simp; omega

open Classical in
theorem ragCard_badTop28_snoc {L : Log} {q : ByteArray} (old : ¬ ragBadTop28 L) :
    (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])).card ≤
      match classify q with
      | some (_, _, d, _, bw) => if bw = mchgTopBytes ∧ 1 ≤ d then ragMTop L * 2 ^ (8 * (32 - mchgTopBytes)) else 0
      | none => 0 := by
  cases hm : classify q with
  | none =>
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    rcases ragBadTop28_snoc_iff.mp hbad with h1 | ⟨tree, d, _, _, isInt, j, hmq, _⟩
    · exact old h1
    · rw [hm] at hmq; cases hmq
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    dsimp only
    by_cases hcond : bw = mchgTopBytes ∧ 1 ≤ d
    · rw [ite_eq_left hcond]
      obtain ⟨rfl, hd1⟩ := hcond
      have hb := classify_bounds hm
      have h28 : bytes tree d = mchgTopBytes := hb.2.2.2.1.symm
      have hge23 : 23 ≤ mchgTopBytes := by unfold mchgTopBytes; split_ifs <;> decide
      have hsub : (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])) ⊆
          satisfying fun a : Digest => trimMchg mchgTopBytes a ∈ ragExposedMchg L tree d j := by
        intro a ha
        rw [mem_satisfying]
        rcases ragBadTop28_snoc_iff.mp ((mem_satisfying _ a).mp ha) with h1 | ⟨t', d', _, _, isInt', j', hmq, hmem⟩
        · exact (old h1).elim
        · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
          obtain ⟨rfl, rfl, rfl, rfl, hbw⟩ := hmq
          rwa [h28] at hmem
      calc (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])).card
          ≤ (satisfying fun a : Digest => trimMchg mchgTopBytes a ∈ ragExposedMchg L tree d j).card := Finset.card_le_card hsub
        _ ≤ (ragExposedMchg L tree d j).card * 2 ^ (8 * (32 - mchgTopBytes)) :=
            card_filter_mem_le (trimMchg mchgTopBytes) (ragExposedMchg L tree d j) (2 ^ (8 * (32 - mchgTopBytes)))
              (card_trimMchg_fiber hge23)
        _ ≤ ragMTop L * 2 ^ (8 * (32 - mchgTopBytes)) :=
            Nat.mul_le_mul_right _ (ragCard_exposedMchg_le_mTop hb.1 hd1 hb.2.1 h28)
    · rw [ite_eq_right hcond]
      refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
      rcases ragBadTop28_snoc_iff.mp hbad with h1 | ⟨t', d', hd1', h28', isInt', j', hmq, _⟩
      · exact old h1
      · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
        obtain ⟨_, rfl, rfl, _, hbw⟩ := hmq
        exact hcond ⟨hbw.trans h28', hd1'⟩

end Packed674.Opening76Bank

end ScopePackedRaggedTop

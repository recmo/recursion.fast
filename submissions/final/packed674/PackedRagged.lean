import PackedIndexKeys
import Batteries.Tactic.OpenPrivate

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

-- Classify malformed requests too. The extractor indexes them by length and header.
def height (t : Nat) := if t = 0 then 23 else 22
def bytes (t d : Nat) :=
  if d = 0 then 32 else if t = 0 ∧ height t - d < 3 then 29
  else if height t - d < (if t = 0 then 6 else if t = 1 then 3 else 2) then 30 else 31
def cap (t d : Nat) := mchgCapOfBytes (bytes t d)
def drift (t d : Nat) := mchgDeltaU (bytes t d)

def classify (q : ByteArray) : Option (Bool × Nat × Nat × Nat × Nat) := do
  guard (q.size = 69 ∨ q.size = 261)
  let (_,n) ← mchgHdr5Parts q
  let t := n / 2^29
  let i := n % 2^29
  let d := i.log2
  guard (t < 3 ∧ 1 ≤ i ∧ d ≤ height t ∧ i - 2^d < 2^d)
  return (decide (q.size = 69),t,d,i - 2^d,bytes t d)

theorem classify_bounds {q : ByteArray} {isInt : Bool} {tree d j bw : ℕ}
    (h : classify q = some (isInt, tree, d, j, bw)) :
    tree < 3 ∧ d ≤ height tree ∧ j < 2 ^ d ∧ bw = bytes tree d ∧
      (q.size = 69 ∨ q.size = 261) := by
  simp only [classify,guard,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  split_ifs at h <;> simp_all [Prod.mk.injEq]
  grind

theorem bytes_range {tree d : ℕ} (_ht : tree < 3) (_hd : d ≤ height tree) :
    23 ≤ bytes tree d ∧ bytes tree d ≤ 32 := by
  unfold bytes
  split_ifs <;> decide

theorem parent_top : ∀ tree d, tree < 3 → 1 ≤ d → d ≤ height tree →
    bytes tree d = mchgTopBytes → mchgTopBytes ≤ bytes tree (d - 1) := by
  intro t d ht hd hi eq
  change bytes t d = 31 at eq
  change 31 ≤ bytes t (d-1)
  unfold bytes at *
  split_ifs at * <;> omega

end Packed674.Binding

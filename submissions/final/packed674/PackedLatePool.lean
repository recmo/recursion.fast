import PackedLatePrice
import PackedBEEPDrawSites

namespace Packed674.Late
open RecursionFast Lvm.Bip Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

abbrev Target := Log → Digest → Nat → Option Digest

def indices (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) : Finset Nat :=
  (range L.length).filter fun t =>
    match L[t]? with
    | some (q,a) => test (L.take t) q ∧ activeCount test (L.take t) < n ∧ h a
    | none => false

variable {L : Log} {i n : Nat} {test : Active} {h : Digest → Prop}

theorem mem_indices (hi : i < L.length) :
    i ∈ indices test h n L ↔ test (L.take i) L[i].1 ∧ activeCount test (L.take i) < n ∧ h L[i].2 := by
  simp [indices,hi]

theorem active_mono (test : Active) (L R : Log) :
    activeCount test L ≤ activeCount test (L ++ R) := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R e ih => rw [←List.append_assoc,activeCount_snoc]; omega

theorem active_lt (hi : i < L.length) (ht : test (L.take i) L[i].1) :
    activeCount test (L.take i) < activeCount test L := by
  have hm := active_mono test (L.take i ++ [L[i]]) (L.drop (i+1))
  rw [←List.take_succ_eq_append_getElem hi,List.take_append_drop] at hm
  rw [List.take_succ_eq_append_getElem hi,← Prod.eta (p := L[i]),activeCount_snoc,ite_eq_left ht] at hm
  exact hm

theorem ordinary_mem (cap : L.length ≤ logCap) (hi : i < L.length) (ha : h L[i].2) :
    i ∈ indices always h logCap L := by
  refine (mem_indices hi).mpr ⟨trivial,?_,ha⟩
  apply lt_of_lt_of_le (active_lt hi (show always (L.take i) L[i].1 from trivial))
  exact (card_filter_le _ _).trans ((card_range _).le.trans cap)


def charges (l : Layer) (L : Log) := indices always (paid l) logCap L

def obligation (k : Fin 3) (target : Target) (L : Log) (i j : Nat) : Option Digest :=
  if hj : j < L.length then
    let root := rootAt (drawPast k (history L L[j].1)) k
    target (frozenPrefix L root) root i
  else none

def pool (k : Fin 3) (target : Target) (L : Log) (i : Nat) : Finset Digest :=
  if Bad L then ∅ else
    (charges (tree k) L).biUnion fun j => (obligation k target L i j).toFinset

variable {l : Layer} {k : Fin 3} {target : Target}

theorem charge_bound (safe : ¬Bad L) (l : Layer) :
    (charges l L).card ≤ passing l :=
  le_of_not_gt fun h => safe ⟨l,layer_mem l,h⟩

@[simp] theorem pool_nil (k : Fin 3) (target : Target) (i : Nat) : pool k target [] i = ∅ := by
  simp [pool,charges,indices]

theorem pool_bound (target : Target) (hi : i ∈ band (tree k)) :
    (pool k target L i).card ≤ load (tree k) i.log2 := by
  unfold pool
  split
  next => simp
  next safe =>
    refine card_biUnion_le.trans (le_trans ?_ (charge_bound safe (tree k)))
    have one (j : Nat) : (obligation k target L i j).toFinset.card ≤ 1 := by
      cases obligation k target L i j <;> simp
    simpa using sum_le_sum (s := charges (tree k) L) (fun j _ => one j)

theorem pool_price (target : Target) (hi : i ∈ band (tree k)) :
    (pool k target L i).card * 2^139 ≤ 1893 * 2^(8 * (tree k).width i) :=
  (Nat.mul_le_mul_right _ (pool_bound target hi)).trans (load_price hi)

open Lvm.Bip Multiproof.TruncatedMerkle
open scoped NNReal
theorem pool_rate (target : Target) (hi : i ∈ band (tree k)) :
    ((satisfying fun a => trimMchg ((tree k).width i) a ∈ pool k target L i).card : ℝ≥0) ≤
      (1893 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
  fiber_rate hi _ (pool_bound target hi)

end
end Packed674.Late

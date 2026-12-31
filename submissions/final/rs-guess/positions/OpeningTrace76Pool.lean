import OpeningTrace76Late

-- Generic obligation pool for retroactive short-label requests.
namespace Trial.Entry.Opening.Trace.Late
open Packed674 RecursionFast Lvm.Bip Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

abbrev Target := Log → Nat → Nat → Option Digest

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

-- A target may depend on the current query prefix, the ticket's
-- index and the challenged node. Each such pair posts one digest.
def pool (l : Layer) (target : Target) (L : Log) (i : Nat) : Finset Digest :=
  if Bad L then ∅ else
    (charges l L).biUnion fun j => (target L i j).toFinset

variable {l : Layer} {target : Target}

theorem charge_bound (safe : ¬Bad L) (l : Layer) :
    (charges l L).card ≤ passing l :=
  le_of_not_gt fun h => safe ⟨l,layer_mem l,h⟩

theorem pool_bound (target : Target) (_hi : i ∈ band l) :
    (pool l target L i).card ≤ load l i.log2 := by
  unfold pool
  split
  next => simp
  next safe =>
    refine card_biUnion_le.trans (le_trans ?_ (charge_bound safe l))
    have one (j : Nat) : (target L i j).toFinset.card ≤ 1 := by
      cases target L i j <;> simp
    simpa using sum_le_sum (s := charges l L) (fun j _ => one j)

open Lvm.Bip Multiproof.TruncatedMerkle
open scoped NNReal
theorem posted {j : Nat} {d : Digest} (safe : ¬Bad L) (cap : L.length ≤ logCap)
    (hj : j < L.length) (paidAt : paid l L[j].2)
    (atNode : target L i j = some d) : d ∈ pool l target L i := by
  rw [pool,ite_eq_right safe]
  exact mem_biUnion.mpr ⟨j,ordinary_mem cap hj paidAt,by simp [atNode]⟩

theorem pool_rate (target : Target) (hi : i ∈ band l) :
    ((satisfying fun a => trimMchg (width l i) a ∈ pool l target L i).card : ℝ≥0) ≤
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
  fiber_rate hi _ (pool_bound target hi)

end
end Trial.Entry.Opening.Trace.Late

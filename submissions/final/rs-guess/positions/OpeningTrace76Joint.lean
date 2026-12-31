import OpeningTrace76Later

-- Candidate sets can be supplied by any chart, including the recovered
-- 14/11/9 domains. The seed event covers all candidate pairs at once.
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674 Packed674.BEEP Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

def clash (k : Nat) (C : Finset (Tup E2 4)) : Finset (ProbeVector 4 k) :=
  ((C ×ˢ C).filter fun p => p.1 ≠ p.2).biUnion
    fun p => Fintype.piFinset fun _ => collisionsAt p.1 p.2

theorem unique {k : Nat} {C : Finset (Tup E2 4)} {v : ProbeVector 4 k}
    (clear : v ∉ clash k C) {P Q : Tup E2 4} (hp : P ∈ C) (hq : Q ∈ C)
    (eq : ∀ i, probeValue P (v i) = probeValue Q (v i)) : P = Q := by
  by_contra ne
  exact clear (mem_biUnion.mpr ⟨(P,Q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ne⟩,
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,eq i⟩⟩)

theorem seven_inj : Function.Injective seven := by
  intro d e h
  apply pack_inj 3 7
  refine Prod.ext (funext fun i => Prod.ext ?_ (funext fun j => ?_)) (funext fun i => ?_)
  · simpa only [seven] using congrArg Prod.fst (congrFun h i)
  · simpa only [seven,Fin.cons_succ] using congrFun (congrArg Prod.snd (congrFun h i)) j.succ
  · simpa only [seven,Fin.cons_zero] using congrFun (congrArg Prod.snd (congrFun h i)) 0

def Candidates (d : Nat) (C : Finset (Tup E2 4)) : Prop :=
  C.card ≤ 2^96 ∧ ∀ P ∈ C, DegLE d P

theorem clash_rate {k d : Nat} {C : Finset (Tup E2 4)}
    (z : (Fin (k*5) → E2) → ProbeVector 4 k) (inj : Function.Injective z)
    (h : Candidates d C) (small : d+4 ≤ 2^16) (count : k = 6 ∨ k = 7) :
    density (window z (clash k C)) ≤ 1 / 2^256 := by
  have bound : (window z (clash k C)).card ≤ (clash k C).card :=
    card_le_card_of_injOn _ (fun d hd => (window_mem _ _ _).mp hd) inj.injOn
  have prod : (C ×ˢ C).card ≤ 2^96 * 2^96 := by
    rw [card_product]
    exact Nat.mul_le_mul h.1 h.1
  have card : (clash k C).card ≤ (2^96 * 2^96) * ((2^16) * Fintype.card E2 ^ 4)^k := by
    refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans prod))
    intro p hp
    obtain ⟨mem,ne⟩ := mem_filter.mp hp
    obtain ⟨left,right⟩ := mem_product.mp mem
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left ((collision_bound _ _ (h.2 _ left) (h.2 _ right) ne).trans
      (Nat.mul_le_mul_right _ small)) _
  rw [density,Fintype.card_fun,Fintype.card_fin,card_E2,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have estimate := bound.trans card
  rw [card_E2] at estimate
  exact_mod_cast (Nat.mul_le_mul_right (2^256) estimate).trans
    (show _ ≤ (2^128)^(k*5) by rcases count with rfl | rfl <;> decide)

variable {n : Nat} (D : Fin n ↪ E2) (A : Nat) (s : State n 4) (C : Finset (Tup E2 4))

theorem joint_price {d k B price : Nat} {path : ProbePath 3 k}
    (z : (Fin (k*5) → E2) → ProbeVector 4 k) (inj : Function.Injective z)
    (h : Candidates d C) (small : d+4 ≤ 2^16) (count : k = 6 ∨ k = 7)
    (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : lists D d B path s.word (A+1)) (valid : path.valid)
    (spare : mass d B path + 1 / 2^256 ≤ ProbePath.reserve price) :
    (window (packProbes 3 k) (bad D d path s.word (A+1)) ∪ window z (clash k C)).card *
      2^128 ≤ price * (2^128)^(k*5) := by
  let e := window (packProbes 3 k) (bad D d path s.word (A+1)) ∪ window z (clash k C)
  have rate : density e ≤ ProbePath.reserve price := by
    refine (union_density _ _).trans ((add_le_add ?_ (clash_rate z inj h small count)).trans spare)
    exact (density_window _ _ _ (pack_inj 3 k) (pack_card 3 k).symm).trans
      (path_bound D path s.word (A+1) big size valid cap)
  rw [density,ProbePath.reserve,Fintype.card_fun,Fintype.card_fin,card_E2,
    div_le_div_iff₀ (by positivity) (by positivity)] at rate
  exact_mod_cast rate

def First.joint := First.seedLoss D 24837 A s ∪ window seven (clash 7 C)

theorem First.joint_card (big : 24837+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : lists D 24837 (2^80) RecoveredProbes.first s.word (A+1)) (h : Candidates 24837 C) :
    (First.joint D A s C).card * 2^128 ≤ Opening.seedPrice .first * (2^128)^35 := by
  exact joint_price D A s C (k := 7) seven seven_inj h (by decide)
    (by decide) big size cap RecoveredProbes.valid.1 RecoveredProbes.spare.1

namespace Later
def degree : Stage → Nat | .middle => 1555 | .last => 100
def bits : Stage → Nat | .middle => 77 | .last => 76

def joint (l : Stage) := seedLoss l D (degree l) A s ∪ window fullProbes (clash 6 C)

theorem joint_card (l : Stage) (big : degree l + 3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : lists D (degree l) (2^bits l) (path l) s.word (A+1)) (h : Candidates (degree l) C) :
    (joint D A s C l).card * 2^128 ≤ Opening.seedPrice (layer l) * (2^128)^30 := by
  have spare : mass (degree l) (2^bits l) (path l) + 1 / 2^256 ≤
      ProbePath.reserve (Opening.seedPrice (layer l)) := by
    cases l
    · exact RecoveredProbes.spare.2.1
    · exact RecoveredProbes.spare.2.2
  have valid : (path l).valid := by
    cases l
    · exact RecoveredProbes.valid.2.1
    · exact RecoveredProbes.valid.2.2
  exact joint_price D A s C (k := 6) fullProbes full_inj h (by cases l <;> decide)
    (by decide) big size cap valid spare

end Later
end
end Trial.Entry.Opening.Trace

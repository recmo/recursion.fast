import ExtractOpening76Hidden

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open Table Layer
open Machine (tree row_agreement_bound)
open Packed674.Machine
open LatePoint (Coordinate)
open PackedTable (overlay overlay_apply)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open Auth (matchedSites)
open Route (index)
attribute [local irreducible] keys projected coordinates Table.complete
abbrev Raw := Assignment keys

theorem hidden_point (l : Layer) (L : Log) (u : Raw) (i : Fin (sites l))
    (miss : (l.point i.val).runLog L = none) :
    points (Table.complete L u) l i = points u l i := by
  cases l
  · exact hidden_coordinate 0 L u i miss
  · exact hidden_coordinate 1 L u i miss
  · exact hidden_coordinate 2 L u i miss

theorem hidden_lift (l : Layer) (S : Fin (sites l) → Finset Coordinate) (b : Nat)
    (hs : ∀ i, (S i).card ≤ 2^16) (A : Finset (Fin (sites l) → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card)
    (B : Finset Raw) (h : ∀ u ∈ B, (fun i => (points u l i).toFin) ∈ A) :
    B.card * 2^(24*b) ≤ Fintype.card Raw := by
  cases l
  · exact HiddenCount76.lift 0 B A _ (HiddenCount76.tail 0 S b hs A ha) h
  · exact HiddenCount76.lift 1 B A _ (HiddenCount76.tail 1 S b hs A ha) h
  · exact HiddenCount76.lift 2 B A _ (HiddenCount76.tail 2 S b hs A ha) h

theorem exchange_here (k : Layer) (L : Log) (u v : Raw) :
    points (Table.complete L (HiddenCount76.exchange (index k) u v)) k = points (Table.complete L v) k := by
  cases k
  · exact HiddenCount76.here 0 L u v
  · exact HiddenCount76.here 1 L u v
  · exact HiddenCount76.here 2 L u v

theorem exchange_other (k : Layer) (L : Log) (u v : Raw) (l : Layer) (ne : l ≠ k) :
    points (Table.complete L (HiddenCount76.exchange (index k) u v)) l = points (Table.complete L u) l := by
  have neq : index l ≠ index k := by cases l <;> cases k <;> simp_all [index]
  cases l
  · exact HiddenCount76.elsewhere (index k) L u v 0 neq
  · exact HiddenCount76.elsewhere (index k) L u v 1 neq
  · exact HiddenCount76.elsewhere (index k) L u v 2 neq

def hiddenBad (k : Layer) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) : Finset (Assignment keys) :=
  univ.filter fun u => Future.slack k <
    ((matchedSites k pre root (points (Table.complete L u) k) cs P).filter fun j =>
      (k.point j.val).runLog L = none).card

theorem hidden_tail (k : Layer) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) (hc : cs.size = 4) (hd : P.natDegree ≤ Route.degree k)
    (hn : 4 < P.natDegree) :
    (hiddenBad k pre root cs P L).card * 2^(24*(Future.slack k+1)) ≤
      Fintype.card (Assignment keys) := by
  let row (i : Fin (sites k)) := (Auth.prefixRow k pre root i.val).getD .empty
  let S (i : Fin (sites k)) := univ.filter fun z : Coordinate =>
    RowFold.result (BitVec.ofFin z) cs (row i) = P.eval (embed (BitVec.ofFin z))
  let b := Future.slack k+1
  let A := univ.filter fun x : Fin (sites k) → Coordinate => b ≤ (univ.filter fun i => x i ∈ S i).card
  have hs : ∀ i, (S i).card ≤ 2^16 := fun i =>
    (row_agreement_bound cs hc P hn (row i)).trans (hd.trans (by cases k <;> decide))
  refine hidden_lift k S b hs A (fun _ hx => (mem_filter.mp hx).2) _ ?_
  intro u hu
  unfold hiddenBad at hu
  refine mem_filter.mpr ⟨mem_univ _,(Nat.succ_le_of_lt (mem_filter.mp hu).2).trans ?_⟩
  apply card_le_card
  intro i hi
  obtain ⟨site,miss⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hit⟩ := (mem_filter.mp site).2
  rw [hidden_point k L u i miss] at hit
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [row,hv,Option.getD_some] using hit



def hiddenAdaptiveBad (k : Layer) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Raw → E2[X]) (L : Log) : Finset Raw :=
  univ.filter fun u => 4 < (P u).natDegree ∧ (P u).natDegree ≤ Route.degree k ∧
    u ∈ hiddenBad k pre root cs (P u) L

theorem hidden_adaptive_tail (k : Layer) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Raw → E2[X]) (L : Log) (hc : cs.size = 4)
    (stable : ∀ u v, (∀ l : Layer, l ≠ k →
        points (Table.complete L u) l = points (Table.complete L v) l) → P u = P v) :
    (hiddenAdaptiveBad k pre root cs P L).card * 2^(24*(Future.slack k+1)) ≤
      Fintype.card Raw := by
  let B (u : Raw) := if 4 < (P u).natDegree ∧ (P u).natDegree ≤ Route.degree k
    then hiddenBad k pre root cs (P u) L else ∅
  refine Columns14.JointDomain.TrialHiddenCount.conditional (HiddenCount76.exchange (index k)) (HiddenCount76.twice (index k)) _ B _ ?_ ?_
  · intro u
    unfold B
    split
    next h => exact hidden_tail k pre root cs _ L hc h.2 h.1
    next => simp
  · intro u hu v
    unfold hiddenAdaptiveBad at hu
    obtain ⟨lo,hi,bad⟩ := (mem_filter.mp hu).2
    have e := stable (HiddenCount76.exchange (index k) u v) u (exchange_other k L u v)
    unfold B
    rw [e,ite_eq_left ⟨lo,hi⟩,hiddenBad,mem_filter,exchange_here]
    exact ⟨mem_univ _,(mem_filter.mp bad).2⟩

def HiddenOK (k : Layer) (pre L : Log) (root : Digest) (u : Assignment keys)
    (b : Pairs) (P : E2[X]) :=
  ((matchedSites k pre root (points u k) b P).filter fun j =>
    (k.point j.val).runLog L = none).card ≤ Future.slack k

theorem layer_hidden_count (k : Layer) (pre L : Log) (root : Digest)
    (b : Pairs) (P : Raw → E2[X]) (hc : b.size = 4)
    (deg : ∀ u, 4 < (P u).natDegree ∧ (P u).natDegree ≤ Route.degree k)
    (stable : ∀ u v, (∀ l : Layer, l ≠ k →
        points (Table.complete L u) l = points (Table.complete L v) l) → P u = P v) :
    (univ.filter fun u : Raw => ¬HiddenOK k pre L root (Table.complete L u) b (P u)).card *
      2^528 ≤ Fintype.card Raw := by
  refine le_trans ?_ (hidden_adaptive_tail k pre root b P L hc stable)
  apply Nat.mul_le_mul
  · apply card_le_card
    intro u hu
    unfold hiddenAdaptiveBad hiddenBad
    exact mem_filter.mpr ⟨mem_univ _,(deg u).1,(deg u).2,
      mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp hu).2⟩⟩
  · exact Nat.pow_le_pow_right (by decide) (by cases k <;> decide)
set_option exponentiation.threshold 600 in
theorem three_loss (X Y Z W : Assignment keys → Prop)
    (x : (univ.filter fun u => ¬ X u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (y : (univ.filter fun u => ¬ Y u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (z : (univ.filter fun u => ¬ Z u).card * 2^528 ≤ Fintype.card (Assignment keys))
    (all : ∀ u, X u → Y u → Z u → W u) :
    (↑(univ.filter fun u => ¬W u).card : ℝ≥0) / Fintype.card (Assignment keys) ≤ 3 / 2^528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast Machine.Packet.three_failures X Y Z W _ x y z all


structure Visibility (L : Log) (k : Layer) where
  pre : Log
  root : Digest
  pairs : Pairs
  poly : Assignment keys → E2[X]
  count : pairs.size = 4
  degree : ∀ u, 4 < (poly u).natDegree ∧ (poly u).natDegree ≤ Route.degree k
  stable : ∀ u v, (∀ l : Layer, l ≠ k → points (Table.complete L u) l =
    points (Table.complete L v) l) → poly u = poly v

def Visibility.visible {L : Log} {k : Layer} (a : Visibility L k) (u : Assignment keys) :=
  HiddenOK k a.pre L a.root (Table.complete L u) a.pairs (a.poly u)


theorem Many.visible {e : Events} {L : Log} (h : Many e L) (a : ∀ l, Visibility L l) :
    ∃ u : Raw, Live e L (Table.complete L u) ∧ ∀ l, (a l).visible u := by
  apply h
  have loss (k : Layer) :
      (univ.filter fun u => ¬(a k).visible u).card * 2^528 ≤ Fintype.card (Assignment keys) :=
    layer_hidden_count k _ _ _ _ _ (a k).count (a k).degree (a k).stable
  exact three_loss _ _ _ _ (loss .first) (loss .middle) (loss .last)
    (fun u x y z k => by cases k; exact x; exact y; exact z)

end
end Packed674.Opening76Domain

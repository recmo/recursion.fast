import PackedHiddenAdaptive
import PackedPaidTask
import PackedHighDegree
import PackedBEEPPureCascade

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table Layer BEEP
open HiddenCount (Domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
attribute [local irreducible] keys Table.complete coordinates sites

variable {a : Packet} {L : Log} {π : Proof}

set_option exponentiation.threshold 600 in
theorem layer_hidden_count (k : Fin 3) (pre L : Log) (root : Digest)
    (b : BEEP.Block) (P : Domain → E2[X]) (hc : b.challenges.size = 4)
    (deg : ∀ u, 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k)
    (stable : ∀ u v, (∀ l : Fin 3, l ≠ k →
        coordinates (Table.complete L u) l = coordinates (Table.complete L v) l) → P u = P v) :
    (univ.filter fun u : Domain => ¬HiddenOK k pre L root (Table.complete L u) b (P u)).card *
      2^528 ≤ Fintype.card Domain := by
  refine le_trans ?_ (hidden_adaptive_tail k pre root b.challenges P L hc stable)
  apply Nat.mul_le_mul
  · apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,(deg u).1,(deg u).2,
      mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp hu).2⟩⟩
  · exact Nat.pow_le_pow_right (by decide) (by fin_cases k <;> decide)

theorem Roots.message_eq (e : Roots a L) (k : Fin 3) (b : BEEP.Block) {u v : Domain}
    (h : coordinates u k = coordinates v k) :
    (e.inputs u).message k b = (e.inputs v).message k b := by
  simp only [Inputs.message,Roots.inputs,h]

theorem last_hidden_count (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (univ.filter fun u : Domain => ¬HiddenOK 2 (e.pre 2) L a.exec.b.1.1 (Table.complete L u)
      a.exec.last (terminalPoly a.exec.poly)).card * 2^528 ≤ Fintype.card Domain := by
  apply layer_hidden_count 2 _ _ _ _ (fun _ => terminalPoly a.exec.poly) h.hist.cs₂.1 _ (by intros; rfl)
  intro _
  rw [← polynomial_last (fun _ => 0) a.exec.poly]
  exact ⟨h.layout.high₂.degree guard _,packed_degree _ _ _⟩

theorem middle_hidden_count (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (univ.filter fun u : Domain => ¬HiddenOK 1 (e.pre 1) L a.exec.a.1.1 (Table.complete L u)
      a.exec.middle.block (a.exec.middle.result 1 2
        ((e.inputs (Table.complete L u)).message 2 a.exec.last))).card * 2^528 ≤ Fintype.card Domain := by
  refine layer_hidden_count 1 _ _ _ _ (fun u => a.exec.middle.result 1 2
    ((e.inputs (Table.complete L u)).message 2 a.exec.last)) h.hist.cs₁.1 ?_ ?_
  · intro _
    exact ⟨h.layout.high₁.degree guard _,packed_degree _ _ _⟩
  · intro u v stable
    rw [e.message_eq 2 _ (stable 2 (by decide))]

theorem first_hidden_count (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (univ.filter fun u : Domain => ¬HiddenOK 0 (e.pre 0) L a.initial.1 (Table.complete L u)
      a.exec.first.block (a.exec.first.result 0 1
        ((e.inputs (Table.complete L u)).message 1 a.exec.middle.block))).card * 2^528 ≤ Fintype.card Domain := by
  refine layer_hidden_count 0 _ _ _ _ (fun u => a.exec.first.result 0 1
    ((e.inputs (Table.complete L u)).message 1 a.exec.middle.block)) h.hist.cs₀.1 ?_ ?_
  · intro _
    exact ⟨h.layout.high₀.degree guard _,packed_degree _ _ _⟩
  · intro u v stable
    rw [e.message_eq 1 _ (stable 1 (by decide))]

end
end Packed674.Machine.Packet

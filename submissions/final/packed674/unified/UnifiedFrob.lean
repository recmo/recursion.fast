import UnifiedPhysical
import UnifiedPlanes
import Lvm6VBRing

namespace Packed674.Unified.Terminal.Batch
open Lvm6 Placement
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Lvm Lvm.E2V Finset Polynomial
open Lvm6.Ring Lvm6.Tower32
open scoped ENNReal


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

structure Evaluation where
  ry : List E2
  wEval : E2

def target (top : Bool) (c : KClaim E2) :=
  c.value - spongeValue top c (fun _ => 0)

def actual (top : Bool) (c : KClaim E2) (q : Stack) :=
  spongeValue top c q - spongeValue top c (fun _ => 0)

theorem weight_sum (top : Bool) (claim : KClaim E2) (hs : KBB.ClaimShapeB 12 claim)
    (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low) :
    (∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2^21), physicalWeight top claim k (boolPt 21 i) * ofK2 (q i))) =
      actual top claim q :=
  eq_sub_iff_add_eq.mpr (physical_sum top claim hs q low)

noncomputable def frobBundleOf (sp : KClaim E2 × KClaim E2) (o : Evaluation) (μ : E2) (ts : List E2) : FrobBundle32 :=
  let tK : Fin 32 → E2 := fun k ↦
    if k.1 = 0 then
      target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval + ∑ j : Fin 31, frobE2 (j.1 + 1) (ts.getD j.1 0)
    else
      ts.getD (k.1 - 1) 0
  ⟨fun k ↦ (fun pt ↦
    physicalWeight false sp.1 k pt + invFrobE2 k.1 μ * physicalWeight true sp.2 k pt +
      invFrobE2 k.1 (μ * μ) * planeWeight (2^21) o.ry k pt, tK k)⟩

/-- **Merged Direct-Frobenius end phase (`subTB.bus = [.G 2, .E 31]`)**:
draws `μ` (`G(2)`), reads 31 conjugate evaluations `t_1..t_31` (`E(31)`), returns `frobBundleOf sp o μ ts`. -/
noncomputable def frobEndB (sp : KClaim E2 × KClaim E2) (o : Evaluation) : VerifierProgram FrobBundle32 :=
  e2Sample 2 >>= fun μ ↦
  e2Reads 31 >>= fun ts ↦
  pure (frobBundleOf sp o μ ts)
theorem frobBundleOf_ma (sp : KClaim E2 × KClaim E2) (o : Evaluation) (μ : E2) (ts : List E2) :
    (frobBundleOf sp o μ ts).Multiaffine 21 := by
  intro k
  refine (multiaffine_iff_mle 21 _).mp (IsMA.multiaffine ?_)
  exact ((physical_ma false sp.1 k).add ((physical_ma true sp.2 k).smul _)).add
    ((plane_ma (2^21) o.ry k).smul _)

private theorem frobEndB_ma_n (sp : KClaim E2 × KClaim E2) (o : Evaluation) (n : ℕ) :
    RetAll (fun fb : FrobBundle32 ↦ fb.Multiaffine 21)
      (e2Sample 2 >>= fun μ ↦ e2Reads n >>= fun ts ↦ pure (frobBundleOf sp o μ ts)) :=
  RetAll.bind (RetAll.of_forall (fun μ ↦
    RetAll.bind (RetAll.of_forall (fun ts ↦ frobBundleOf_ma sp o μ ts) (e2Reads n))) (e2Sample 2))

theorem frobEndB_ma (sp : KClaim E2 × KClaim E2) (o : Evaluation) :
    RetAll (fun fb : FrobBundle32 ↦ fb.Multiaffine 21) (frobEndB sp o) :=
  frobEndB_ma_n sp o 31

private theorem e2_add_self (a : E2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- Summing Frobenius conjugates of `frobBundleOf` recovers
`spBotTrue + μ * spTopTrue + (μ * μ) * wTrue = target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval`. -/
theorem frobBundleOf_holds_imp (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : Evaluation) (μ : E2) (ts : List E2)
    (q32 : Stack) (hlow : ∀ idx < 2 ^ 21, q32 idx ∈ Lvm6.Subfield32.low)
    (hfb : (frobBundleOf sp o μ ts).Holds 21 q32) :
    actual false sp.1 q32 +
      μ * actual true sp.2 q32 +
      (μ * μ) * atPoint (2^21) o.ry (bits q32) =
      target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval := by
  have hsumK : ∀ k : Fin 32,
      frobE2 k.1 (∑ idx : Fin (2 ^ 21), physicalWeight false sp.1 k (boolPt 21 idx) * ofK2 (q32 idx)) +
      μ * frobE2 k.1 (∑ idx : Fin (2 ^ 21), physicalWeight true sp.2 k (boolPt 21 idx) * ofK2 (q32 idx)) +
      (μ * μ) * frobE2 k.1 (∑ idx : Fin (2 ^ 21), planeWeight (2^21) o.ry k (boolPt 21 idx) * ofK2 (q32 idx)) =
      frobE2 k.1 ((frobBundleOf sp o μ ts).claims k).2 := by
    intro k
    have hk := hfb k
    unfold StackClaim6.Holds frobBundleOf at hk
    dsimp only at hk
    have hsplit : ∑ idx : Fin (2 ^ 21),
        (physicalWeight false sp.1 k (boolPt 21 idx) + invFrobE2 k.1 μ * physicalWeight true sp.2 k (boolPt 21 idx) +
          invFrobE2 k.1 (μ * μ) * planeWeight (2^21) o.ry k (boolPt 21 idx)) *
          algebraMap K E2 (q32 idx) =
        (∑ idx : Fin (2 ^ 21), physicalWeight false sp.1 k (boolPt 21 idx) * ofK2 (q32 idx)) +
        invFrobE2 k.1 μ * (∑ idx : Fin (2 ^ 21), physicalWeight true sp.2 k (boolPt 21 idx) * ofK2 (q32 idx)) +
        invFrobE2 k.1 (μ * μ) * (∑ idx : Fin (2 ^ 21), planeWeight (2^21) o.ry k (boolPt 21 idx) * ofK2 (q32 idx)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ by unfold ofK2; ring
    rw [hsplit] at hk
    have hfk := congrArg (frobE2 k.1) hk
    rw [frobE2_add, frobE2_add, frobE2_mul, frobE2_mul, frobE2_invFrobE2, frobE2_invFrobE2] at hfk
    exact hfk
  have htot := Finset.sum_congr (s₁ := (univ : Finset (Fin 32))) rfl fun k _ ↦ hsumK k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    weight_sum false sp.1 hsp.1 q32 hlow,
    weight_sum true sp.2 hsp.2 q32 hlow,
    plane_sum q32 hlow (2^21) o.ry] at htot
  have hrhs : ∑ k : Fin 32, frobE2 k.1 ((frobBundleOf sp o μ ts).claims k).2 =
      target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval := by
    rw [Fin.sum_univ_succ]
    simp only [frobBundleOf, Fin.val_zero, ↓reduceIte, Fin.val_succ,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have h0 : ∀ x : E2, frobE2 0 x = x := fun x ↦ by simp [frobE2]
    rw [h0, add_assoc, e2_add_self, add_zero]
  rw [hrhs] at htot
  exact htot

section FrobSpecB

variable {β : Type} [Finite β] {C : List Ev → Set β}

omit [Finite β] in
private theorem frobMu_escape (sp : KClaim E2 × KClaim E2) (o : Evaluation) (stk : β → Stack) (R : β → Prop)
    (q : β) (hq : ¬ ((actual false sp.1 (stk q) = target false sp.1 ∧
      actual true sp.2 (stk q) = target true sp.2 ∧
      atPoint (2^21) o.ry (bits (stk q)) = o.wEval) ∧ R q)) :
    avgE (fun c ↦ indE (powOK 2 c ∧
      (actual false sp.1 (stk q) +
        e2OfE c * actual true sp.2 (stk q) +
        (e2OfE c * e2OfE c) * atPoint (2^21) o.ry (bits (stk q)) =
        target false sp.1 + e2OfE c * target true sp.2 + (e2OfE c * e2OfE c) * o.wEval ∧ R q))) ≤ errG 2 2 := by
  by_cases hR : R q
  · set a0 := actual false sp.1 (stk q)
    set a1 := actual true sp.2 (stk q)
    set a2 := atPoint (2^21) o.ry (bits (stk q))
    have hne : ¬ (a0 = target false sp.1 ∧ a1 = target true sp.2 ∧ a2 = o.wEval) := fun h ↦ hq ⟨h, hR⟩
    let P : E2[X] := Polynomial.C a0 + Polynomial.C a1 * Polynomial.X + Polynomial.C a2 * Polynomial.X ^ 2
    let Q : E2[X] := Polynomial.C (target false sp.1) + Polynomial.C (target true sp.2) * Polynomial.X +
      Polynomial.C o.wEval * Polynomial.X ^ 2
    have hPQ : P ≠ Q := by
      intro heq
      apply hne
      have h0 : P.coeff 0 = Q.coeff 0 := congrArg (fun f : E2[X] ↦ f.coeff 0) heq
      have h1 : P.coeff 1 = Q.coeff 1 := congrArg (fun f : E2[X] ↦ f.coeff 1) heq
      have h2 : P.coeff 2 = Q.coeff 2 := congrArg (fun f : E2[X] ↦ f.coeff 2) heq
      simp only [P, Q, coeff_add, coeff_C_mul, coeff_C, coeff_X_zero, coeff_X_one, coeff_X_pow,
        mul_zero, mul_one, add_zero, zero_add,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
        ite_true, ite_false] at h0 h1 h2
      have hX2 : (Polynomial.X : E2[X]).coeff 2 = 0 := by rw [coeff_X]; simp
      simp only [hX2, mul_zero, zero_add] at h2
      exact ⟨h0, h1, h2⟩
    have hPdeg : P.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_C]; omega
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow])
    have hQdeg : Q.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_C]; omega
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow])
    refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
      (sampleG_escape (g := 2) (by norm_num) hPQ hPdeg hQdeg)
    simp only [P, Q, eval_add, eval_mul, eval_C, eval_X, sq]
    have hEq : a0 + e2OfE c * a1 + (e2OfE c * e2OfE c) * a2 =
        target false sp.1 + e2OfE c * target true sp.2 + (e2OfE c * e2OfE c) * o.wEval := hc.2.1
    rw [mul_comm a1 (e2OfE c), mul_comm (target true sp.2) (e2OfE c),
      mul_comm a2 (e2OfE c * e2OfE c), mul_comm o.wEval (e2OfE c * e2OfE c)]
    exact hEq
  · have hz : ∀ c, indE (powOK 2 c ∧
      (actual false sp.1 (stk q) +
        e2OfE c * actual true sp.2 (stk q) +
        (e2OfE c * e2OfE c) * atPoint (2^21) o.ry (bits (stk q)) =
        target false sp.1 + e2OfE c * target true sp.2 + (e2OfE c * e2OfE c) * o.wEval ∧ R q)) = 0 :=
      fun c ↦ by unfold indE; rw [ite_eq_right fun h ↦ absurd h.2.2 hR]
    simp only [hz, avgE, Finset.sum_const_zero, mul_zero, zero_le]

open Classical in
/-- **Direct-Frobenius end soundness on subsingleton candidates (`L₀ = 1`, `εS`)**:
from doom of `spBotTrue = target false sp.1 ∧ spTopTrue = target true sp.2 ∧ wBitTrue = o.wEval ∧ R`
to doom of `fb.Holds 21 q ∧ R` (`Subfield32.low`-valued candidates). -/
noncomputable def frobEndSpecB (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
    (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : Evaluation)
    (stk : β → Stack) (R : β → Prop)
    (hlow : ∀ q, R q → ∀ idx < 2 ^ 21, stk q idx ∈ Lvm6.Subfield32.low) :
    Spec (frobEndB sp o)
      (Doomed C fun q ↦ (actual false sp.1 (stk q) = target false sp.1 ∧
        actual true sp.2 (stk q) = target true sp.2 ∧
        atPoint (2^21) o.ry (bits (stk q)) = o.wEval) ∧ R q)
      (fun fb h ↦ Doomed C (fun q ↦ fb.Holds 21 (stk q) ∧ R q) h) Lvm.ASM.εS 0 0 :=
  (doomE2SampleSpec (εmax := Lvm.ASM.εS) (T := 0) hst hcard (g := 2)
    (fun q ↦ (actual false sp.1 (stk q) = target false sp.1 ∧
      actual true sp.2 (stk q) = target true sp.2 ∧
      atPoint (2^21) o.ry (bits (stk q)) = o.wEval) ∧ R q)
    (fun μ q ↦ (actual false sp.1 (stk q) +
      μ * actual true sp.2 (stk q) +
      (μ * μ) * atPoint (2^21) o.ry (bits (stk q)) =
      target false sp.1 + μ * target true sp.2 + (μ * μ) * o.wEval) ∧ R q)
    (errG 2 2) (frobMu_escape sp o stk R)
    (by simpa using errG_le_εS (c := 2) (g := 2) (by unfold grpEps epsS; norm_num))).bind' fun μ ↦
  (e2ReadsSpec (εmax := Lvm.ASM.εS) (T := 0) hst _ zero_le 30).bind' fun ts ↦
  (Spec.ret (Post := fun fb h ↦ Doomed C (fun q ↦ fb.Holds 21 (stk q) ∧ R q) h)
    (frobBundleOf sp o μ ts)).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hfb, hR⟩ ↦
      ⟨frobBundleOf_holds_imp sp hsp o μ ts (stk q) (hlow q hR) hfb, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end FrobSpecB

theorem frobEndB_follows (L : List V.Lev) (sp : KClaim E2 × KClaim E2) (o : Evaluation) :
    Follows (frobEndB sp o) (opsOf L P17B.subT.bus) := by
  rw [show P17B.subT.bus = [.G 2] ++ [.E 31] from rfl, opsOf_append]
  exact QK.FollowsQ.follows (Q := fun _ ↦ True)
    ((QK.fq_e2Sample L 2 2).bind fun _ _ ↦ (QK.fq_e2Reads L 31).bind_ret fun _ _ ↦ trivial)

theorem frobEndB_noCommit (sp : KClaim E2 × KClaim E2) (o : Evaluation) :
    Stmt.noCommit (frobEndB sp o) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((frobEndB_follows (levsB P17B) sp o).noCommit fun ht w hm ↦ by
    rw [busOpsB] at hm; simp at hm) hr

end Packed674.Unified.Terminal.Batch

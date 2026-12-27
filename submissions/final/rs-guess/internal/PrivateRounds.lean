import ParentValue

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm Lvm.E2V Lvm.E2T Lvm.ASM Lvm6 Lvm6.V Lvm6.KBB Lvm6.Ring Lvm6.Tower32
open Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
open Packed674.Unified.Terminal.Batch Packed674.Columns14.Internal
open Packed674.Halving Packed674.Compact.Batch
open RecursionFast Finset Polynomial
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def padding (c : KClaim E2) :=
  eqAtF c.point 2501 * ([1,2,3,6,520,1087].foldl (fun v j => v + c.weights.getD j 0) 0)

def payload (c : KClaim E2) (s : Stack) := parentDelta c s - padding c

def incoming (p : HiddenEnd) (μ : E2) :=
  target false p.sp.1 + padding p.sp.1 + μ * target true p.sp.2 + (μ*μ)*p.bits

def observed (p : HiddenEnd) (s : Stack) (μ : E2) :=
  actual false p.sp.1 s + payload p.sp.1 s + μ * actual true p.sp.2 s +
  (μ*μ) * atPoint (2^21) p.ry (bits s)

theorem bottom_correct (c : KClaim E2) (s : Stack)
    (h : actual false c s + payload c s = target false c + padding c) :
    ClaimTrueB (statesOfB (LeanVM.Protocol.KeccakGkr.inState 12 (parentColumn s)) 4) 12 c := by
  unfold ClaimTrueB
  rw [bottom_delta]
  unfold actual payload target at h
  have t := congrArg (· + padding c) h
  simp only [add_assoc,sub_add_cancel,CharTwo.add_self_eq_zero,add_zero] at t
  rw [sub_add_eq_add_sub] at t
  exact (sub_left_inj.mp t).symm

theorem quadratic (a b c d e f : E2) (R : Prop)
    (h : ¬ ((a = d ∧ b = e ∧ c = f) ∧ R)) :
    avgE (fun u => indE (powOK 2 u ∧
        (a + e2OfE u * b + (e2OfE u * e2OfE u) * c =
          d + e2OfE u * e + (e2OfE u * e2OfE u) * f ∧ R))) ≤ errG 2 2 := by
  by_cases r : R
  · let P := fun (x y z : E2) => C x + C y * X + C z * X^2
    have ne : P a b c ≠ P d e f := by
      intro eq
      apply h
      have h0 := congrArg (fun p : E2[X] => p.coeff 0) eq
      have h1 := congrArg (fun p : E2[X] => p.coeff 1) eq
      have h2 := congrArg (fun p : E2[X] => p.coeff 2) eq
      norm_num [P,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at h0 h1 h2
      exact ⟨⟨h0,h1,h2⟩,r⟩
    have deg (x y z : E2) : (P x y z).natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · rw [natDegree_C]; omega
      · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X]; omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow])
    refine (avgE_mono fun u => indE_mono fun hu => ⟨hu.1,?_⟩).trans
      (sampleG_escape (g := 2) (by decide) ne (deg _ _ _) (deg _ _ _))
    simpa only [P,eval_add,eval_mul,eval_C,eval_X,eval_pow,sq,mul_comm b,mul_comm c,
      mul_comm e,mul_comm f] using hu.2.1
  · simp [indE,r,avgE]

def defect (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :=
  Packed674.Columns14.Internal.batch (coeffs p x stmt s) ρ

def muSpec (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :
    Spec (e2Sample 2)
      (fun _ => ¬ (defect p x stmt s ρ = 0 ∧ fixed p s))
      (fun μ _ => ¬ (observed p s μ = incoming p μ ∧ defect p x stmt s ρ = 0))
      Params17BS.εIB_enn 0 0 := by
  let D := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable D := fun _ _ _ => rfl
  have card : ∀ h, (D h).ncard ≤ 1 := fun _ => by simp [D]
  refine (doomE2SampleSpec (εmax := εS) (T := 0) st card (g := 2)
    (fun _ => (actual false p.sp.1 s + payload p.sp.1 s = target false p.sp.1 + padding p.sp.1 ∧
      actual true p.sp.2 s = target true p.sp.2 ∧ atPoint (2^21) p.ry (bits s) = p.bits) ∧
        defect p x stmt s ρ = 0)
    (fun μ _ => observed p s μ = incoming p μ ∧ defect p x stmt s ρ = 0)
    (errG 2 2) (fun _ h => quadratic _ _ _ _ _ _ _ h)
    (errG_le_εS (by unfold grpEps epsS; norm_num))).mono ?_ ?_
      Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    obtain ⟨⟨a,b,c⟩,d⟩ := h
    refine hd ⟨d,⟨bottom_correct _ _ a,?_⟩,c⟩
    unfold ClaimTrueB
    rw [top_same]
    exact (sub_left_inj.mp b).symm
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h

end
end Packed674.Shared.PrivateGrid

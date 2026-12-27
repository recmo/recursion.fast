import PrivateLoops

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Inner4Ary.Ty2 Lvm6.Ring
open Packed674.Columns14.Internal Packed674.Unified.Terminal Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks TwinRuns.paired Packed674.Columns14.Internal.parentTerms

def digestPart (stmt : Digest) (s : Stack) (ρ : E2) (n : Nat) :=
  ∑ i ∈ range n, ρ^(8+i) * (algebraMap K E2 (Placement.Y s 2501 i) -
    algebraMap K E2 (digWordK stmt i).toBF64)

def digestValue (s : Stack) (t : DigestState) :=
  evalTerms s Extra.readLimb t.2.2 - t.1.toE2

theorem digest_step (stmt : Digest) (s : Stack) (ρ : FE2) (t : DigestState) (i : Nat)
    (hi : i < 4) (scale : t.2.1.toE2 = ρ.toE2^(7+i)) :
    digestValue s (digestStep stmt ρ t i) = digestValue s t +
      ρ.toE2^(8+i) * (algebraMap K E2 (Placement.Y s 2501 i) -
        algebraMap K E2 (digWordK stmt i).toBF64) := by
  simp only [digestValue,digestStep,output_push s _ i hi,toE2_add',toE2_mul',FE2.toE2_ofK,scale]
  rw [show 8+i = 7+i+1 by omega,pow_succ,mul_sub]
  abel

theorem digest_fold (stmt : Digest) (s : Stack) (ρ : FE2) (t : DigestState)
    (scale : t.2.1.toE2 = ρ.toE2^7) (n : Nat) (hn : n ≤ 4) :
    let d := (List.range n).foldl (digestStep stmt ρ) t
    d.2.1.toE2 = ρ.toE2^(7+n) ∧ digestValue s d = digestValue s t + digestPart stmt s ρ.toE2 n := by
  induction n with
  | zero => simp [scale,digestPart]
  | succ n ih =>
    obtain ⟨pow,ev⟩ := ih (by omega)
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨?_,?_⟩
    · simp only [digestStep,toE2_mul',pow,Nat.add_succ,pow_succ]
    · rw [digest_step _ _ _ _ n (by omega) pow,ev,add_assoc]
      simp only [digestPart,sum_range_succ]

def groupValue (s : Stack) (t : GroupState) :=
  evalTerms s Extra.readPair t.2.2.1 - t.1.toE2

theorem finish_value (r : Packed674.Compact.Result) (stmt : Digest) (s : Stack)
    (pub : Nat → K) (ρ : FE2) (t : GroupState) (scale : t.2.1.toE2 = ρ.toE2^7) :
    let e := finishGroups r stmt ρ t
    e.linear (stackLimbs s) - e.target.toE2 =
      (∑ k, (r.state.weights k).toE2 * parentTerms s r.sp.1.dec k) +
      (groupValue s t + ρ.toE2*t.2.2.2.2.toE2*(acc (Placement.view s pub)).2) +
      digestPart stmt s ρ.toE2 4 := by
  have h := (digest_fold stmt s ρ (t.1,t.2.1,Packed674.Columns14.Internal.parentTerms r)
    scale 4 le_rfl).2
  simp only [digestValue,parent_eval] at h
  simp only [finishGroups,eval_extra,eval_push,acc_pair s pub,toE2_mul',groupValue]
  rw [add_sub_assoc,h]
  abel

def groupPart (p : HiddenEnd) (x : Hdr) (s : Stack) (ρ : E2) :=
  ∑ i ∈ range 6, ρ^(2+i) *
    (p.groups.getD i 0 - (groupValues p (Placement.view s (publicWords x))).getD i 0)

def endpointPart (p : HiddenEnd) (x : Hdr) (s : Stack) (ρ : E2) :=
  ρ * (p.last - (p.groups.prod * phi x p.point +
    correction p * (acc (Placement.view s (publicWords x))).2))

theorem split_tail (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :
    tailDefect p x stmt s ρ =
      endpointPart p x s ρ + groupPart p x s ρ + digestPart stmt s ρ 4 := by
  unfold tailDefect Packed674.Columns14.Internal.batch
  rw [show 12 = 8+4 by decide,sum_range_add,show 8 = 2+6 by decide,sum_range_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · simp [sum_range_succ,residual,endpointPart]
  · refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [residual]
    simp only [ite_eq_right (show 2+i ≠ 0 by omega),ite_eq_right (show 2+i ≠ 1 by omega),
      ite_eq_left (show 2+i < 8 by omega),Nat.add_sub_cancel_left]
  · refine sum_congr rfl fun i hi => ?_
    simp only [residual,ite_eq_right (show 2+6+i ≠ 0 by omega),ite_eq_right (show 2+6+i ≠ 1 by omega),
      ite_eq_right (show ¬ 2+6+i < 8 by omega),show 2+6+i-8 = i by omega]

def groupResult (l : Link) (ρ : FE2) :=
  blocks.toList.foldl (groupStep l ρ) (groupStart l ρ)

private theorem finish_reduced (x : Hdr) (stmt : Digest) (s : Stack) (r : Output)
    (ρ μ : FE2) (a : Halving.State FE2) (t : GroupState)
    (e : Extra) (he : e = finishGroups (pack r μ a) stmt ρ t)
    (scale : t.2.1.toE2 = ρ.toE2^7)
    (groups : groupValue s t +
      ρ.toE2*t.2.2.2.2.toE2*(acc (Placement.view s (publicWords x))).2 =
      endpointPart (decodeEnd r) x s ρ.toE2 + groupPart (decodeEnd r) x s ρ.toE2) :
    e.linear (Extra.restrict (fun i => algebraMap K E2 (s i))) - e.target.toE2 =
      extraDefect (decodeEnd r) x stmt s ρ.toE2 (Packed674.Compact.Batch.decode a) := by
  subst e
  have h := finish_value (pack r μ a) stmt s (publicWords x) ρ t scale
  rw [groups,add_assoc] at h
  rw [extraDefect,split_tail]
  exact h

theorem reduced_of_groups (x : Hdr) (stmt : Digest) (s : Stack) (r : Output)
    (ρ μ : FE2) (a : Halving.State FE2)
    (scale : (groupResult r.link ρ).2.1.toE2 = ρ.toE2^7)
    (groups : groupValue s (groupResult r.link ρ) +
      ρ.toE2*(groupResult r.link ρ).2.2.2.2.toE2*(acc (Placement.view s (publicWords x))).2 =
      endpointPart (decodeEnd r) x s ρ.toE2 + groupPart (decodeEnd r) x s ρ.toE2) :
    Reduced x stmt s r ρ μ a := by
  unfold Reduced
  exact finish_reduced x stmt s r ρ μ a (groupResult r.link ρ)
    (Packed674.Columns14.Internal.reduce (pack r μ a) stmt r.link ρ)
    (by unfold groupResult; exact reduce_eq (pack r μ a) stmt r.link ρ) scale groups

end
end Packed674.Shared.PrivateGrid

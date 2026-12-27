import PrivateScale

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Inner4Ary.Ty2
open Lvm6.PhB Lvm6.Subfield32.Fast Packed674.Columns14.Internal Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks TwinRuns.paired phiFastPure4 phiFastLeaf4 iBdep
  groupResult liveOk checkedData liveCache liveLay

theorem paired_phi (x : Hdr) (flag : Lvm6.V.flagB = true) (p : List FE2) :
    let q := TwinRuns.paired p.tail
    (q.1 + p.headD 0 * (q.1 + q.2)).toE2 = phi x (p.map FE2.toE2) := by
  unfold Lvm6.V.flagB at flag
  simp only [Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,_⟩,kc₀⟩,kc₁⟩,_⟩,_⟩ := flag
  have hi := instOkB_dep_fast hg kc₀ kc₁ x
  have hs : (p.map FE2.toE2).getD 0 0 = (p.headD 0).toE2 := by
    rw [← toE2_getD]
    cases p <;> rfl
  have ht : p.drop 1 = p.tail := by cases p <;> rfl
  simp only [TwinRuns.paired_eq,phiFastInner4Pair_eq,phi,phiBothE,hs,← List.map_drop,ht,
    hi.phi0 p.tail,hi.phi1 p.tail,Lvm6.Ty.PhiQE,map_tofE2_toE2,toE2_add',toE2_mul']
  ring

theorem fold_product (p : List FE2) (z : FE2) :
    (p.foldl (· * ·) z).toE2 = (p.map FE2.toE2).prod * z.toE2 := by
  induction p generalizing z with
  | nil => simp
  | cons a p ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.prod_cons,toE2_mul']
    ring

theorem start_value (x : Hdr) (flag : Lvm6.V.flagB = true) (r : Output) (s : Stack) (ρ : FE2) :
    groupValue s (groupStart r.link ρ) =
      ρ.toE2 * ((decodeEnd r).last - (decodeEnd r).groups.prod * phi x (decodeEnd r).point) := by
  have h := paired_phi x flag r.link.point
  simp only [groupValue,groupStart,evalTerms,Array.toList_empty,List.map_nil,List.sum_nil,
    LinearMap.zero_apply,toE2_mul',toE2_add',fold_product,decodeEnd,sub_eq_add_neg,CharTwo.neg_eq,zero_add]
  dsimp only at h
  rw [toE2_add',toE2_mul',toE2_add'] at h
  rw [h]

def GroupEquations (x : Hdr) (s : Stack) (r : Output) (ρ : FE2) :=
  let t := groupResult r.link ρ
  t.2.2.2.2.toE2 = correction (decodeEnd r) ∧
  groupValue s t = groupValue s (groupStart r.link ρ) + groupPart (decodeEnd r) x s ρ.toE2

theorem reduced_of_equations (x : Hdr) (flag : Lvm6.V.flagB = true)
    (stmt : Digest) (s : Stack) (r : Output) (ρ μ : FE2) (a : Halving.State FE2)
    (h : GroupEquations x s r ρ) : Reduced x stmt s r ρ μ a := by
  apply reduced_of_groups x stmt s r ρ μ a (scale_seven r.link ρ)
  rw [h.1,h.2,start_value x flag,endpointPart]
  simp only [sub_eq_add_neg,CharTwo.neg_eq]
  ring

theorem opening_holds (x : Hdr) (flag : Lvm6.V.flagB = true) (stmt : Digest) (s : Stack)
    (raw : ByteArray) (out : Packed674.Compact.Result × Extra)
    (groups : ∀ (r : Output) (ρ : FE2), Shape (decodeEnd r) → GroupEquations x s r ρ)
    (ok : (out.2.combined (out.1.claim x)).dec.Holds 21 s) :
    ∀ e, captured stmt raw out e → Shape e.p → e.holds x stmt s :=
  captured_holds x stmt s raw out (fun r ρ μ a shape =>
    reduced_of_equations x flag stmt s r ρ μ a (groups r ρ shape)) ok

end
end Packed674.Shared.PrivateGrid

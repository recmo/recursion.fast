import PackedBEEPFrontDot
import Lvm6PhBSpecTyF

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

theorem typed_mle (a b : Lvm6.Ty.TInst6) (o : PhB.OutB) :
    ∀ c ∈ claimsOnStackB a b o, Ring.Claim.Mle 21 c := by
  intro c hc
  simp only [claimsOnStackB,List.mem_singleton] at hc
  subst c
  apply (multiaffine_iff_mle 21 _).mp
  exact liftTower_multiaffine 20 _
    ((((isMA_regClaimB a b .com _ _ _ 0 20).add (isMA_regClaimB a b .sflat _ _ _ 0 20)).add
      (isMA_regClaimB a b .sigma _ _ _ 0 20) |>.add (isMA_regClaimB a b .ks _ _ _ 0 20)).multiaffine)

def frontClaimOf (x : Hdr) (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2)
    (ts : List FE2) (ds : List Digest) : FClaim :=
  claimOfBHF (frobBundleOfF (sp.sp1,sp.sp2) o μ ts) (tyFfastB x o) (ringOutB1F ds)

theorem frontClaimOf_mle (x : Hdr) (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (reg : regChkB tiPure4 tiLeaf4Copy1 = true) :
    Ring.Claim.Mle 21 (frontClaimOf x sp o μ ts ds).dec := by
  rw [frontClaimOf,claimOfBHF_dec,frobBundleOfF_dec,tyFfastB,claimsBFF_eq _ _ reg,claimsBF_dec]
  exact claimOfBH_mleV 21 _ _ _ (frobBundleOf_ma _ _ _ _) (typed_mle _ _ _)

theorem factored_agrees (x : Hdr) (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2)
    (ts : List FE2) (ds : List Digest) :
    let r := ringOutB1F ds
    DotAgrees (Front.factored sp o μ r.1.1 r.1.2 r.2) (frontClaimOf x sp o μ ts ds) := by
  intro r lo hi vs hlo hhi
  have h := Front.factored_eq sp o μ ts r.1.1 r.1.2 r.2 x lo hi vs.toList hlo hhi
  rw [Array.toArray_toList] at h
  exact h
end
end Packed674.BEEP

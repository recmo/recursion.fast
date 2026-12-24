import PackedBEEPFrontClaim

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
open Lvm.FS Lvm.Replay

open Lvm6.CompactB

-- A proof-only parser for the same fast front that retains the batched
-- stack claim rather than discarding its weight.
def frontWitness (x : Hdr) : VF (FClaim × Dot7) :=
  VF.bind (VBMulti.fSpCaller6MultiBF 12) fun sp =>
  VF.bind (fTypedProgBBDHdr pbPure4 pbLeaf4 onesPure4 onesLeaf4 ksConstPiecesPure4
    ksConstPiecesLeaf4 phiFastInner4Pair phiFastInner4PairG x) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind fSample fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun ds =>
  VF.guard (powHeadT Params17BS.batchT ds) <|
  let r := ringOutB1F ds
  let fb := frobBundleOfF (sp.sp1,sp.sp2) o μ ts
  let cl := claimOfBHF fb (tyFfastB x o) r
  let dot := Front.factored sp o μ r.1.1 r.1.2 r.2
  VF.pure (cl,dot)

def Observes (v : VF (FE2 × Dot7)) (w : VF (FClaim × Dot7)) : Prop :=
  ∀ pi acc rest t dot, v pi acc = some ((t,dot),rest) →
    ∃ cl, w pi acc = some ((cl,dot),rest) ∧ cl.v = t ∧ DotAgrees dot cl ∧ Ring.Claim.Mle 21 cl.dec

theorem Observes.bind {A : Type} {f : VF A} {g : A → VF (FE2 × Dot7)} {k : A → VF (FClaim × Dot7)}
    (h : ∀ a, Observes (g a) (k a)) : Observes (VF.bind f g) (VF.bind f k) := by
  intro pi acc rest t dot run
  obtain ⟨⟨a,mid⟩,read,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨cl,continuation,ok⟩ := h a pi mid rest t dot tail
  exact ⟨cl,Option.bind_eq_some_iff.mpr ⟨(a,mid),read,continuation⟩,ok⟩

theorem Observes.guard {b : Bool} {v : VF (FE2 × Dot7)} {w : VF (FClaim × Dot7)}
    (h : Observes v w) : Observes (VF.guard b v) (VF.guard b w) := by
  cases b
  · intro pi acc rest t dot run; contradiction
  · exact h

theorem witness_observes (x : Hdr) (reg : regChkB tiPure4 tiLeaf4Copy1 = true) :
    Observes (Front.frontClaim x) (frontWitness x) := by
  unfold Front.frontClaim frontWitness
  refine Observes.bind fun sp => Observes.bind fun o => Observes.bind fun μ =>
    Observes.bind fun ts => Observes.guard (Observes.bind fun _ => Observes.bind fun _ =>
    Observes.bind fun ds => Observes.guard ?_)
  intro pi acc rest t dot h
  simp only [VF.pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  exact ⟨frontClaimOf x sp o μ ts ds,rfl,rfl,factored_agrees x sp o μ ts ds,
    frontClaimOf_mle _ _ _ _ _ _ reg⟩

end
end Packed674.BEEP

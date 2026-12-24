import PackedBEEPFrontCapture

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word

def frontProgram (x : Hdr) : VerifierProgram StackClaim6 :=
  let i := iBdep x
  SPB.spongeBodyB >>= fun sp =>
  PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc >>= fun o =>
  ProgB.frobEndB sp o >>= fun fb =>
  ProgB.ringPhaseB P17B fb (tyCdep x o)

def frontFast (x : Hdr) : VF FClaim :=
  let i := iBdep x
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (fTypedProgB i.Ti0 i.Ti1 phiFastPure4 phiFastLeaf4 i.pwA i.pwB
    (i.acc.1.map FE2.ofE2,FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fFrobEndB sp o) fun fb =>
  fRingPhaseB P17B fb (tyFfastB x o)

theorem tw_front (x : Hdr) (flag : Lvm6.V.flagB = true) :
    TwinF FClaim.dec (frontProgram x) (frontFast x) := by
  unfold Lvm6.V.flagB at flag
  simp only [Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,reg⟩,kc₀⟩,kc₁⟩,_⟩,_⟩ := flag
  have hi := instOkB_dep_fast hg kc₀ kc₁ x
  unfold frontProgram frontFast
  dsimp only
  refine tw_bind tw_spongeBodyB fun sp => ?_
  have hT := tw_typedProgB hi.ok0 hi.lay0 hi.kc0 hi.ok1 hi.lay1 hi.kc1 hi.phi0 hi.phi1
    (iBdep x).pwA (iBdep x).pwB ((iBdep x).acc.1.map FE2.ofE2, FE2.ofE2 (iBdep x).acc.2) (iBdep x).acc
    (by rw [map_toE2_ofE2, FE2.toE2_ofE2])
  refine tw_bind hT fun o => tw_bind (tw_frobEndB sp o) fun fb => ?_
  have eq : (tyFfastB x o).map FClaim.dec = tyCdep x (outBD o) := by
    rw [tyFfastB,claimsBFF_eq _ _ reg]
    exact tyFdep_dec x o
  rw [← eq]
  exact tw_ringPhaseB P17B fb (tyFfastB x o)

end
end Packed674.BEEP

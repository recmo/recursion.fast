import PackedBEEPGridSteps

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Subfield32.Snd Lvm6.Tower32
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def frob (i : ProgB.InstB) (s : Stack) (low : IsLowB s)
    (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars) :
    Spec (ProgB.frobEndB sp o)
      (fun _ => (o.ry.length = Lvm.Typed.yVars ∧
        ¬ (checkW s o ∧ checkT i s o ∧ goodS s sp)) ∧ ∀ c ∈ tyOf i o, c.Multiaffine 21)
      (fun fb _ => (¬ (fb.Holds 21 s ∧ checkT i s o)) ∧ fb.Multiaffine 21)
      Params17BS.εIB_enn 0 0 :=
  ((frobEndSpecB (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl)
    (fun _ => by simp) sp hsp o hry (fun _ => s) (fun _ => checkT i s o)
    (fun _ _ => low)).retInv (fun fb => fb.Multiaffine 21) (frobEndB_ma sp o).ret).mono
    (fun _ hp _ _ ⟨⟨h0,h1,hw⟩,ht⟩ => hp.1.2 ⟨hw,ht,h0.symm,h1.symm⟩)
    (fun _ _ hp => ⟨hp.1 () (Set.mem_univ _),hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

def ringStep (i : ProgB.InstB) (s : Stack) (low : IsLowB s)
    (o : PhB.OutB) (ma : ∀ c ∈ tyOf i o, c.Multiaffine 21)
    (fb : FrobBundle32) (ok : fb.Multiaffine 21) :
    Spec (ProgB.ringPhaseB P17B fb (tyOf i o))
      (fun _ => (¬ (fb.Holds 21 s ∧ checkT i s o)) ∧ fb.Multiaffine 21)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (ringSpecBH P17B fb (tyOf i o) (by exact (show 2 ≤ 4 by decide)) ok ma
    (fun _ => {s}) (fun _ => True) (fun _ _ _ => rfl)
    (fun _ _ => ⟨Set.finite_singleton _,by rw [Set.ncard_singleton]; exact (show 1 ≤ 2527 by decide)⟩)).some.mono
    (fun _ hp => ⟨trivial,fun t ht ⟨hb,_⟩ => hp.1 ((show t = s from ht) ▸ hb)⟩)
    (fun _ _ hp hx => hp.2 s (Set.mem_singleton _) ⟨hx,fun j => low _ j.isLt⟩)
    le_rfl le_rfl le_rfl

def gridSpec (x : Hdr) (s : Stack) (low : IsLowB s)
    (hs : PhB.StaticB (iBdep x).Ti0 (iBdep x).Ti1 (iBdep x).acc) :
    Spec (frontProgram x)
      (fun h => hasWord h ∧ ¬ GoodPB (iBdep x) s)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (sponge (iBdep x) s).bind' fun sp =>
  if hsp : KBB.SpongeShapeB 12 sp then
  (typed (iBdep x) hs s sp).bind' fun o =>
  if hty : o.ry.length = Lvm.Typed.yVars ∧ ∀ c ∈ tyOf (iBdep x) o, c.Multiaffine 21 then
  (frob (iBdep x) s low sp hsp o hty.1).bind' fun fb =>
  if hfb : fb.Multiaffine 21 then
    ringStep (iBdep x) s low o hty.2 fb hfb
  else Spec.dead.mono (fun _ hp => hfb hp.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp => hty ⟨hp.1.1,hp.2⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp => hsp hp.1.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.BEEP.Grid

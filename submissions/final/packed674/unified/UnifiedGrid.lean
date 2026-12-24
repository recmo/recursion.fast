import UnifiedTypedPhase
import TerminalStorage

namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm.Typed
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

def matrix (x : Hdr) := PhB.AccOkBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay
    (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn

def good (ly : Lay) (x : Hdr) (s : Stack) :=
  matrix x ∧ Placement.Sponge s ∧ Ty.WiringRelE program ly (words s (publicWords x))

def scalar (x : Hdr) (o : Wire.Result) : StackClaim6 :=
  if o.coeff = 0 then (fun _ => 0, o.value)
  else Batch.scalar (publicWords x) o.eval (o.value / o.coeff)

theorem scalar_ma (x : Hdr) (o : Wire.Result) : (scalar x o).Multiaffine 21 := by
  unfold scalar
  split
  · apply IsMA.multiaffine
    exact isMA_const 0 21
  · exact Batch.scalar_ma _ _ _

theorem scalar_sound (x : Hdr) (o : Wire.Result) (s : Stack)
    (planes : Placement.atPoint (2^21) o.eval.ry (Placement.bits s) = o.eval.wEval)
    (ok : (scalar x o).Holds 21 s) : o.valid (publicWords x) s := by
  unfold scalar at ok
  unfold Wire.Result.valid
  split at ok
  next h =>
    rw [h, zero_mul]
    unfold StackClaim6.Holds at ok
    simpa only [zero_mul, Finset.sum_const_zero] using ok.symm
  next h =>
    have hv := (Placement.typed_iff s (publicWords x) o.eval.ry (o.value / o.coeff)).mp
      (by rw [planes]; exact ok)
    rw [hv, mul_div_cancel₀ _ h]

def front (ly : Lay) (x : Hdr) : VerifierProgram StackClaim6 :=
  SPB.spongeBodyB >>= fun sp =>
  Wire.phase ly >>= fun o =>
  PhB.accProgBoth (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay x.accIn >>= fun _ =>
  Batch.frobEndB sp o.eval >>= fun fb =>
  ProgB.ringPhaseB P17B fb [scalar x o]

def claims (s : Stack) (sp : KClaim E2 × KClaim E2) :=
  KBB.SpongeClaimsB 12 25 (Placement.column s) (Placement.output s) sp

def sponge (ly : Lay) (x : Hdr) (s : Stack) :
    Spec SPB.spongeBodyB (fun _ => ¬ good ly x s)
      (fun sp _ => KBB.SpongeShapeB 12 sp ∧ ¬ (claims s sp ∧
        Ty.WiringRelE program ly (words s (publicWords x)) ∧ matrix x))
      Params17BS.εIB_enn 0 0 :=
  (KBB.spongeSpecMulti 12 25 (by decide) (by decide) (by decide)
    (fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => Placement.column s) (fun _ => Placement.output s)
    (fun _ => Ty.WiringRelE program ly (words s (publicWords x)) ∧ matrix x)).some.mono
    (fun _ hp _ _ ⟨mid,out,t,m⟩ => hp ⟨m,⟨mid,out⟩,t⟩)
    (fun _ _ hp => ⟨hp.1, hp.2 () (Set.mem_univ _)⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

def typed (ly : Lay) (ok : ly.Ok program) (x : Hdr) (s : Stack) (sp : KClaim E2 × KClaim E2) :
    Spec (Wire.phase ly)
      (fun _ => KBB.SpongeShapeB 12 sp ∧ ¬ (claims s sp ∧
        Ty.WiringRelE program ly (words s (publicWords x)) ∧ matrix x))
      (fun o _ => ¬ (o.valid (publicWords x) s ∧ claims s sp ∧ matrix x))
      Params17BS.εIB_enn 0 0 :=
  (Wire.phaseSpec (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl)
    (fun _ => by simp) (fun _ => s) (fun _ => claims s sp ∧ matrix x) ly ok (publicWords x)).mono
    (fun _ hp _ _ ⟨t,c,m⟩ => hp.2 ⟨c,t,m⟩)
    (fun _ _ hp => hp.2 () (Set.mem_univ _))
    Params17BS.eps25_le_εIB le_rfl le_rfl

end
end Packed674.Unified.Terminal.Grid

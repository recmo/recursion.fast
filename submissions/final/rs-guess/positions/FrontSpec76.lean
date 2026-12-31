import End76

namespace Trial.Entry.Capture
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm.FS Lvm.Replay
open Lvm6 Lvm6.V Lvm6.KBB Lvm6.Tower32
open Packed674 Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Packed674.Columns14.Internal Packed674.Shared
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Packed674.Halving Lvm6.Ty Lvm.Typed Lvm.Loop
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 30000
noncomputable section
open LinkFold
open Lvm.ASM
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
variable (z : Idx → E2) (f : ByteArray) (c : Digest)

theorem start_value (o : Output) (mu : E2) :
    startValue (decodeEnd o) mu = Sponge.incoming o.sp.1 o.sp.2 o.wEval.toE2 mu := by
  rw [Sponge.incoming,Sponge.padding_eq]
  rfl

def frontSpec {es : List EntT} {bad : List Ev → Prop}
    (start : Spec (hiddenJoined es) bad (fun p _ => p.ry.length = 21 ∧ ¬ pre z f c p)
      Params17BS.εIB_enn 0 0) :
    Spec (front es) bad (fun e _ => ¬ post z f c e) Params17BS.εIB_enn 0 0 := by
  unfold front
  refine start.bind' fun p => ?_
  by_cases len : p.ry.length = 21
  · rw [← decoded_end p] at len ⊢
    generalize encodeEnd p = o at len ⊢
    have hr : o.ry.length = 21 := by simpa [decodeEnd] using len
    let r := before o
    refine ((mixSpec z f c r hr).mono
      (fun _ h ok => h.2 ⟨o,rfl,hr,ok⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun rho => ?_
    let s := Columns14.Internal.batch (LinkFold.residual z f c r) rho
    refine ((Sponge.muSpec z o.sp.1 o.sp.2 (Sponge.actualBits z o.ry) o.wEval.toE2 (s = 0)).mono
      (fun _ h t => h ⟨t.2.2,t.1,t.2.1⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun mu => ?_
    rw [start_value]
    refine (Sponge.halfSpecAt z o.sp.1 o.sp.2 o.ry o.wEval.toE2 mu s hr).bind' fun a => ?_
    refine (Spec.ret (Post := fun e _ => ¬ post z f c e)
      (⟨decodeEnd o,rho,mu,a⟩ : PrivateGrid.EndClaim)).mono ?_ (fun _ _ h => h) le_rfl le_rfl le_rfl
    intro _ h t
    obtain ⟨x,hx,_,hx'⟩ := t
    have e : x = o := output_inj hx
    subst x
    exact h hx'
  · exact Spec.dead.mono (fun _ h => len h.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Trial.Entry.Capture

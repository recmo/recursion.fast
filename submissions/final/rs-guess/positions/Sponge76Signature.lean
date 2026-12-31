import Sponge76Protocol

namespace Trial.Entry.Capture.Sponge
open Packed674 Packed674.BEEP
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open Lvm6.SPB Lvm6.Tower32 Lvm6.Inner4Ary.Node Lvm6.NodeB
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
noncomputable section

variable (z : Idx → E2)

theorem signature_message (r l : Nat) (hr : r < 449) :
    msgWord z (2038+r) l = unpackStack32 (Bridge.unpack z) (1015868+512*l+r) := by
  have h : ¬ (0 ≤ 2038+r ∧ 2038+r < 0+(if l < 14 then 2038 else 2037 : Nat)) := by
    split <;> omega
  unfold msgWord messageData region
  rw [ite_eq_right h,ite_eq_left (by omega : 2038 ≤ 2038+r ∧ 2038+r < 2038+449),
    ite_eq_right (by omega : ¬ (2037 ≤ 2038+r ∧ 2038+r < 2037+1)),
    ite_eq_right (by omega : ¬ (2487 ≤ 2038+r ∧ 2038+r < 2487+1)),Nat.add_sub_cancel_left,
    zero_add,add_zero,add_zero]

structure SignatureWiring (v : Nat → FK) : Prop where
  x : ∀ r < 449, ∀ l < 17,
    v (sigI4.xs + 17*r+l) = FK.ofBF64 (unpackStack32 (Bridge.unpack z) (1015868+512*l+r))
  y : ∀ r < 449, ∀ l < 4,
    v (sigI4.ys + 4*r+l) = FK.ofBF64 (outWord z l (2038+r))
  md : ∀ l < 4, v (sigI4.md+l) = FK.ofBF64 (outWord z l 2037)

variable {v : Nat → FK}

theorem md_eq (h : SignatureWiring z v) :
    digAt v sigI4.md = stDigest (rowState z 2037) := by
  apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2037)
  simpa only [extendedOut,ite_eq_left (by decide : 2037 < 2560)] using h.md

theorem sig_inputs (s : valid z) (h : SignatureWiring z v) :
    SigKSin sigI4 v := by
  have hx : ∀ a r, r < 449 →
      xorMsg a (laneByte (lanesW v fun l => sigI4.xs + 17*r+l)) =
        xorMsg a (Lvm.KG.msgBytes (msgWord z) (2038 + r)) := by
    intro a r hr
    have e : rateArr (laneByte (lanesW v fun l => sigI4.xs + 17*r+l)) =
        rateArr (Lvm.KG.msgBytes (msgWord z) (2038 + r)) := by
      unfold rateArr
      refine congrArg Array.ofFn (funext fun j => ?_)
      have hj : j.val < 136 := j.2
      simp only [laneByte, lanesW, Lvm.KG.msgBytes, signature_message z r _ hr, h.x r hr (j.val / 8) (by omega)]
      rfl
    simp only [xorMsg, e]
  have dy : ∀ r < 449, digAt v (sigI4.ys + 4*r) = stDigest (rowState z (2038 + r)) := by
    intro r hr
    apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2038 + r)
    simpa only [extendedOut, show 2038 + r < 2560 by omega, ↓reduceIte] using h.y r hr
  have single : ∀ r < 449, ¬ (400 ≤ r ∧ r < 431) →
      OneHash v (fun l => sigI4.xs + 17*r+l) (sigI4.ys + 4*r) := by
    intro r hr hn
    have hw := signature_row z s r hr
    rw [ite_eq_right hn] at hw
    exact ⟨_, by rw [hx _ _ hr]; exact hw, dy r hr⟩
  refine ⟨fun r hr => single r (by omega) (by omega), ?_, fun t ht => ?_,
    single 447 (by decide) (by decide), single 448 (by decide) (by decide)⟩
  · refine ⟨fun u => if u = 0 then zeroSt else rowState z (2038 + (399+u) - 1),
      fun u => rowState z (2038 + (399+u)), rfl, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hw := signature_row z s (399+u) (by omega)
      rw [hx _ _ (by omega)]
      dsimp only
      by_cases h0 : u = 0
      · rw [ite_eq_left h0]
        rwa [ite_eq_right (by omega)] at hw
      · rw [ite_eq_right h0]
        rwa [ite_eq_left (by omega)] at hw
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact congrArg (rowState z) (by omega)
    · exact dy 430 (by decide)
  · rw [show sigI4.yc + 4*(t+1) = sigI4.ys + 4*(431+t) by simp only [sigI4]; omega]
    exact single _ (by omega) (by omega)

theorem signature_inputs (s : valid z) (h : SignatureWiring z v) (tr : Trace)
    (enc : traceStream z = tagTrace :: traceBytes tr) :
    SigKSin sigI4 v ∧ digAt v sigI4.md = traceDigest tr :=
  ⟨sig_inputs z s h,(md_eq z h).trans (trace_digest z s tr enc)⟩

end
end Trial.Entry.Capture.Sponge

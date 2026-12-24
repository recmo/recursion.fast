import JointCircuit
namespace Packed674.JointInner.Circuit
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

/-- Only one statement is hashed. Alias the unused second output. -/
def source (leaf : Bool) (r : Nat) := if leaf && decide (447 ≤ r) then r + 1 else min r 447

def xIndex (r : Nat) := if r < 448 then 60 + r else 1019 + (r-448)

structure SignatureCells (leaf : Bool) (q : Stack) (v : Nat → FK) : Prop where
  x : ∀ r < 449, ∀ l < 17,
    v (sigI4.xs + 17*r+l) = FK.ofBF64 (xOfB q (xIndex (source leaf r)) l)
  y : ∀ r < 449, ∀ l < 4,
    v (sigI4.ys + 4*r+l) = FK.ofBF64 (yOfB q l (2752 + source leaf r))
  md : ∀ l < 4, v (sigI4.md+l) = FK.ofBF64 (yOfB q l 2751)

variable {leaf : Bool} {q : Stack} {v : Nat → FK}

theorem md_eq (h : SignatureCells leaf q v) :
    digAt v sigI4.md = stDigest (st q 2751) := by
  apply Lvm6.QK.W.digAt_of_cells6 (Yt := Y q) (i := 2751)
  exact h.md

theorem sig_inputs (s : Sponge q) (h : SignatureCells leaf q v) :
    SigKSin sigI4 v := by
  have hx : ∀ a r, r < 449 →
      xorMsg a (laneByte (lanesW v fun l => sigI4.xs + 17*r+l)) =
        xorMsg a (Lvm.KG.msgBytes (msg q) (2752 + source leaf r)) := by
    intro a r hr
    have e : rateArr (laneByte (lanesW v fun l => sigI4.xs + 17*r+l)) =
        rateArr (Lvm.KG.msgBytes (msg q) (2752 + source leaf r)) := by
      unfold rateArr
      refine congrArg Array.ofFn (funext fun j => ?_)
      have hj : j.val < 136 := j.2
      have ht : 2752 + source leaf r < 3202 := by unfold source; split <;> omega
      simp only [laneByte, lanesW, Lvm.KG.msgBytes, h.x r hr (j.val / 8) (by omega),
        msg, show ¬ (2752 + source leaf r < 2752) by omega, ht, ↓reduceIte, Nat.add_sub_cancel_left]
      by_cases hl : source leaf r < 448
      · rw [ite_eq_left (by omega), xIndex, ite_eq_left hl]; rfl
      · rw [ite_eq_right (by omega), xIndex, ite_eq_right hl, show 2752 + source leaf r - 3200 = source leaf r - 448 by omega]; rfl
    simp only [xorMsg, e]
  have dy : ∀ r < 449, digAt v (sigI4.ys + 4*r) = stDigest (st q (2752 + source leaf r)) := by
    intro r hr
    apply Lvm6.QK.W.digAt_of_cells6 (Yt := Y q) (i := 2752 + source leaf r)
    have ht : 2752 + source leaf r < 3202 := by unfold source; split <;> omega
    simpa only [Y, show 2752 + source leaf r < 3328 by omega, ↓reduceIte] using h.y r hr
  have single : ∀ r < 449, ¬ (400 ≤ r ∧ r < 431) →
      OneHash v (fun l => sigI4.xs + 17*r+l) (sigI4.ys + 4*r) := by
    intro r hr hn
    have hw := sig_row s (source leaf r) (by unfold source; split <;> omega)
    have hn' : ¬ (400 ≤ source leaf r ∧ source leaf r < 431) := by
      simp only [source, Bool.and_eq_true, decide_eq_true_eq]
      split <;> omega
    rw [ite_eq_right hn'] at hw
    exact ⟨_, by rw [hx _ _ hr]; exact hw, dy r hr⟩
  refine ⟨fun r hr => single r (by omega) (by omega), ?_, fun t ht => ?_,
    single 447 (by decide) (by decide), single 448 (by decide) (by decide)⟩
  · refine ⟨fun u => if u = 0 then zeroSt else st q (2752 + (399+u) - 1),
      fun u => st q (2752 + (399+u)), rfl, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hw := sig_row s (399+u) (by omega)
      rw [hx _ _ (by omega), show source leaf (399+u) = 399+u by simp only [source, Bool.and_eq_true, decide_eq_true_eq]; split <;> omega]
      dsimp only
      by_cases h0 : u = 0
      · rw [ite_eq_left h0]
        rwa [ite_eq_right (by omega)] at hw
      · rw [ite_eq_right h0]
        rwa [ite_eq_left (by omega)] at hw
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact congrArg (st q) (by omega)
    · have h430 := dy 430 (by decide)
      rw [show source leaf 430 = 430 by cases leaf <;> decide] at h430
      exact h430
  · rw [show sigI4.yc + 4*(t+1) = sigI4.ys + 4*(431+t) by simp only [sigI4]; omega]
    exact single _ (by omega) (by omega)

/-- Concrete constraints at the signature instruction pointer. -/
structure SignatureGates (c : Ctx) (M : Mem) (p : Ptr) (sb : Nat) : Prop where
  run : Ok c M (qsigPure4 sigI4 sb) p
  on : M.k sigI4.flag = 1
  bits : ∀ S ∈ sigSpecsW sigI4 (qsigPure4 sigI4 sb p).1 (fun _ => noPl), ∀ x < S.n,
      ∃ wv : FK, (S.rd = true → M.k (S.wc x) = wv) ∧
        ∀ i < S.outs.length, (S.out i).Valid → M.k (S.oc i x) = ⟨(S.out i).word wv.val⟩
  hdr : ∀ x < 8, ∃ wv : FK, M.k ((s8Pure4Hdr sigI4 noPl).wc x) = wv ∧
      M.k ((s8Pure4Hdr sigI4 noPl).oc 0 x) = ⟨(BOut.shl 8).word wv.val⟩ ∧
      M.k ((s8Pure4Hdr sigI4 noPl).oc 1 x) = ⟨(BOut.shr 56).word wv.val⟩

theorem authenticated {c : Ctx} {M : Mem} {p : Ptr} {sb : Nat}
    (s : Sponge q) (h : SignatureCells leaf q M.k) (g : SignatureGates c M p sb) :
    SigOk (digAt M.k sigI4.vk) (stDigest (st q 2751)) (sigAt' M.k sigI4.sg) = true ∧
    digAt M.k sigI4.cL = nodeStmt (digAt M.k (sigI4.hd + 5)) (digAt M.k (sigI4.hd + 14)) := by
  have hs := qsigPure4_full_sound rfl g.run g.on (sig_inputs s h) rfl g.bits g.hdr pow_inj1024
  rw [← md_eq h]
  exact ⟨hs.1, hs.2.1⟩

end Packed674.JointInner.Circuit

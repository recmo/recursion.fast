import PrivateWords
import EndpointBatch

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters RecursionFast Lvm Lvm.E2V Lvm.E2T Lvm.QSig Lvm.KSponge Lvm6 Lvm6.Inner4Ary.Ty2
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Packed674.Unified.Terminal Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
open Lvm.Typed Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] blocks leftBlocks rightBlocks phi digWordK

def groupValues (p : HiddenEnd) (z : Nat → K) :=
  values z leftBlocks (p.weights.take 15) (p.point.take 23) ++
  values z rightBlocks (p.weights.drop 15) p.ry

theorem group_count (p : HiddenEnd) (z : Nat → K) : (groupValues p z).length = 6 := by
  have n (ds : List Block) (b r : List E2) : (values z ds b r).length = ds.length := by
    induction ds generalizing b r with
    | nil => rfl
    | cons d ds ih => rw [values,List.length_cons,ih,List.length_cons]
  rw [groupValues,List.length_append,n,n,← List.length_append,leftBlocks,rightBlocks,List.take_append_drop]
  have h := congrArg List.length physical_layout.1
  rw [List.length_map] at h
  exact h

def correction (p : HiddenEnd) :=
  Packed674.Columns14.Internal.Algebra.factor (bitsF 0 23) (p.weights.take 15) (p.point.take 23) *
  Packed674.Columns14.Internal.Algebra.factor (bitsF 0 21) (p.weights.drop 15) p.ry

def residual (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (scalar : E2) (i : Nat) : E2 :=
  let z := Placement.view s (publicWords x)
  if i = 0 then scalar
  else if i = 1 then p.last - (p.groups.prod * phi x p.point + correction p * (acc z).2)
  else if i < 8 then p.groups.getD (i-2) 0 - (groupValues p z).getD (i-2) 0
  else algebraMap K E2 (Placement.Y s 2501 (i-8)) -
    algebraMap K E2 (digWordK stmt (i-8)).toBF64

theorem digest_eq (s : Stack) (stmt : Digest)
    (h : ∀ l < 4, Placement.Y s 2501 l = (digWordK stmt l).toBF64) :
    stmt = stDigest (Placement.st s 2501) := by
  let v := fun i => digWordK stmt i
  have a : digAt v 0 = stmt := by
    apply digAt_of_digWordK
    intro l _
    simp [v]
  rw [← a]
  apply Lvm6.QK.W.digAt_of_cells6 (Yt := Placement.Y s) (i := 2501)
  intro l hl
  simp [h l hl,v]

theorem residual_sound (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (scalar : E2)
    (n : p.groups.length = 6) (h : ∀ i < 12, residual p x stmt s scalar i = 0) :
    scalar = 0 ∧ opened p (Placement.view s (publicWords x)) (phi x)
      (acc (Placement.view s (publicWords x))).2 ∧ stmt = stDigest (Placement.st s 2501) := by
  refine ⟨h 0 (by decide),⟨?_,sub_eq_zero.mp (h 1 (by decide))⟩,digest_eq s stmt ?_⟩
  · let z := Placement.view s (publicWords x)
    change p.groups = groupValues p z
    apply List.ext_getElem (n.trans (group_count p z).symm)
    intro i hi hj
    have e := h (i+2) (by omega)
    simp only [residual,ite_eq_right (show i+2 ≠ 0 by omega),ite_eq_right (show i+2 ≠ 1 by omega),
      ite_eq_left (show i+2 < 8 by omega),Nat.add_sub_cancel,sub_eq_zero] at e
    change p.groups.getD i 0 = (groupValues p z).getD i 0 at e
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using e
  · intro l hl
    have e := h (l+8) (by omega)
    simp only [residual,ite_eq_right (show l+8 ≠ 0 by omega),ite_eq_right (show l+8 ≠ 1 by omega),
      ite_eq_right (show ¬ l+8 < 8 by omega),Nat.add_sub_cancel,sub_eq_zero] at e
    exact (algebraMap K E2).injective e

open Lvm.ASM Lvm6.Ring
open scoped ENNReal Classical

def coeffs (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) :=
  residual p x stmt s (sdef 21 (Grid.scalar x p.wire) s)

def fixed (p : HiddenEnd) (s : Stack) :=
  KBB.SpongeClaimsB 12 25 (parentColumn s) (Placement.output s) p.sp ∧
  Placement.atPoint (2^21) p.ry (Placement.bits s) = p.bits

def mixSpec (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (n : p.groups.length = 6) :
    Spec (e2Sample 4)
      (fun _ => ¬ (p.wire.valid (publicWords x) s ∧
        KBB.SpongeClaimsB 12 25 (parentColumn s) (Placement.output s) p.sp ∧
        opened p (Placement.view s (publicWords x)) (phi x) (acc (Placement.view s (publicWords x))).2 ∧
        stmt = stDigest (Placement.st s 2501)))
      (fun ρ _ => ¬ (Packed674.Columns14.Internal.batch (coeffs p x stmt s) ρ = 0 ∧ fixed p s))
      Params17BS.εIB_enn 0 0 := by
  let v := coeffs p x stmt s
  let C := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable C := fun _ _ _ => rfl
  have card : ∀ h, (C h).ncard ≤ 1 := fun _ => by simp [C]
  refine (doomE2SampleSpec (εmax := εS) (T := 0) st card (g := 4)
    (fun _ => (∀ i < 12, v i = 0) ∧ fixed p s)
    (fun ρ _ => Packed674.Columns14.Internal.batch v ρ = 0 ∧ fixed p s)
    (errG 4 11) ?_ batch_price).mono ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ h
    by_cases f : fixed p s
    · exact (avgE_mono fun _ => indE_mono fun a => ⟨a.1,a.2.1⟩).trans
        (batch_escape v fun b => h ⟨b,f⟩)
    · simp [indE,f,avgE]
  · intro _ hd _ _ h
    obtain ⟨a,b,c⟩ := residual_sound p x stmt s _ n h.1
    exact hd ⟨Grid.scalar_sound x p.wire s h.2.2 ((holds_iff_sdef _ _ _).mpr a),h.2.1,b,c⟩
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h

end
end Packed674.Shared.PrivateGrid

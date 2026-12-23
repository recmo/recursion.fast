import JointCircuitComponents

namespace Packed674.JointInner.Circuit

open RecursionFast Lvm LeanVM.Parameters Lvm6 Lvm6.Ty Lvm6.Tower32
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Asm
open Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Lvm6.NodeB Lvm.KSponge Lvm.QLink
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- The two unchanged typed matrices share one WOTS walk in the new view.
    All constraints refer to the same committed stack. -/
structure Good (x : Hdr) (q32 : Stack) : Prop where
  sponge : Sponge (unpackStack32 q32)
  left : WiringRelE tiPure4.Q tiPure4.lay
    (zViewOf4 tiPure4 (PhB.pwAOf tiPure4 x) (view q32))
  right : WiringRelE tiLeaf4.Q tiLeaf4.lay
    (zViewOf4 (tiLeaf4At 1 layLeaf4) (PhB.pwBOf tiLeaf4Copy1 x) (view q32))
  phi : PhB.AccOkBoth tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay x.accIn

attribute [local irreducible] layLeaf4 layPure4 zViewOf4 view

theorem components
    (hGuard : guardInner4All = true) (hKs : ksRegAffInner4B = true)
    (x : Hdr) (q32 : Stack) (vk : Digest) (hvk : x.vk = vk)
    (hx : x.accIn.1.length = phiVarsBoth) (hg : Good x q32) :
    Component (guardGate4 FInner4Concrete) planPure4_t7 true vk x.c'
      (streamA q32) (sigB0 q32) (stDigest (st (unpackStack32 q32) 2751)) 0 (view q32) ∧
    Component (guardGate4 FInner4Concrete) planLeaf4_t8 false vk (leafStmt x.h x.n.toNat)
      (streamB q32) (sigOfQ4 1 (view q32)) (stDigest (st (unpackStack32 q32) 2751)) 1 (view q32) := by
  obtain ⟨hSL, hSP, _, _⟩ := guardInner4All_ok hGuard
  obtain ⟨hKsL0, hKsL1, hKsP0⟩ := ksRegAffInner4B_sound hKs
  have hGateEq : guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
    funext π acc; simp [guardGate4, FInner4Concrete, hKs]
  have hpw0_1 : PhB.pwAOf tiPure4 x (Lvm6.QD.pubBase tiPure4 + 1) = 1 := by
    unfold PhB.pwAOf pwCopy0; rw [ite_eq_left rfl]
  have hpw0_C : ∀ l < 4, PhB.pwAOf tiPure4 x (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK x.c' l := fun l hl ↦ by
    unfold PhB.pwAOf pwCopy0
    rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase tiPure4 + 7 + l - (Lvm6.QD.pubBase tiPure4 + 7) = l by omega]
  have hpw0_V : ∀ l < 4, PhB.pwAOf tiPure4 x (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l := fun l hl ↦ by
    unfold PhB.pwAOf pwCopy0
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase tiPure4 + 11 + l - (Lvm6.QD.pubBase tiPure4 + 11) = l by omega, hvk]
  have hpw0_Acc : ∀ j < 90, PhB.pwAOf tiPure4 x (Lvm6.QD.pubBase tiPure4 + 15 + j) =
      (((List.range 44).flatMap fun i ↦ Lvm6.Inner4Ary.Whir4Ext.e2WordsFK (x.accIn.1.getD i 0)) ++
        Lvm6.Inner4Ary.Whir4Ext.e2WordsFK x.accIn.2).getD j 0 := fun j hj ↦ by
    unfold PhB.pwAOf pwCopy0
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by simp; omega),
      show Lvm6.QD.pubBase tiPure4 + 15 + j - (Lvm6.QD.pubBase tiPure4 + 15) = j by omega]
    rfl
  have hpb1 : Lvm6.QD.pubBase tiLeaf4Copy1 = Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) := by
    have hlay : tiLeaf4Copy1.lay = (tiLeaf4At 1 layLeaf4).lay := rfl
    unfold Lvm6.QD.pubBase; rw [hlay]
  have hpw1_1 : PhB.pwBOf tiLeaf4Copy1 x (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by
    unfold PhB.pwBOf pwCopy1; rw [hpb1, ite_eq_left rfl]
  have hpw1_C : ∀ l < 4, PhB.pwBOf tiLeaf4Copy1 x (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) =
      digWordK (leafStmt x.h x.n.toNat) l := fun l hl ↦ by
    unfold PhB.pwBOf pwCopy1
    rw [hpb1, ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega,
      RecursionFast.leafStmtF_eq]
  have hpw1_V : ∀ l < 4, PhB.pwBOf tiLeaf4Copy1 x (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) =
      digWordK vk l := fun l hl ↦ by
    unfold PhB.pwBOf pwCopy1
    rw [hpb1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hvk]
  have hw0 := hg.left
  have hw1 := hg.right
  have phi := hg.phi
  unfold PhB.AccOkBoth at phi
  rw [show tiPure4 = tiPure4Of layLeaf4 layPure4 by rfl] at phi hw0 hpw0_1 hpw0_C hpw0_V hpw0_Acc
  rw [show tiLeaf4 = tiLeaf4Of layLeaf4 by rfl] at phi hw1
  have h0 := aliases (copy := 0) (Or.inl rfl) hSP.ks (PhB.pwAOf (tiPure4Of layLeaf4 layPure4) x) q32
  have h1 := aliases (copy := 1) (Or.inr rfl) hSL.ks1 (PhB.pwBOf tiLeaf4Copy1 x) q32
  rw [show (tiPure4Of layLeaf4 layPure4).lay = layPure4 by rfl] at h0
  rw [show (tiLeaf4At 1 layLeaf4).lay = layLeaf4 by rfl] at h1
  rw [hGateEq, ← decodeA, ← decodeB, ← sigma_view]
  refine ⟨?_, ?_⟩
  · exact pure4_component (pw := PhB.pwAOf (tiPure4Of layLeaf4 layPure4) x) (q := view q32) (vk := vk) (c := x.c') hGuard hSL hSP ⟨rfl, rfl⟩ hKsL0 hKsP0 hKsL1 hx phi
      hg.sponge h0 hpw0_1 hpw0_C hpw0_V hpw0_Acc hw0
  · exact leaf4_component (pw := PhB.pwBOf tiLeaf4Copy1 x) (q := view q32) (vk := vk) (c := leafStmt x.h x.n.toNat) (copy := 1) (Or.inr rfl) hGuard hSL hg.sponge h1
      hpw1_1 hpw1_C hpw1_V hw1

end Packed674.JointInner.Circuit

import TerminalTrace

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.Wots
open Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def Shifted (M : Mem) (target source : Nat) : Prop :=
  ∀ k < 4, Lvm.QSig.V M (target + 2*k) = (M.k (source+k)).val <<< (8 : Nat).toUInt64 ∧
    Lvm.QSig.V M (target + 2*k + 1) = (M.k (source+k)).val >>> (56 : Nat).toUInt64

theorem node_row {c : Ctx} {M : Mem} {I : SigIn} {zn left right : Nat} {p : Ptr}
    (hloop : SegsHold c M p (loop [] (twoLanes zn 0x4E I.bcl I.bls 0) p).2)
    (hZ : M.k zn = 0) (hks : SigKSin I M.k)
    (hx : ∀ l < 17, M.k (p.k+l) = M.k (I.xs + 17*447+l))
    (leftBits : Shifted M I.bcl left) (rightBits : Shifted M I.bls right) :
    digAt M.k I.yls = nodeStmt (digAt M.k left) (digAt M.k right) := by
  obtain ⟨st,hperm,hdig⟩ := hks.ls
  obtain ⟨L0, La, L4, Lb, L8, Lz, L16⟩ := Lvm.QSig.two_spec hloop (jf := 0) (by simp) hZ
  beta_reduce at L0 La L4 Lb L8 Lz L16
  have hA : ∀ n, Lvm.QSig.OV M (loop [] (twoLanes zn 0x4E I.bcl I.bls 0) p).1 0 (oS n 0) =
      Lvm.QSig.V M n :=
    fun n => congrArg FK.val (Lvm.QSig.ov_oS_nil M _ rfl n 0)
  simp only [hA] at L0 La L4 Lb L8
  have hcellK : ∀ l < 17, ((loop [] (twoLanes zn 0x4E I.bcl I.bls 0) p).1.cell l 0).n = p.k + l := by
    intro l hl
    have := Lvm.QSig.loop_cellK (dims := []) (tpl := twoLanes zn 0x4E I.bcl I.bls 0) p
      (Lvm.QSig.twoLanes_allK _ _ _ _ _) (by rw [Lvm.QSig.twoLanes_len]; exact hl) (jf := 0)
    simpa using this
  have heLane : ∀ l < 17, lanesW M.k (fun l => I.xs + 17 * 447 + l) l =
      Lvm.QSig.V M ((loop [] (twoLanes zn 0x4E I.bcl I.bls 0) p).1.cell l 0).n := by
    intro l hl
    simp only [lanesW, Lvm.QSig.V, hcellK l hl, hx l hl]
  have B := Lvm.Wots.two_lanes tagNode (fun l => (M.k (left + l)).val) (fun l => (M.k (right + l)).val)
    (lanesW M.k (fun l => I.xs + 17 * 447 + l)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hdig]
    exact Lvm.KSponge.nodeStmt_block _ _ _ st B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
  · rw [heLane 0 (by decide), L0]
    have h0 := (leftBits 0 (by decide)).1; simp only [Nat.mul_zero, Nat.add_zero] at h0
    exact congrArg₂ (· ^^^ ·) h0 rfl
  · intro k hk1 hk2
    rw [heLane k (by omega), La k hk1 hk2, show I.bcl + (2 * k - 1) = I.bcl + 2 * (k - 1) + 1 by omega]
    exact congrArg₂ (· ^^^ ·) (leftBits (k - 1) (by omega)).2 (leftBits k hk2).1
  · rw [heLane 4 (by decide), L4]
    have h0 := (rightBits 0 (by decide)).1; simp only [Nat.mul_zero, Nat.add_zero] at h0
    exact congrArg₂ (· ^^^ ·) (leftBits 3 (by decide)).2 h0
  · intro k hk1 hk2
    rw [heLane (4 + k) (by omega), Lb k hk1 hk2, show I.bls + (2 * k - 1) = I.bls + 2 * (k - 1) + 1 by omega]
    exact congrArg₂ (· ^^^ ·) (rightBits (k - 1) (by omega)).2 (rightBits k hk2).1
  · rw [heLane 8 (by decide), L8]
    exact congrArg (· ^^^ _) (rightBits 3 (by decide)).2
  · intro l hl1 hl2; rw [heLane l (by omega), Lz l hl1 hl2]
  · rw [heLane 16 (by decide), L16]

theorem leaf_row {c : Ctx} {M : Mem} {I : SigIn} {zn root : Nat} {p : Ptr}
    (hloop : SegsHold c M p (loop [] (leafStmtLanes I zn) p).2)
    (hZ : M.k zn = 0) (hks : SigKSin I M.k)
    (hx : ∀ l < 17, M.k (p.k+l) = M.k (I.xs + 17*448+l))
    (rootBits : Shifted M I.bh root)
    (lo : M.k I.bn = w64 (2^25)) (hi : M.k (I.bn+1) = 0) :
    digAt M.k I.yns = leafStmt (digAt M.k root) (2^17) := by
  obtain ⟨st,hperm,hdig⟩ := hks.ns
  obtain ⟨L0,Lk,L4,L5,Lz,L16⟩ := leafStmt_spec hloop (jf := 0) (by simp) hZ
  beta_reduce at L0 Lk L4 L5 Lz L16
  have hw : ∀ l < 17, lanesW M.k (fun l => I.xs + 17*448+l) l =
      Lvm.QSig.V M ((loop [] (leafStmtLanes I zn) p).1.cell l 0).n := by
    intro l hl
    have hc := loop_cellK (dims := []) p (leafStmt_allK I zn) 0 (t := l)
      (by rw [leafStmt_len]; exact hl)
    simp only [lanesW,Lvm.QSig.V,hc,Nat.mul_zero,Nat.add_zero,hx l hl]
  have B := leafStmt_lanes (fun l => (M.k (root+l)).val) (2^17)
    (lanesW M.k (fun l => I.xs + 17*448+l)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hdig]
    exact leafStmt_block _ _ _ st B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
  · rw [hw 0 (by decide), L0]
    exact congrArg (· ^^^ _) (rootBits 0 (by decide)).1
  · intro k hk hk'
    rw [hw k (by omega),Lk k hk hk',show I.bh+2*k-1 = I.bh + 2*(k-1)+1 by omega]
    exact congrArg₂ (· ^^^ ·) (rootBits (k-1) (by omega)).2 (rootBits k hk').1
  · rw [hw 4 (by decide),L4]
    exact congrArg₂ (· ^^^ ·) (rootBits 3 (by decide)).2 (by unfold Lvm.QSig.V; rw [lo]; rfl)
  · rw [hw 5 (by decide),L5]
    unfold Lvm.QSig.V
    rw [hi]
    rfl
  · intro l hl hu
    rw [hw l (by omega),Lz l hl hu]
  · rw [hw 16 (by decide),L16]

end Packed674.Unified.Terminal

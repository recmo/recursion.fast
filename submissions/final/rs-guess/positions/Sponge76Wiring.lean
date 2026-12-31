import Sponge76Scalar
import Sponge76Authenticate
namespace Trial.Entry.Capture.Sponge
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Typed
open Lvm6 Lvm6.Tower32 Lvm6.Node.Dep Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm.E2V
open Packed674 Packed674.Unified.Terminal Packed674.Unified.Terminal.Placement
open Packed674.Columns14.Internal (cell)
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
noncomputable section

def scalarAddress (y : Nat) : Prop :=
  (trY ≤ y ∧ y < trY+34643) ∨ (sigY ≤ y ∧ y < sigY+597) ∨ (xsY ≤ y ∧ y < mdY+4)

variable (z : Idx → E2)

def readsScalar (u : Nat → FK) :=
  ∀ y, scalarAddress y → u y = FK.ofBF64 (scalarView z spans y)

structure Cells76 (M : Mem) : Prop where
  wire : SignatureWiring z M.k
  trace : StreamWiring z M
  sigma : ∀ i < 597, M.k (sigI4.sg+i) = FK.ofBF64 (stack z (950272+34643+i))

theorem cell_of {ly : Lay} {c w n : Nat} (h : cellsAtRB ly c w n = true) (u : Nat → FK)
    {i : Nat} (hi : i < n) : (memOf ly u).k (c+i) = u (w+i) := by
  obtain ⟨nc,addr⟩ := cellsAtRB_sound h i hi
  change (ly.cst? _).getD (u (ly.wordK _)) = _
  rw [nc,Option.getD_none,addr]

theorem cells_of {ly : Lay} {u : Nat → FK}
    (ok : aliases ly = true) (read : readsScalar z u) :
    Cells76 z (memOf ly u) := by
  simp only [aliases,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨tr,sg⟩,_⟩,x⟩,y⟩,md⟩,_⟩ := ok
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro r hr l hl
    have eq : sigI4.xs + 17*r+l = xsC + 17*(60+r)+l := by
      simp only [sigI4,sigI,ksRowOff4]; omega
    rw [eq,laneCheck_sound x (by decide) u (by omega) hl,
      read _ (Or.inr (Or.inr (by unfold mdY ysY; omega))),x_read z r l hr hl]
    rfl
  · intro r hr l hl
    have eq : sigI4.ys + 4*r+l = ysC + 4*(60+r)+l := by
      simp only [sigI4,sigI,ksRowOff4]; omega
    rw [eq,laneCheck_sound y (by decide) u (by omega) hl,
      read _ (Or.inr (Or.inr (by unfold mdY ysY; omega))),y_read z r l hr hl,
      outWord,stateWord,min_eq_left (by omega : 2038+r ≤ 2559),Nat.mul_comm 2560]
    rfl
  · intro l hl
    have h := laneCheck_sound md (by decide) u (by decide : 0 < 1) hl
    simp only [mul_zero,Nat.add_zero,one_mul] at h
    change (memOf ly u).k (mdC+l) = _
    rw [h,read _ (Or.inr (Or.inr (by unfold mdY ysY; omega))),md_read z l hl,
      outWord,stateWord,min_eq_left (by decide : 2037 ≤ 2559),Nat.mul_comm 2560]
    rfl
  · intro i hi
    rw [cell_of tr _ (by omega),read _ (Or.inl (by omega)),trace_read z i hi]
    rfl
  · intro i hi
    change (memOf ly u).k (sgC+i) = _
    rw [cell_of sg _ hi,read _ (Or.inr (Or.inl (by omega))),sigma_read z i hi]

end
end Trial.Entry.Capture.Sponge

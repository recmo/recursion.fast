import LinkRow76
import FrontSpec76

namespace Trial.Entry.Capture.LinkFold
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32
open Packed674 Packed674.Shared Packed674.Shared.PrivateGrid
open Packed674.Columns14.Internal Packed674.Columns14.Internal.Algebra
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
noncomputable section

def part (j n : Nat) := (List.range' j n).map linkBlock
def claims (l : Link) (j n : Nat) := (List.range' j n).map fun i => (l.groups.getD i 0).toE2

variable (q : Idx → E2) (l : Link)
local notation "z" => (stack q ∘ moved76)

def groupsOk := ∀ i < 6, (l.groups.getD i 0).toE2 =
    (linkConstant l (linkBlock i)).toE2 + row q l i

theorem segment_eq (hg : groupsOk q l) (j n : Nat) (hj : j+n ≤ 6)
    (off : Nat) (sq : sequential off (part j n)) (b p : List E2)
    (len : p.length = sizeOfBlocks (part j n)) (ok : aligned l off b p) :
    claims l j n = values z (part j n) b p ∧
    (delta l (j+n)).toE2 = (delta l j).toE2 *
      Algebra.factor (bitsF 0 (sizeOfBlocks (part j n))) b p := by
  induction n generalizing off b p j with
  | zero => simp [part,claims,values,sizeOfBlocks,bitsF,Algebra.factor]
  | succ n ih =>
    let d := linkBlock j
    have ep : part j (n+1) = d :: part (j+1) n := by simp [part,List.range',d]
    rw [ep,sequential] at sq
    obtain ⟨rfl,sq⟩ := sq
    rw [ep] at len ⊢
    change p.length = d.width + sizeOfBlocks (part (j+1) n) at len
    obtain ⟨e,h⟩ := ih (j+1) (by omega) _ sq _ _
      (by rw [List.length_drop]; omega) (aligned_drop l d.offset d.width b p ok)
    constructor
    · have eq := row_block q l j (by omega) b p (by change d.width ≤ _; omega) ok
      rw [show claims l j (n+1) = (l.groups.getD j 0).toE2 :: claims l (j+1) n by
        simp [claims,List.range'],e,hg j (by omega),add_comm,eq,values]
      rfl
    · have hd := (columns_spec l d (link_mem j (by omega)) z b p (by omega) ok (delta l j)).2.1
      change (delta l (j+1)).toE2 = _ at hd
      change _ = _ * Algebra.factor (bitsF 0 (d.width + sizeOfBlocks (part (j+1) n))) b p
      rw [show j+(n+1) = j+1+n by omega,h,hd,split_zero _ _ _ _ len,mul_assoc]

end
end Trial.Entry.Capture.LinkFold

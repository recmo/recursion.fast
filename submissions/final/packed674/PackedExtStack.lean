import PackedExtFinish
import PackedDecode

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section

def interleaved (l : Fin 3) (T : Tup E2 4) (u : Nat) : E2 :=
  ⟨gridValue l (decoded l T) (2*(u%16)) (u/16),
    gridValue l (decoded l T) (2*(u%16)+1) (u/16)⟩

def stackPacked (T : Tup E2 4) (i : Idx) := interleaved 0 T i.val

def stackOf (z : Idx → E2) : Stack :=
  fun i => if h : i < 2097152 then Packed674.decode z ⟨i,h⟩ else 0

theorem stackOf_low (z : Idx → E2) (i : Nat) : stackOf z i ∈ Lvm6.Subfield32.low := by
  unfold stackOf
  split
  · exact decode_low ..
  · exact zero_mem _

theorem stackOf_address (z : Idx → E2) (i : Idx) (k : Fin 4) :
    stackOf z (Packed674.address (i,k)).val = limbs (z i) k := by
  rw [stackOf,dite_eq_left (Packed674.address (i,k)).isLt]
  simp [Packed674.decode]

theorem stackOf_word (z : Idx → E2) (i : Idx) (k : Nat) (hk : k < 2) :
    unpackStack32 (stackOf z) (2*(8192*(i.val%64)+i.val/64)+k) =
      if k = 0 then (z i).re else (z i).im := by
  let a : Fin 4 := ⟨2*k,by omega⟩
  let b : Fin 4 := ⟨2*k+1,by omega⟩
  have ea := stackOf_address z i a
  have eb := stackOf_address z i b
  change stackOf z (4*(8192*(i.val%64)+i.val/64)+2*k) = _ at ea
  change stackOf z (4*(8192*(i.val%64)+i.val/64)+(2*k+1)) = _ at eb
  unfold unpackStack32
  rw [show 2*(2*(8192*(i.val%64)+i.val/64)+k) = 4*(8192*(i.val%64)+i.val/64)+2*k by omega,
    ea,Nat.add_assoc _ (2*k) 1,eb]
  dsimp only [a,b]
  rcases (show k=0 ∨ k=1 by omega) with h|h <;> simp only [h]
  · exact (eq_lo32K_add_hi32K (z i).re).symm
  · exact (eq_lo32K_add_hi32K (z i).im).symm

theorem children_of_packed (T : Tup E2 4) : Children T (stackOf (stackPacked T)) := by
  intro i hi j hj
  let u : Idx := ⟨16*(4*j+3)+10+i/2,by omega⟩
  have e := stackOf_word (stackPacked T) u (i%2) (by omega)
  have a : u.val%64 = 58+i/2 := by unfold u; simp only; omega
  have b : u.val/64 = j := by unfold u; simp only; omega
  have c : u.val%16 = 10+i/2 := by unfold u; simp only; omega
  have d : u.val/16 = 4*j+3 := by unfold u; simp only; omega
  rw [a,b,show 2*(8192*(58+i/2)+j)+i%2 = 29*32768+i/2*16384+2*j+i%2 by omega] at e
  rw [e]
  simp only [stackPacked,interleaved,c,d]
  split <;> congr 1 <;> omega

end
end Packed674.Machine

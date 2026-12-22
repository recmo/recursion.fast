import PackedExtColumns

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.NodeB LeanVM.Parameters
open Transfer
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

-- The two children occupy physical q32 blocks 58..61. Decoding the
-- first four fold bits gives lane 10..13 and inner index 4*j+3.
def childColumn (i : Nat) : Layout :=
  ⟨Basis.slot 0 (20+i/2)+3, XB.tBA + i/4*32768 + i%4, 4, 4, 8192, i%2 == 1⟩

def install := many childColumn 16

theorem child_valid : Valid childColumn 16 8192 := by
  constructor
  · intro i hi
    constructor <;> norm_num [childColumn,origin,Transfer.address,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,
      XB.mem6B,XB.tBA,regs] <;> omega
  · intro i _; rfl
  · intro i hi j hj k hk l hl
    norm_num [childColumn,Transfer.address,origin,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,XB.tBA]
    omega
  · intro i hi j hj k hk l hl
    simp only [Transfer.address,childColumn]; omega

theorem install_static (t : Nat) :
    WF install ∧ NoLoopT install ∧ hasOut install = false ∧
      sizeIR install ≤ 786 ∧ cost install t ≤ 4194834 :=
  many_static child_valid (by decide) t 16 le_rfl

-- It is enough to reconstruct one K word per adjacent q32 pair.
-- The output routine combines the pair as lo + g*hi.
def padded (q : Stack) : Stack :=
  fun i => if i%2 = 0 then unpackStack32 q (i/2) else 0

theorem padded_unpack (q : Stack) : unpackStack32 (padded q) = unpackStack32 q := by
  funext i
  change padded q (2*i) + LeanVM.Parameters.g * padded q (2*i+1) = _
  rw [padded,ite_eq_left (by omega),padded,ite_eq_right (by omega),
    show 2*i/2 = i by omega,mul_zero,add_zero]

theorem padded_wit (q : Stack) (h : Hdr) : witOfB h (padded q) = witOfB h q := by
  simp only [witOfB,childB0,childB1,wsB0,wsB1,sigB0,sigB1,padded_unpack]

def ChildData (q : Stack) (M : Mem) :=
  ∀ i < 8, ∀ j < 8192,
    rdK M (Basis.slot 0 (20+i)+(4*j+3)) =
      unpackStack32 q (29*32768 + i/2*16384 + 2*j + i%2)

theorem install_sem (q : Stack) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (data : ChildData q s.M) :
    let t := semXIR I install s
    X.Inv t.M ∧ XB.HeapHoldsB t.M (padded q) := by
  obtain ⟨hi,out,_⟩ := many_sem child_valid I s hs hz 16 le_rfl
  refine ⟨hi,?_⟩
  intro w lo high
  unfold XB.halfStrideB at lo high
  let i := 4 * (w / 32768 - 58) + w % 4
  let j := w % 32768 / 4
  have b : i < 16 := by unfold i; omega
  have c : j < 8192 := by unfold j; omega
  have eq : colB6 + w = Transfer.address (childColumn i) j := by
    rw [Transfer.address,childColumn,XB.tBA_eq]
    dsimp only [i,j,XB.halfStrideB]; omega
  rw [install,eq,out i b j c]
  simp only [value,childColumn,origin,beq_iff_eq,stW,padded]
  have ix : i%2 = w%2 := by unfold i; omega
  by_cases even : w%2 = 0
  · rw [ite_eq_right (show ¬i%2 = 1 by omega),ite_eq_left even]
    have h := data (i/2) (by omega) j c
    rw [show 29*32768 + i/2/2*16384 + 2*j + i/2%2 = w/2 by unfold i j; omega,
      show 4*j+3 = 3+4*j by omega,← Nat.add_assoc] at h
    rw [← h]
    rfl
  · rw [ite_eq_left (show i%2 = 1 by omega),ite_eq_right even]
    rfl

end Packed674.Machine

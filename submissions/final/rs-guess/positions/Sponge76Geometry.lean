import Sponge76Decode

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8192
noncomputable section

variable (z : Idx → E2)

open LeanVM.Protocol.KeccakGkr (inState lane_inState sbit roundsFrom_zero)

def stateWord (m l i : Nat) :=
  unpackStack32 (Bridge.unpack z) (2560*(25*m+l)+min i 2559)

def inputCol (inp : Nat → Nat → K) (n : Nat) :=
  let i := n%4096
  let l := n/4096
  if l < 25 then inp i l else unpackStack32 (Bridge.unpack z) (2560*(l-25)+min i 2559)

theorem inputCol_at (inp : Nat → Nat → K) (i s : Nat) (hi : i < 4096) :
    inputCol z inp (i+4096*s) =
      if s < 25 then inp i s else unpackStack32 (Bridge.unpack z) (2560*(s-25)+min i 2559) := by
  simp only [inputCol,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by decide : 0 < 4096),Nat.div_eq_of_lt hi,zero_add]

def outWord (l i : Nat) := stateWord z 5 l i

theorem top_at (inp : Nat → Nat → K) (m i l j : Nat)
    (hm : m < 6) (hi : i < 4096) (hl : l < 25) (hj : j < 64) :
    topStateOf 12 (inputCol z inp) (outWord z) m i (64*l+j) =
      (stateWord z m l i).toBitVec.getLsbD j := by
  unfold topStateOf
  rw [show (64*l+j)/64=l by omega,show (64*l+j)%64=j by omega]
  split
  · rw [sbit,lane_inState 12 _ (m+1) i (by omega),show 2^12=(4096:Nat) by decide,
      inputCol_at z inp i _ hi,show (64*l+j)/64=l by omega,show (64*l+j)%64=j by omega,
      ite_eq_right (by omega),show 25*(m+1)+l-25=25*m+l by omega]
    rfl
  · rw [show m=5 by omega]
    rfl

theorem bottom_at (inp : Nat → Nat → K) (m i l j : Nat)
    (hi : i < 4096) (hl : l < 25) (hj : j < 64) :
    statesOfB (inState 12 (inputCol z inp)) 4 m i (64*l+j) =
      (if m = 0 then inp i l else stateWord z (m-1) l i).toBitVec.getLsbD j := by
  unfold statesOfB segStateB
  rw [show 4-4 = (0:Nat) by decide,roundsFrom_zero,sbit,lane_inState 12 _ m i (by omega),
    show 2^12=(4096:Nat) by decide,inputCol_at z inp i _ hi,
    show (64*l+j)/64=l by omega,show (64*l+j)%64=j by omega]
  cases m with
  | zero => simp [hl]; rfl
  | succ m =>
    rw [ite_eq_right (by omega : ¬ 25*(m+1)+l < 25),
      show 25*(m+1)+l-25=25*m+l by omega,ite_eq_right (by omega : m+1 ≠ 0)]
    rfl

def weighted (c : KClaim E2) (l : Nat) (x : K) :=
  ∑ j ∈ range 64, c.weights.getD (64*l+j) 0 * bitF (x.toBitVec.getLsbD j)

theorem active_sum (f : Nat → Nat → E2) :
    (∑ t ∈ range (2^(12+3)), if activeZB 12 t then f (t/2^12) (t%2^12) else 0) =
      ∑ m ∈ range 6, ∑ i ∈ range 3712, f m i := by
  rw [show 2^(12+3) = (8:Nat)*4096 by decide,sum_range_mulK]
  have h (m i : Nat) (hi : i < 4096) :
      activeZB 12 (4096*m+i) ↔ m < 6 ∧ i < 3712 := by
    unfold activeZB
    rw [show 2^12=(4096:Nat) by decide,show 29*2^(12-5)=(3712:Nat) by decide]
    omega
  rw [show 8=(6:Nat)+2 by decide,sum_range_add]
  have zero : ∀ m : Nat, 6 ≤ m →
      (∑ i ∈ range 4096, if activeZB 12 (4096*m+i) then
        f ((4096*m+i)/2^12) ((4096*m+i)%2^12) else 0) = 0 := by
    intro m hm
    exact sum_eq_zero fun i hi => ite_eq_right (mt ((h m i (mem_range.mp hi)).mp)
      (fun a => (not_lt.mpr hm) a.1))
  rw [sum_eq_zero (s := range 2) (fun j _ => zero (6+j) (by omega)),add_zero]
  refine sum_congr rfl fun m hm => ?_
  rw [show 4096=(3712:Nat)+384 by decide,sum_range_add]
  rw [sum_eq_zero (s := range 384) (fun j hj => ?_),add_zero]
  · refine sum_congr rfl fun i hi => ?_
    have a := mem_range.mp hi
    rw [ite_eq_left ((h m i (by omega)).mpr ⟨mem_range.mp hm,a⟩),
      show 2^12=(4096:Nat) by decide,show (4096*m+i)/4096=m by omega,
      show (4096*m+i)%4096=i by omega]
  · have := mem_range.mp hj
    exact ite_eq_right (mt ((h m (3712+j) (by omega)).mp) (by omega))

end
end Trial.Entry.Capture.Sponge

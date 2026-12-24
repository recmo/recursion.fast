import UnifiedTypedRead

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm.E2V Lvm6 Lvm6.K Lvm6.Ring Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section

def tapWeight (y : Nat) (p : List E2) :=
  (address y).elim 0 fun i => eqAtF p i

theorem tap_dot (q : Stack) (y : Nat) :
    ∑ i ∈ range (2^20), tapWeight y (boolPt 20 i) * algebraMap K E2 (q i) =
    algebraMap K E2 ((address y).elim 0 q) := by
  unfold tapWeight
  cases h : address y with
  | none => simp
  | some a =>
    have ha := address_lt h
    simp only [Option.elim, Ty.boolPt_eq_bitsF]
    rw [sum_eq_single a]
    · rw [eqAtF_bitsF_lt ha ha, ite_eq_left rfl, one_mul]
    · intro i hi hne
      rw [eqAtF_bitsF_lt (mem_range.mp hi) ha, ite_eq_right (Ne.symm hne), zero_mul]
    · exact fun hn => absurd (mem_range.mpr ha) hn

def typedWeight (n : Nat) (r p : List E2) :=
  ∑ y ∈ range n, eqAtF r y * tapWeight y p

theorem typed_ma (n : Nat) (r : List E2) : IsMA 20 (typedWeight n r) := by
  induction n with
  | zero => unfold typedWeight; simpa using isMA_const 0 20
  | succ n ih =>
    have ht : IsMA 20 (tapWeight n) := by
      unfold tapWeight
      cases address n with
      | none => exact isMA_const 0 20
      | some a => exact isMA_eqAtF 20 a
    unfold typedWeight at ih ⊢
    simpa only [sum_range_succ] using ih.add (ht.smul (eqAtF r n))

def atPoint (n : Nat) (r : List E2) (f : Nat → K) :=
  ∑ y ∈ range n, eqAtF r y * algebraMap K E2 (f y)

theorem typed_dot (q : Stack) (n : Nat) (r : List E2) :
    ∑ i : Fin (2^20), typedWeight n r (boolPt 20 i) * algebraMap K E2 (q i) =
    atPoint n r (fun y => (address y).elim 0 q) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => typedWeight n r (boolPt 20 i) * algebraMap K E2 (q i)) (2^20)]
  simp only [typedWeight, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← mul_sum, tap_dot]

def typedClaim (r : List E2) (v : E2) : StackClaim6 :=
  liftTower (typedWeight (2^21) r, v)

theorem typed_multiaffine (r : List E2) (v : E2) : (typedClaim r v).Multiaffine 21 := by
  unfold typedClaim
  generalize (2^21 : Nat) = n
  apply liftTower_multiaffine 20
  apply IsMA.multiaffine
  exact typed_ma n r

theorem typed_iff (q : Stack) (pub : Nat → K) (r : List E2) (v : E2) :
    (typedClaim r (v - atPoint (2^21) r (known pub) - atPoint (2^21) r (bits q))).Holds 21 q ↔
      atPoint (2^21) r (view q pub) = v := by
  unfold typedClaim
  rw [liftTower_holds_iff 20]
  unfold StackClaim6.Holds
  dsimp only
  rw [typed_dot, eq_sub_iff_add_eq, eq_sub_iff_add_eq]
  simp only [atPoint, view_split, map_add, mul_add, sum_add_distrib]

end
end Packed674.Unified.Terminal.Placement

import PackedExtPad

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
open Basis Transfer

def messageInput (l : Fin 3) (lo hi : Nat → E2) (i : Nat) : E2 :=
  if i < lowCount l then lo i else hi (i-lowCount l)

def fullInput (l : Fin 3) (lo hi : Nat → E2) := pad (supplied l) (messageInput l lo hi)

def build (l : Fin 3) : XIR := .seq (copy (highLayout l)) (.seq (padInput l) (target l))

theorem build_static (l : Fin 3) (t : Nat) :
    WF (build l) ∧ NoLoopT (build l) ∧ hasOut (build l) = false ∧
    sizeIR (build l) ≤ 16730 ∧ cost (build l) t ≤ 870000000 := by
  obtain ⟨a,b,c,d,e,_⟩ := static (highLayout l) t (by fin_cases l <;> decide)
  obtain ⟨f,g,h,i,j,_⟩ := padInput_static l
  obtain ⟨k,m,n,o,p⟩ := target_static l
  have x : 48+24+(45+stages l*1038)+2 ≤ 16730 := by fin_cases l <;> decide
  have y : 32+32*(highLayout l).count+(14+18*(2^stages l-supplied l))+
      (17+stages l*(30+823*2^stages l)+26*RowFold.terms l)+2 ≤ 870000000 :=
    by fin_cases l <;> decide
  refine ⟨⟨a,f,k⟩,⟨b,g,m⟩,by simp [build,hasOut,c,h,n],?_,?_⟩
  · rw [build,sizeIR,sizeIR]; omega
  · have := p t; rw [build,cost,cost,j]; omega

theorem copyHigh_sem (l : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (low : ∀ i < lowCount l, rdE2 s.M (lowBase+2*i) = lo i)
    (high : ∀ i < highCount l, rdE2 s.M (highBase l+2*i) = hi i) :
    let t := semXIR I (copy (highLayout l)) s
    X.Inv t.M ∧ (∀ i < supplied l, rdE2 t.M (lowBase+2*i) = messageInput l lo hi i) ∧
      ∀ z, regs ≤ z → (z < lowBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hu,out,fr⟩ := copy_sem _ (highFits l) I s hs hz
  simp only [highLayout,Transfer.address,value,origin,one_mul,Bool.false_eq_true,ite_false] at out fr
  have a : regs ≤ lowBase := by decide
  have b : lowBase+2*supplied l ≤ 2^33+2^23 := by fin_cases l <;> decide
  unfold supplied at b
  refine ⟨hu,?_,fun z hz' ho => fr z hz' (by intros; omega)⟩
  intro i hi'
  unfold supplied at hi'
  unfold messageInput
  split
  next h => exact (rdE2_of_frame (fr _ (by omega) (by intros; omega))
    (fr _ (by omega) (by intros; omega))).trans (low i h)
  next h =>
    rw [← high _ (by omega : i-lowCount l < highCount l)]
    have read (j : Nat) (hj : j < 2) := out (2*(i-lowCount l)+j) (by omega)
    have h0 := read 0 (by decide)
    have h1 := read 1 (by decide)
    rw [show lowBase+2*lowCount l+(2*(i-lowCount l)+0) = lowBase+2*i by omega] at h0
    rw [show lowBase+2*lowCount l+(2*(i-lowCount l)+1) = lowBase+2*i+1 by omega,
      ← Nat.add_assoc] at h1
    unfold Lvm6.X.rdE2 Lvm.X.rdK highLayout
    rw [h0,h1,Nat.add_zero]

def polynomial (l : Fin 3) (lo hi : Nat → E2) :=
  message (RowFold.terms l) (fullInput l lo hi)

theorem build_sem (l : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (low : ∀ i < lowCount l, rdE2 s.M (lowBase+2*i) = lo i)
    (high : ∀ i < highCount l, rdE2 s.M (highBase l+2*i) = hi i) :
    let t := semXIR I (build l) s
    X.Inv t.M ∧ RowFold.Table l (polynomial l lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  let u := semXIR I (copy (highLayout l)) s
  let v := semXIR I (padInput l) u
  obtain ⟨hu,read,fr⟩ := copyHigh_sem l lo hi I s hs hz low high
  have su : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have sv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact su
  obtain ⟨hv,filled,hf,_⟩ := padInput_sem l I u hu su _ read
  have count : supplied l ≤ RowFold.terms l := by fin_cases l <;> decide
  have eq (i : Nat) : pad (RowFold.terms l) (fullInput l lo hi) i =
      pad (supplied l) (messageInput l lo hi) i := by
    unfold fullInput pad
    split
    · rfl
    · rw [ite_eq_right (by omega)]
  obtain ⟨ht,out,keep⟩ := target_sem l (fullInput l lo hi) I v hv sv
    (fun i h => (filled i h).trans (eq i).symm)
  rw [build,semXIR_seq,semXIR_seq]
  refine ⟨ht,out,?_⟩
  have h1 : RowFold.coeffBase ≤ lowBase := by decide
  have h2 : lowBase+2*2^stages l ≤ 2^33+2^23 := by fin_cases l <;> decide
  intro z hr ho
  exact (keep z hr ho).trans ((hf z hr (by omega)).trans (fr z hr (by omega)))

end
end Packed674.Machine

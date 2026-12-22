import PackedExtStack
import PackedExtTarget

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
open Transfer

def lowColumn (l : Fin 3) (i : Nat) : Layout :=
  ⟨Basis.slot l i,Basis.lowBase+i,1,32,Basis.dim l,false⟩

theorem low_valid (l : Fin 3) : Valid (lowColumn l) 32 (Basis.dim l) := by
  have bound : Basis.dim l ≤ 32768 := by fin_cases l <;> decide
  have lo (i : Nat) : Basis.lowBase+32+32*32768 ≤ Basis.slot l i := by
    exact (show Basis.lowBase+32+32*32768 ≤ Basis.slot l 0 by fin_cases l <;> decide).trans
      (Basis.slot_mono l (Nat.zero_le _))
  constructor
  · intro i hi
    refine ⟨Nat.le_trans (by decide : regs ≤ Basis.lowBase) (Nat.le_add_right _ _),
      by change 0 < 32; decide,?_,?_⟩
    · simp only [Transfer.address,lowColumn]; have := lo i; omega
    · simp only [origin,lowColumn,one_mul,← Basis.slot_step]
      exact lt_of_le_of_lt (Basis.slot_mono l (show i+1 ≤ 32 from hi))
        (Basis.limits l).2.2.2.2.2.2
  · intros; rfl
  · intro i hi j hj k hk m hm
    simp only [origin,Transfer.address,lowColumn,one_mul]
    have := lo k; omega
  · intro i hi j hj k hk m hm
    simp only [Transfer.address,lowColumn]
    omega

def lower (l : Fin 3) : XIR := .seq (normalization l) (many (lowColumn l) 32)

theorem lower_static (l : Fin 3) (t : Nat) :
    WF (lower l) ∧ NoLoopT (lower l) ∧ hasOut (lower l) = false ∧
    sizeIR (lower l) ≤ 70692 ∧ cost (lower l) t ≤ 832000000000 := by
  obtain ⟨a,b,c,d,e⟩ := normalization_static l t
  obtain ⟨u,v,w,x,y⟩ := many_static (low_valid l) (by fin_cases l <;> decide) t 32 le_rfl
  have bd : 57176+32*(Basis.conversionCost l+1)+(2+(33+32*Basis.dim l)*32)
      ≤ 832000000000 := by fin_cases l <;> decide
  refine ⟨⟨a,u⟩,⟨b,v⟩,?_,?_,?_⟩
  · simp [lower,hasOut,c,w]
  · rw [lower,sizeIR]; omega
  · rw [lower,cost]; omega

attribute [local irreducible] normalization many
theorem lower_sem (l : Fin 3) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M) :
    let t := semXIR I (lower l) s
    X.Inv t.M ∧ (∀ i < 16*Basis.dim l,
      rdE2 t.M (Basis.lowBase+2*i) = interleaved l T i) ∧
    ∀ z, regs ≤ z → (z < Basis.lowBase ∨ Basis.slot l 32 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (normalization l) s
  obtain ⟨ha,data,fr⟩ := normalization_sem l T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hb,out,keep⟩ := many_sem (low_valid l) I a ha size 32 le_rfl
  rw [lower,semXIR_seq]
  refine ⟨hb,?_,?_⟩
  · intro i hi
    have read (k : Nat) (hk : k < 2) :
        rdK (semXIR I (many (lowColumn l) 32) a).M (Basis.lowBase+2*i+k) =
          gridValue l (decoded l T) (2*(i%16)+k) (i/16) := by
      have lui : 2*(i%16)+k < 32 := by omega
      have hu : i/16 < Basis.dim l := by omega
      have eq := out _ lui _ hu
      simp only [Transfer.address,lowColumn,value,origin,one_mul,Bool.false_eq_true,ite_false] at eq
      rw [show Basis.lowBase+(2*(i%16)+k)+32*(i/16) = Basis.lowBase+2*i+k by omega] at eq
      rw [← data _ lui _ hu]
      unfold rdK
      rw [eq]
    exact congrArg₂ (fun x y : K => (⟨x,y⟩ : E2)) (read 0 (by decide)) (read 1 (by decide))
  · intro z hr ho
    have lim : Basis.lowBase+32+32*Basis.dim l ≤ Basis.tableBase := by fin_cases l <;> decide
    have le : Basis.tableBase ≤ Basis.slot l 32 := by fin_cases l <;> decide
    refine (keep z hr ?_).trans (fr z hr (by omega))
    intro i hi j hj
    simp only [Transfer.address,lowColumn]
    omega

end
end Packed674.Machine

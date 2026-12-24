import PackedExtInput

namespace Packed674.Machine
open Lvm6.CompactB Lvm6.CombinedCert Lvm.Nb
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def readHigh (l : Fin 3) : XIR :=
  cpsIR (tapeRange (highOffset l/8) (highBase l) (2*highCount l))

theorem readHigh_static (l : Fin 3) (t : Nat) :
    SafeStage (readHigh l) ∧ hasOut (readHigh l) = false ∧
    sizeIR (readHigh l) ≤ 5548 ∧ cost (readHigh l) t ≤ 5548 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> fin_cases l <;> decide

theorem input_limb (c : Digest) (pi : Proof) (L : Log) (j : Nat) (hj : 8*j+8 ≤ pi.size) :
    (crTape c pi L).getD (5+j) 0 = toWord (Layer.little pi (8*j) 8) := by
  rw [crTape,getD_toArray,tape_getD_proof c pi L (by omega),← List.getD_eq_getElem _ 0,
    cr_pk_getD',Layer.row_le _ _ hj,DomainLog.le8 _ _ hj]

theorem readHigh_sem (l : Fin 3) (c : Digest) (pi : Proof) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : highOffset l + 16 * highCount l ≤ pi.size) :
    let t := semXIR (crTape c pi L) (readHigh l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) =
      (readE pi (highOffset l+16*i)).toE2) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  have room : highBase l + 2*highCount l ≤ XB.mem6B := by fin_cases l <;> decide
  have align : highOffset l % 8 = 0 := by fin_cases l <;> decide
  obtain ⟨inv,out,frame⟩ := tapeRange_sem (crTape c pi L) s hs (highOffset l/8) (highBase l)
    (2*highCount l) (by fin_cases l <;> decide) (room.trans hz) (room.trans (by decide))
    (by fin_cases l <;> decide)
  refine ⟨inv,?_,frame⟩
  intro i hi
  unfold readHigh Lvm6.X.rdE2 rdK
  rw [Nat.add_assoc (highBase l),out _ (by omega),out _ (by omega),
    Nat.add_assoc 5,Nat.add_assoc 5,input_limb _ _ _ _ (by omega),input_limb _ _ _ _ (by omega),
    show 8*(highOffset l/8+2*i) = highOffset l+16*i by omega,
    show 8*(highOffset l/8+(2*i+1)) = highOffset l+16*i+8 by omega]
  rfl

end Packed674.Machine

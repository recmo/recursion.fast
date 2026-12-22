import PackedExtRead
import PackedBEEPBridge

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

theorem little_slice (pi : Proof) (a b j : Nat) (len : b ≤ pi.size) (bound : a+j+8 ≤ b) :
    Layer.little (pi.extract a b) j 8 = Layer.little pi (a+j) 8 := by
  have inside : j+8 ≤ (pi.extract a b).size := by rw [ByteArray.size_extract]; omega
  rw [Layer.row_le _ _ inside,Layer.row_le pi _ (by omega),DomainLog.le8 _ _ inside,
    DomainLog.le8 pi _ (by omega),ByteArray.data_extract,Array.toList_extract,
    List.extract_eq_take_drop,List.drop_take,List.drop_drop,List.take_take,min_eq_left (by omega)]

theorem readE_slice (pi : Proof) (a b j : Nat) (len : b ≤ pi.size) (bound : a+j+16 ≤ b) :
    readE (pi.extract a b) j = readE pi (a+j) := by
  unfold readE
  rw [little_slice pi a b j len (by omega),little_slice pi a b (j+8) len (by omega),Nat.add_assoc]

structure HighBytes (l : Fin 3) (pi : Proof) (p : Array FE2) : Prop where
  len : highOffset l + 16 * highCount l ≤ pi.size
  data : ∀ i < highCount l, (readE pi (highOffset l + 16*i)).toE2 = highE p i

theorem high_bytes (l : Fin 3) (pi : Proof) (a n : Nat)
    (len : a+16*n ≤ pi.size) (offset : a = highOffset l) (count : n = highCount l) :
    HighBytes l pi (Array.ofFn fun i : Fin n => readE (pi.extract a (a+16*n)) (16*i.val)) := by
  subst a n
  refine ⟨len,?_⟩
  intro i hi
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn]
  simp only [readE_slice pi (highOffset l) _ (16*i) len (by omega)]

theorem HighBytes.read {l : Fin 3} {pi : Proof} {p : Array FE2} (h : HighBytes l pi p)
    (c : Digest) (L : Log) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c pi L) (readHigh l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := readHigh_sem l c pi L s hs hz h.len
  exact ⟨inv,fun i hi => (out i hi).trans (h.data i hi),frame⟩

end Packed674.Machine

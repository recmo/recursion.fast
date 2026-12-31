import PrivateTape
import ExtractOpening76Layout

namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000


theorem tape_eq (pi : Proof) :
    tape pi = concatBytes ((fields (short pi)).map (PrivatePrefix.plan14.read pi)) := by
  have aux (xs : List Slot) (acc : ByteArray) :
      xs.foldl (fun a slot => a ++ PrivatePrefix.plan14.read pi slot) acc =
      acc ++ concatBytes (xs.map (PrivatePrefix.plan14.read pi)) := by
    induction xs generalizing acc with
    | nil => simp [concatBytes]
    | cons h t ih =>
      rw [List.foldl_cons,ih,ByteArray.append_assoc]
      rfl
  rw [tape,PrivatePrefix.appendSlot_eq,aux,ByteArray.empty_append]

theorem tape_size (pi : Proof) : (tape pi).size = 14056 := by
  have aux (xs : List Slot) : (concatBytes (xs.map (PrivatePrefix.plan14.read pi))).size = 8 * xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (PrivatePrefix.plan14.read pi x ++ concatBytes (xs.map (PrivatePrefix.plan14.read pi))).size = _
      rw [ByteArray.size_append,PrivatePrefix.read_size,ih,List.length_cons]; omega
  rw [tape_eq,aux,lengths]

def bare (pi : Proof) := pi.extract 0 (pi.size-59)

theorem bits_bare (pi : Proof) (len : 19638 ≤ pi.size) (off n : Nat)
    (bound : off ≤ 8*13800) :
    extractBitsNat (bare pi) off n = extractBitsNat pi off n := by
  have eq (i : Nat) (hi : i < 14000) : byteNatD (bare pi) i = byteNatD pi i := by
    have h : i < (bare pi).size := by rw [bare,ByteArray.size_extract]; omega
    rw [byteNatD,dite_eq_left h,byteNatD,dite_eq_left (show i < pi.size by omega)]
    unfold bare at *
    rw [ByteArray.getElem_extract]
    simp
  have word (i : Nat) (hi : i < 13980) : getLE64Nat (bare pi) i = getLE64Nat pi i := by
    simp only [getLE64Nat,eq i (by omega),eq (i+1) (by omega),eq (i+2) (by omega),eq (i+3) (by omega),
      eq (i+4) (by omega),eq (i+5) (by omega),eq (i+6) (by omega),eq (i+7) (by omega)]
  simp only [extractBitsNat,word (8*(off/64)) (by omega),word (8*(off/64+1)) (by omega)]

theorem tape_bare (pi : Proof) (len : 19638 ≤ pi.size) : tape (bare pi) = tape pi := by
  have eq : short (bare pi) = short pi := by rw [short,short,bits_bare pi len _ _ (by decide)]
  rw [tape_eq,tape_eq,eq]
  apply congrArg concatBytes
  refine List.map_congr_left fun s hs => ?_
  have good : (fields (short pi)).all (fun t => decide (t.1 ≤ 8*13800)) = true := by
    generalize short pi = b
    cases b <;> decide +kernel
  have bound : s.1 ≤ 8*13800 := of_decide_eq_true (List.all_eq_true.mp good s hs)
  simp only [SharedPlan.read,inflateWord,bits_bare pi len s.1 _ bound,
    bits_bare pi len 55 _ (by decide),bits_bare pi len (64*PrivatePrefix.plan14.word) _ (by decide)]

attribute [local irreducible] fields

theorem plan_words (c : Digest) (p : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 1757 ≤ s.M.size)
    {j : Nat} (hj : j < 1757) :
    let v := semXIR (extractorInput c p L).toArray (plan (short p)).code s
    rd v.M (denseBase+j) = (packBytes (tape p).data.toList).getD j 0 := by
  rw [alignedWord _ (by rw [tape_size]; omega),tape_eq,
    extract_slots _ (PrivatePrefix.read_size p) _ (by rw [lengths]; exact hj)]
  exact (plan (short p)).read_word c p L s hp hs hz hj

theorem plan_frame (b : Bool) (I : Array Word) (s : St)
    (hs : Inv s.M) (hz : denseBase + 1757 ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hn : z < denseBase ∨ denseBase + 1757 ≤ z) :
    rd (semXIR I (plan b).code s).M z = rd s.M z := by
  rw [SharedPlan.code,semXIR_seq]
  let t := semXIR I (recoverList (fields b).zipIdx) s
  have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
  have fit : sharedAddr < t.M.size := by unfold t; rw [size_sem]; unfold sharedAddr; omega
  refine ((patchShared_sem 461 (by decide) I t ht fit).2 z hr (by unfold sharedAddr; omega)).trans ?_
  apply recoverList_other I (fields b).zipIdx s hs ((plan b).fits _ hz) z hr
  intro e he
  rw [List.mem_zipIdx_iff_getElem?] at he
  have hi := (List.getElem?_eq_some_iff.mp he).1
  rw [lengths] at hi
  omega

end Packed674.Columns14.PublicPrefix

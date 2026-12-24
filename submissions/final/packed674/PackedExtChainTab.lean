import PackedExtChainScan
import PackedFrontPrefix

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 20000

abbrev Span := Nat × Nat

def draws (a n k : Nat) : List Span := (a,n) :: List.replicate k (a+n,0)

def four (a : Nat) : List Span :=
  draws a 168 5 ++ draws (a+168) 200 4 ++ draws (a+368) 216 3 ++ draws (a+584) 232 1

def bridge (a extra rows : Nat) : List Span :=
  draws a 104 29 ++ [(a+104,96)] ++ draws (a+200) 8 extra ++ [(a+208,rows+8)]

def frontSpans := msgsAux [] Front.schedule 976 96

def initialSpans : List Span := [(0,0),(0,840)] ++ draws 840 40 29

def schedule : List Span := initialSpans ++ frontSpans ++ [(7392,56)] ++
  four 7448 ++ bridge 8264 3 4608 ++ four 13088 ++ bridge 13904 2 3328 ++ four 17448

def validSpan (m : Span) : Prop := m.1 % 8 = 0 ∧ m.2 % 8 = 0 ∧ m.1+m.2 ≤ 18264
instance (m : Span) : Decidable (validSpan m) := by unfold validSpan; infer_instance

theorem lengths : frontSpans.length = 181 ∧ schedule.length = 336 := by decide +kernel
theorem aligned : schedule.all (fun m => decide (validSpan m)) := by decide +kernel

attribute [local irreducible] schedule

def span (p : Nat) := schedule.getD p (0,0)

theorem span_valid (p : Nat) : validSpan (span p) := by
  unfold span
  by_cases h : p < schedule.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp aligned _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

def piece (v : Proof) (m : Span) := v.extract m.1 (m.1+m.2)

def target (v : Proof) (p : Nat) (st : Digest) :=
  if p = 0 then V.q0Q else digestBytes st ++ piece v (span p)

def replayEntry (p : Nat) : List Word :=
  [toWord (32+(span p).2),toWord (5+(span p).1/8),0,0]

def replayTab : List Word := (List.range 337).flatMap replayEntry

theorem replayEntry_length (p : Nat) : (replayEntry p).length = 4 := rfl

theorem replayTab_length : replayTab.length = 1348 := by
  have h : ∀ n : Nat, ((List.range n).flatMap replayEntry).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [replayEntry_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_comm _ _
  exact h 337

theorem replayTab_spec (c : Digest) (v : Proof) (L : Log) (hv : 18264 ≤ v.size) :
    TabW (crTape c v L) (target v) 336 replayTab := by
  refine ⟨replayTab_length,fun p hp hpN => ?_⟩
  have addr := getD_flatMap4 replayEntry replayEntry_length 337 p 1 (by omega) (by decide)
  change replayTab.getD (4*p+1) 0 = toWord (5 + (span p).1 / 8) at addr
  obtain ⟨a,b,e⟩ := span_valid p
  rw [addr, toNat_toWord (by omega)]
  refine ⟨by omega, fun hlt st => ?_⟩
  have len := getD_flatMap4 replayEntry replayEntry_length 337 p 0 (by omega) (by decide)
  change replayTab.getD (4*p) 0 = toWord (32 + (span p).2) at len
  have sz : (target v p st).size = 32 + (span p).2 := by
    rw [target, ite_eq_right hp.ne', ByteArray.size_append,
      show (digestBytes st).size = 32 from st.size_toArray,piece,extract_size v (e.trans hv)]
  rw [len,sz]
  refine ⟨rfl, by omega,fun j hj => ?_⟩
  rw [target,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append,
    show (digestBytes st).data.toList = st.toList from rfl,packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · have eq : piece v (span p) =
        v.extract (8*((span p).1/8)) (8*((span p).1/8)+8*((span p).2/8)) := by
      unfold piece; congr 1 <;> omega
    rw [crTape,getD_toArray,Nat.add_assoc,tape_getD_proof c v L (by omega),
      ← List.getD_eq_getElem _ 0,eq,extract_words v (by omega) (by omega)]

end Packed674.Machine.Chain

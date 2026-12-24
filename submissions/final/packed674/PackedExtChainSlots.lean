import PackedExtChainBits
import PackedFrontPrefix

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Packed674.Front
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 24000

abbrev Slot := Nat × Nat
def raw (start n : Nat) : List Slot :=
  (List.range n).map fun i => (64 * (start+i),64)

-- Slot 164 straddles the two nonce fragments. Recover its two low bits
-- with the other words and add the five high bits afterwards.
def nonce (bit n : Nat) : Slot :=
  if bit+n ≤ 48 then (8+bit,n)
  else if 48 ≤ bit then (8*6104+(bit-48),n) else (54,2)

def unpack (π : Proof) (s : Slot) : ByteArray :=
  if s = (54,2) then putLE64 (extractBitsNat π 54 2 + 4 * extractBitsNat π (8*6104) 5)
    else inflateWord π s

def bodySlots : List Slot → Nat → Nat → List Slot
  | [],_,_ => []
  | (tag,n)::tail,w,bit =>
    if tag = 0 then raw w n ++ bodySlots tail (w+n) bit
    else nonce bit n :: bodySlots tail w (bit+n)

def validBody : List Slot → Nat → Nat → Bool
  | [],w,bit => decide (w = 763 ∧ bit = 1002)
  | (tag,n)::tail,w,bit =>
    if tag = 0 then decide (w+n ≤ 763) && validBody tail (w+n) bit
    else decide (n < 64 ∧ bit+n ≤ 1008 ∧
      (bit+n ≤ 48 ∨ 48 ≤ bit ∨ bit = 46 ∧ n = 7) ∧ (bit = 46 → n = 7)) &&
      validBody tail w (bit+n)

def bodySpec := (frontSpec.extract 6 268).toList
def headerSlots : List Slot := [(216173015878495315,65),(1,65),(131072,65)] ++ raw 1 102
def slots := headerSlots ++ raw 778 17 ++ bodySlots bodySpec 103 0 ++ raw 795 1359

theorem body_valid : validBody bodySpec 103 0 := by decide +kernel
theorem slots_length : slots.length = Dense.denseWordsB := by decide +kernel
theorem slots_good : slots.all (fun s => decide
    ((s.2 = 65 ∧ s.1 < 2 ^ 64) ∨ (s.2 ≤ 64 ∧ s.1 + s.2 ≤ 8*shortFrontBytes))) := by
  decide +kernel
theorem slots_split : slots[164]? = some (54,2) ∧
    (slots.take 164 ++ slots.drop 165).contains (54,2) = false := by decide +kernel

theorem nonce_eq (π : Proof) (hp : 6224 ≤ π.size)
    (bit width : Nat) (hw : width < 64) (fit : bit + width ≤ 1008)
    (aligned : bit + width ≤ 48 ∨ 48 ≤ bit ∨ bit = 46 ∧ width = 7)
    (split : bit = 46 → width = 7) :
    unpack π (nonce bit width) = putLE64 (extractBitsU64 (stream π) bit width).toNat := by
  rw [extractBitsU64_toNat _ _ _ hw,extract_stream π hp _ _ (by omega) fit aligned]
  unfold nonce
  split
  next h =>
    have ne : (8+bit,width) ≠ (54,2) := by simp; omega
    simp only [unpack,ite_eq_right ne,inflateWord,ite_eq_right (by omega : width ≠ 65)]
  next h =>
    split
    next h' =>
      have ne : (8*6104+(bit-48),width) ≠ (54,2) := by simp; omega
      simp only [unpack,ite_eq_right ne,inflateWord,ite_eq_right (by omega : width ≠ 65)]
    next => simp [unpack]

theorem dataRun_eq (p : ByteArray) (wStart count : Nat) (h : 8 * (wStart + count) ≤ p.size) :
    concatBytes (((List.range count).map fun i => (64 * (wStart + i), 64)).map (inflateWord p)) =
      p.extract (8 * wStart) (8 * wStart + 8 * count) := by
  induction count generalizing wStart with
  | zero =>
    simp [concatBytes]
  | succ count ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_cons]
    have hmap : ((List.range count).map (· + 1)).map (fun i => (64 * (wStart + i), 64)) =
        (List.range count).map (fun i => (64 * (wStart + 1 + i), 64)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      congr 1; omega
    rw [hmap]
    change inflateWord p (64 * (wStart + 0), 64) ++
      concatBytes (((List.range count).map (fun i => (64 * (wStart + 1 + i), 64))).map (inflateWord p)) = _
    rw [Nat.add_zero, ih (wStart + 1) (by omega), inflateWord_aligned64 p wStart (by omega)]
    rw [show 8 * (wStart + 1) = 8 * wStart + 8 by omega, ByteArray.extract_append_extract]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1; omega

theorem raw_eq (π : Proof) (w count : Nat) (h : 8*(w+count) ≤ π.size) :
    concatBytes ((raw w count).map (unpack π)) = π.extract (8*w) (8*w+8*count) := by
  rw [← dataRun_eq π w count h]
  apply congrArg concatBytes
  unfold raw
  apply List.map_congr_left
  intro s hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact ite_eq_right (by simp)

end Packed674.Machine.Chain

import ExtractOpening76Fill

namespace Packed674.Columns14.PublicPrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine Machine.Chain Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048


structure Holds (M : Mem) (start n : Nat) (p : Proof) : Prop where
  len : p.size = 8*n
  read : ∀ i < n, rd M (start+i) = (packBytes p.data.toList).getD i 0

theorem Holds.join {M : Mem} {start n m : Nat} {p q : Proof}
    (a : Holds M start n p) (b : Holds M (start+n) m q) :
    Holds M start (n+m) (p++q) := by
  have hp := a.len
  have hq := b.len
  have len : (p++q).size = 8*(n+m) := by rw [ByteArray.size_append,hp,hq]; omega
  refine ⟨len,fun i hi => ?_⟩
  rw [alignedWord _ (by omega)]
  by_cases small : i < n
  · rw [a.read i small,alignedWord _ (by omega),ByteArray.extract_append_left_exact _ _ _ _ (by omega)]
  · rw [ByteArray.extract_append_right_exact _ _ _ _ (by omega),hp,
      show 8*i-8*n = 8*(i-n) by omega,show 8*i+8-8*n = 8*(i-n)+8 by omega,
      show start+i = start+n+(i-n) by omega,b.read (i-n) (by omega),alignedWord _ (by omega)]

theorem Holds.keep {M N : Mem} {start n : Nat} {p : Proof}
    (a : Holds M start n p) (f : ∀ i < n, rd N (start+i) = rd M (start+i)) :
    Holds N start n p := ⟨a.len,fun i hi => (f i hi).trans (a.read i hi)⟩

def pad : Proof := ⟨Array.replicate 2136 0⟩
theorem pad_size : pad.size = 2136 := by simp [pad,ByteArray.size]
def blanks := packBytes pad.data.toList
theorem blanks_length : blanks.length = 267 := by
  rw [blanks,packBytes_length,Array.length_toList,ByteArray.size_data,pad_size]

attribute [local irreducible] blanks

def padCode := storesIR (denseBase+1757) blanks

theorem pad_static : WF padCode ∧ NoLoopT padCode ∧ hasOut padCode = false ∧
    sizeIR padCode ≤ 2700 ∧ ∀ t, cost padCode t ≤ 2700 := by
  have no : ∀ b ws, hasOut (storesIR b ws) = false := by
    intro b ws
    induction ws generalizing b with
    | nil => rfl
    | cons h t ih => simp [storesIR,hasOut,ih]
  exact ⟨wf_storesIR ..,noLoopT_storesIR ..,no ..,by rw [padCode,size_storesIR,blanks_length]; decide,
    fun t => by rw [padCode,cost_storesIR,blanks_length]; decide⟩

theorem pad_read (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR I padCode s
    Holds t.M (denseBase+1757) 267 pad ∧
    ∀ z, regs ≤ z → (z < denseBase+1757 ∨ denseBase+2024 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨d,f,_⟩ := storesIR_sem I blanks (denseBase+1757) s hs (by decide)
    (le_trans (by rw [blanks_length]; decide) hz) (by rw [blanks_length]; decide)
  rw [blanks_length] at d f
  refine ⟨⟨pad_size,fun j hj => ?_⟩,?_⟩
  · rw [← show blanks = packBytes pad.data.toList by rw [blanks]]
    exact d j hj
  · intro z hr h
    have := show cTmp < regs ∧ rAd4 < regs ∧ rKd < regs by decide
    exact f z (by omega) (by omega) (by omega) h

def beginning (c : Digest) (p : Proof) := _root_.Trial.Entry.seed true c (tail59 p) ++ ByteArray.mk #[0]

theorem beginning_size (c : Digest) {p : Proof} (h : 19638 ≤ p.size) :
    (beginning c p).size = 128 := by
  rw [beginning,_root_.Trial.Entry.seed,ByteArray.size_append,ByteArray.size_append,
    ByteArray.size_append,Internal.digest_size,tail_size h]
  rfl

theorem beginning_words (c : Digest) (p : Proof) (h : 19638 ≤ p.size) (j : Nat)
    (hj : 0 < j) (high : j < 8) :
    (packBytes (beginning c p).data.toList).getD (8+j) 0 =
      toWord (_root_.Trial.number (tail59 p) / 2^(bit j) % 2^(width j)) := by
  let header := "WHIR-P76-R14".toUTF8 ++
    ByteArray.mk #[83,108,118,109,54,0,0,3,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0] ++ digestBytes c
  have hdr : header.size = 68 := by rw [show header = _ ++ digestBytes c from rfl,ByteArray.size_append,Internal.digest_size]; rfl
  have small : ofLE header.data.toList < 2^544 := by
    have bound := ofLE_lt header.data.toList
    rw [Array.length_toList,ByteArray.size_data,hdr] at bound
    exact bound
  have bound : ofLE (tail59 p).data.toList < 2^472 := by
    have b := ofLE_lt (tail59 p).data.toList
    rw [Array.length_toList,ByteArray.size_data,tail_size h] at b
    exact b
  have head : ofLE (beginning c p).data.toList =
      ofLE header.data.toList + 2^544 * ofLE (tail59 p).data.toList := by
    change ofLE (header ++ tail59 p ++ ByteArray.mk #[0]).data.toList = _
    rw [ByteArray.data_append,Array.toList_append,ofLE_concat,ByteArray.data_append,Array.toList_append,
      ofLE_concat,Array.length_toList,ByteArray.size_data,hdr]
    rw [show ofLE (#[0] : Array UInt8).toList = 0 by rfl,mul_zero,add_zero]
    rfl
  apply BitVec.eq_of_toNat_eq
  have le : 2^(width j) ≤ (2:Nat)^64 := Nat.pow_le_pow_right (by decide)
    (by unfold width; split_ifs <;> decide)
  rw [pack_at _ _ (by rw [beginning_size c h]; omega),head,number_le,
    toNat_toWord ((Nat.mod_lt _ (show 0 < 2^(width j) by positivity)).trans_le le)]
  interval_cases j <;> norm_num [bit,width] <;> omega

end Packed674.Columns14.PublicPrefix

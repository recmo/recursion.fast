import PackedBundle0353
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Packed674.Front
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

private def stepFront (π : Proof) (x : Slot) (s : UnpackState) : Option (ForInStep UnpackState) :=
  match x with
  | (tag,n) =>
    if tag == 0 then
      pure (.yield (s.1 ++ π.extract s.2.1 (s.2.1+8*n),s.2.1+8*n,s.2.2))
    else do
      guard (tag = 3)
      pure (.yield (pushU64LE s.1 (extractBitsU64 (stream π) s.2.2 n),s.2.1,s.2.2+n))

private theorem expand_split (π : Proof) :
    expand π = (do
      guard (π.size ≥ packedSize)
      guard (π[0]! == 83 && π[7]! == 3 && π[packedSize-3]! < 32 &&
        π[packedSize-2]! == 0 && π[packedSize-1]! == 0)
      let s ← forIn unaryBody (frontHeader π,824,0) (stepFront π)
      guard (s.2.1 = dataEnd ∧ s.2.2 = 989 ∧ s.1.size = logicalSize)
      pure s.1) := by rfl

private theorem eq_loop {π ρ : Proof} (he : ∀ a b, b ≤ 6208 → π.extract a b = ρ.extract a b)
    (xs : List Slot) (w bit : Nat) (out : ByteArray) (ok : validBody xs w bit) :
    forIn xs (out,8*w,bit) (stepFront π) = forIn xs (out,8*w,bit) (stepFront ρ) := by
  have st : stream π = stream ρ := by
    rw [stream,stream,he 1 7 (by decide),he 6088 6208 (by decide)]
  induction xs generalizing w bit out with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨tag,n⟩ := x
    rw [List.forIn_cons,List.forIn_cons]
    simp only [validBody] at ok
    by_cases h : tag = 0
    · simp only [ite_eq_left h,Bool.and_eq_true,decide_eq_true_eq] at ok
      simp only [stepFront,h,beq_self_eq_true,ite_true,he (8*w) (8*(w+n)) (by omega),
        show 8*w+8*n = 8*(w+n) by omega]
      exact ih (w+n) bit _ ok.2
    · simp only [ite_eq_right h,Bool.and_eq_true,decide_eq_true_eq] at ok
      simp only [stepFront,beq_iff_eq,ite_eq_right h,st]
      by_cases good : tag = 3
      · simp only [guard,ite_eq_left good]
        exact ih w (bit+n) _ ok.2
      · simp [guard,good]

theorem expand_prefix_congr (π ρ : Proof) (hp : 6208 ≤ π.size) (hr : 6208 ≤ ρ.size)
    (eq : π.extract 0 6208 = ρ.extract 0 6208) : expand π = expand ρ := by
  have he (a b : Nat) (hb : b ≤ 6208) : π.extract a b = ρ.extract a b := by
    have := congrArg (fun p : ByteArray => p.extract a b) eq
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left hb] using this
  have atEq (i : Nat) (hi : i < 6208) : π[i]! = ρ[i]! := by
    have := congrArg (fun p : ByteArray => p[i]!) eq
    simp only [getElem!_pos (π.extract 0 6208) i (by rw [ByteArray.size_extract]; omega),
      getElem!_pos (ρ.extract 0 6208) i (by rw [ByteArray.size_extract]; omega),
      ByteArray.getElem_eq_getElem_data,ByteArray.data_extract,Array.getElem_extract,Nat.zero_add] at this
    rw [getElem!_pos π i (by omega),getElem!_pos ρ i (by omega)]
    exact this
  have hlo : frontHeader π = frontHeader ρ := by
    unfold frontHeader
    rw [he 8 824 (by decide)]
  have hs : forIn unaryBody (frontHeader ρ,824,0) (stepFront π) =
      forIn unaryBody (frontHeader ρ,824,0) (stepFront ρ) := by
    rw [←Array.forIn_toList,←Array.forIn_toList]
    exact eq_loop he bodySpec 103 0 _ body_valid
  simp only [expand_split,packedSize,atEq 0 (by decide),atEq 7 (by decide),
    atEq (6208-3) (by decide),atEq (6208-2) (by decide),atEq (6208-1) (by decide),
    hlo,hs,show (π.size ≥ 6208) = True from propext (iff_true_intro hp),
    show (ρ.size ≥ 6208) = True from propext (iff_true_intro hr)]
  rfl
end Packed674.Machine.Chain

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced

theorem sparse_front (π : Proof) (hp : 17248 ≤ π.size) :
    Front.expand π = Front.expand (sparseRestore π) := by
  obtain ⟨len,_,_⟩ := sparse_sizes π hp
  apply expand_prefix_congr π _ (by omega) ((by decide : 6208 ≤ 17248).trans (sparse_min π hp))
  rw [sparseRestore,ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append,ByteArray.size_append,len]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append,len]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ len.ge]
  conv => rhs; arg 3; rw [← len]
  rw [ByteArray.extract_zero_size]
end Packed674.Machine.Chain

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

private def copyEnd (π : Proof) (out : ByteArray) (a b : Nat) :=
  π.copySlice a out out.size (b-a) false

private theorem copyEnd_eq (π : Proof) (out : ByteArray) (a b : Nat) :
    copyEnd π out a b = out ++ π.extract a b := by
  rw [copyEnd,ByteArray.copySlice_eq_append,ByteArray.extract_zero_size,
    ByteArray.size_data,ByteArray.size_data,ByteArray.extract_add_left,ByteArray.append_empty]
  by_cases le : a ≤ b
  · rw [Nat.add_sub_of_le le]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.add_zero,ByteArray.extract_same,
      ByteArray.extract_eq_empty_iff.mpr (by omega : min b π.size ≤ a)]

private def zeroRowTail := concatBytes (List.replicate 8 (putLE64 0))

private def emitPiece (π : Proof) (out : ByteArray) (s : PieceSpec) : ByteArray :=
  if s.2.1 = 64 then copyEnd π out (8*s.1) (8*s.1 + 8*s.2.2)
  else if s = (0,65,8) then out ++ zeroRowTail
  else if s.2.2 = 1 ∧ s.2.1 < 64 ∧ (s.1,s.2.1) ≠ (54,2) then
    pushU64LE out (extractBitsU64 π s.1 s.2.1)
  else out ++ pieceBytes π s

private theorem emit_eq (π : Proof) (out : ByteArray) (s : PieceSpec) :
    emitPiece π out s = out ++ pieceBytes π s := by
  unfold emitPiece
  split
  next h => rw [copyEnd_eq,pieceBytes,ite_eq_left h]
  next h =>
    split
    next hz => subst s; rfl
    next =>
      split
      next hn =>
        obtain ⟨len,hw,ne⟩ := hn
        rw [pushU64LE_eq,extractBitsU64_toNat _ _ _ hw,pieceBytes,ite_eq_right h,
          pieceSlots,ite_eq_right h,len]
        change _ = out ++ (unpack π (s.1,s.2.1) ++ ByteArray.empty)
        rw [ByteArray.append_empty,unpack,ite_eq_right ne,inflateWord]
        simp only [ite_eq_right (by omega : s.2.1 ≠ 65)]
      next => rfl

private theorem emit_all (π : Proof) (out : ByteArray) (xs : List PieceSpec) :
    xs.foldl (emitPiece π) out = out ++ sparseBytes π xs := by
  induction xs generalizing out with
  | nil => simp [sparseBytes,concatBytes]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,emit_eq,ByteArray.append_assoc]
    rfl

private def copyAll (π : Proof) (out : ByteArray) (xs : List Nat) (a b : Nat → Nat) :=
  xs.foldl (fun acc x => copyEnd π acc (a x) (b x)) out

private theorem copy_all (π : Proof) (out : ByteArray) (xs : List Nat) (a b : Nat → Nat) :
    copyAll π out xs a b = out ++ concatBytes (xs.map fun x => π.extract (a x) (b x)) := by
  induction xs generalizing out with
  | nil => simp [copyAll,concatBytes]
  | cons x xs ih =>
    change copyAll π (copyEnd π out (a x) (b x)) xs a b = _
    rw [ih,copyEnd_eq,ByteArray.append_assoc]
    rfl

private def copySpill (π : Proof) (out : ByteArray) :=
  let slots := [6240,6392,6560,6760,6976,7208,7312,7416,11776,11944,12144,12360,
    12592,12696,12800,15880,16048,16248,16464,16696,18816]
  let out := copyAll π out slots id (fun p => p+8)
  let out := copyEnd π out 7664 7680
  copyAll π out (List.range 16) (fun i => 7872+256*i) (fun i => 7936+256*i)

private theorem copy_spill (π : Proof) (out : ByteArray) :
    copySpill π out = out ++ sparseSpill π := by
  simp only [copySpill,copy_all,copyEnd_eq,sparseSpill,id_eq,ByteArray.append_assoc]

def sparseRestoreFast (π : Proof) :=
  let out := copyEnd π (ByteArray.emptyWithCapacity (π.size+1208)) 0 6208
  let out := sparseSeed.foldl (emitPiece π) out
  let out := sparseDisk.foldl (emitPiece π) out
  let out := copyEnd π out 17248 18816
  let out := pushU64LE out (extractBitsU64 π (8*7616+352) 32)
  let out := copyEnd π out 18824 π.size
  copySpill π out

theorem sparseRestoreFast_eq (π : Proof) : sparseRestoreFast π = sparseRestore π := by
  have empty : ByteArray.emptyWithCapacity (π.size+1208) = ByteArray.empty := rfl
  have last : putLE64 (extractBitsNat π (8*7616+352) 32) = unpack π (8*7616+352,32) := rfl
  simp only [sparseRestoreFast,copy_spill,copyEnd_eq,emit_all,pushU64LE_eq,
    extractBitsU64_toNat _ _ _ (by decide : 32 < 64),empty,ByteArray.empty_append,last,
    sparseRestore,sparseTail,ByteArray.append_assoc]

end Packed674.Machine.Chain

namespace Packed674.Machine
open RecursionFast
set_option autoImplicit false

def sparseCheckFast (π logical : Proof) : Bool :=
  decide (21224 ≤ π.size) &&
  (List.finRange 3).all fun k =>
    (π.extract (rootOffset k) (rootOffset k+32) ==
      logical.extract (rootOffset k) (rootOffset k+32)) &&
    (π.extract (highOffset k) (highOffset k+16*highCount k) ==
      logical.extract (highOffset k) (highOffset k+16*highCount k))

theorem sparse_checked_fast (π : Proof) (h : sparseCheckFast π (Chain.sparseRestore π) = true) : SparseInput π := by
  simp only [sparseCheckFast,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1,Chain.sparse_front π ((by decide : 17248 ≤ 21224).trans h.1),fun k => (h.2 k (List.mem_finRange k)).1,
    fun k => (h.2 k (List.mem_finRange k)).2⟩

end Packed674.Machine

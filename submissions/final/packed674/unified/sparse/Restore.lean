def pieceBytes (π : Proof) (s : PieceSpec) : ByteArray :=
  if s.2.1 = 64 then π.extract (8*s.1) (8*s.1+8*s.2.2)
  else concatBytes ((pieceSlots s).map (unpack π))

def sparseBytes (π : Proof) (xs : List PieceSpec) :=
  concatBytes (xs.map (pieceBytes π))

def sparseFits (s : PieceSpec) := decide (s.2.1 = 64 → 8*(s.1+s.2.2) ≤ 17248)

theorem sparse_eq (π : Proof) (hp : 17248 ≤ π.size) (xs : List PieceSpec)
    (ok : xs.all sparseFits) :
    concatBytes ((xs.flatMap pieceSlots).map (unpack π)) = sparseBytes π xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.flatMap_cons,List.map_append,concatBytes_append,ih ok.2]
    change _ = pieceBytes π s ++ sparseBytes π xs
    congr 1
    unfold pieceBytes
    split
    next h =>
      rw [pieceSlots,if_pos h,raw_eq π _ _ ((of_decide_eq_true ok.1 h).trans hp)]
    next => rfl

theorem sparseSeed_eq (π : Proof) (hp : 17248 ≤ π.size) :
    concatBytes ((sparseSeed.flatMap pieceSlots).map (unpack π)) = sparseBytes π sparseSeed :=
  sparse_eq π hp sparseSeed (by decide +kernel)

theorem sparseDisk_eq (π : Proof) (hp : 17248 ≤ π.size) :
    concatBytes ((sparseDisk.flatMap pieceSlots).map (unpack π)) = sparseBytes π sparseDisk :=
  sparse_eq π hp sparseDisk (by decide +kernel)

theorem sparse_size (π : Proof) (xs : List Slot) :
    (concatBytes (xs.map (unpack π))).size = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (unpack π x ++ concatBytes (xs.map (unpack π))).size = _
    have hx : (unpack π x).size = 8 := by
      unfold unpack; split
      · rfl
      · apply inflateWord_size
    rw [ByteArray.size_append,hx,ih,List.length_cons]; omega

def sparseSpill (π : Proof) :=
  let moved := [6240,6392,6560,6760,6976,7208,7312,7416,11776,11944,12144,12360,
    12592,12696,12800,15880,16048,16248,16464,16696,18816]
  concatBytes (moved.map fun p => π.extract p (p+8)) ++ π.extract 7664 7680 ++
    concatBytes ((List.range 16).map fun i => π.extract (7872+256*i) (7936+256*i))

def sparseTail (π : Proof) :=
  π.extract 17248 18816 ++ unpack π (8*7616+352,32) ++ π.extract 18824 π.size ++ sparseSpill π

def sparseRestore (π : Proof) :=
  π.extract 0 6208 ++ sparseBytes π sparseSeed ++ sparseBytes π sparseDisk ++ sparseTail π

theorem sparse_sizes (π : Proof) (hp : 17248 ≤ π.size) :
    (π.extract 0 6208).size = 6208 ∧ (sparseBytes π sparseSeed).size = 136 ∧
    (sparseBytes π sparseDisk).size = 10904 := by
  rw [ByteArray.size_extract,← sparseSeed_eq π hp,← sparseDisk_eq π hp,sparse_size,sparse_size]
  exact ⟨by omega,by decide +kernel⟩

theorem sparse_seed (π : Proof) (hp : 17248 ≤ π.size) :
    (sparseRestore π).extract 6208 6344 = sparseBytes π sparseSeed := by
  obtain ⟨ha,hb,_⟩ := sparse_sizes π hp
  have hc : (π.extract 0 6208 ++ sparseBytes π sparseSeed).size = 6344 := by
    rw [ByteArray.size_append,ha,hb]
  rw [sparseRestore,ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append,hc]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ hc.ge,
    ByteArray.extract_append_right_exact _ _ _ _ ha.le,ha]
  change (sparseBytes π sparseSeed).extract 0 136 = _
  rw [←hb,ByteArray.extract_zero_size]

theorem sparse_disk (π : Proof) (hp : 17248 ≤ π.size) :
    (sparseRestore π).extract 6344 17248 = sparseBytes π sparseDisk := by
  obtain ⟨ha,hb,hc⟩ := sparse_sizes π hp
  have hd : (π.extract 0 6208 ++ sparseBytes π sparseSeed).size = 6344 := by
    rw [ByteArray.size_append,ha,hb]
  have he : (π.extract 0 6208 ++ sparseBytes π sparseSeed ++ sparseBytes π sparseDisk).size = 17248 := by
    rw [ByteArray.size_append,hd,hc]
  rw [sparseRestore,ByteArray.extract_append_left_exact _ _ _ _ he.ge,
    ByteArray.extract_append_right_exact _ _ _ _ hd.le,hd]
  change (sparseBytes π sparseDisk).extract 0 10904 = _
  rw [←hc,ByteArray.extract_zero_size]

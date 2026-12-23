/-- (start word,64,count) copies words. All other widths repeat a slot. -/
abbrev PieceSpec := Nat × Nat × Nat
def pieceSlots (s : PieceSpec) : List Slot :=
  if s.2.1 = 64 then raw s.1 s.2.2 else List.replicate s.2.2 (s.1,s.2.1)

def sparseSeed : List PieceSpec := SEED_PLAN
def sparseDisk : List PieceSpec := BODY_PLAN

def slots := headerSlots ++ sparseSeed.flatMap pieceSlots ++ bodySlots bodySpec 103 0 ++
  sparseDisk.flatMap pieceSlots

import PackedBundle0037

namespace Packed674.Columns14.Internal
open Lvm
set_option autoImplicit false

def accStart := 245799
def widths : List Nat := [8,8,7,7,7,7]
def yUnit : FE2 := ⟨0,1⟩

-- Address table for the six multilinear product expansions.
structure Block where
  offset : Nat
  width : Nat
  addr : Array Nat

-- A nonzero mask is either a coordinate or a product. For a product m
-- there are m - 1 smaller nonzero masks, of which log2 m + 1 are
-- coordinates. Indexing directly avoids repeated array pushes in replay.
private def blockAt (off width start : Nat) : Block :=
  let addr := (List.range (2^width)).map fun m =>
    if m == 0 then 0
    else if m &&& (m-1) == 0 then accStart + 2*(off + m.log2)
    else accStart + 90 + 2*(start + (m - 2 - m.log2))
  ⟨off, width, ⟨addr⟩⟩

def blocks : Array Block :=
  ⟨[blockAt 0 8 0, blockAt 8 8 247, blockAt 16 7 494,
    blockAt 23 7 614, blockAt 30 7 734, blockAt 37 7 854]⟩

end Packed674.Columns14.Internal

import UnifiedLadder

namespace Packed674.Unified
open Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- 104 bytes of tag, statements and key, then C, D, root, accumulator
    (44 field coordinates and value), and a 32-byte parameter identifier. -/
def headerBytes := 104 + 3*32 + 45*16 + 32

def shape : Shape4 := { PLeaf4_t8 with
  M := 22, lanes := 194, gBatch := 17,
  levels := [⟨22,6,1552,27,8,16,0,21⟩, ⟨20,6,512,20,5,16,0,20⟩] }

/-- First commitment and two OOD points precede both reductions. The two
    slice claims use separate ring challenges and one batching challenge. -/
def schedule : List Item4 := shape.commitPart2 ++ shape.treePart ++
  spongePartD8 12 ++ typedPart2 ++ shape.ringPart true ++ shape.openPart2

/-- The length separation test groups chain and Merkle queries by kind.
    Signed replay instead sees the paths at each opening, before later draws. -/
def wireLengths (levels : List Lev4) : List Item4 → ℕ → List ℕ
  | [], _ => []
  | .E k :: rest, b => wireLengths levels rest (b + 16*k)
  | .K k :: rest, b => wireLengths levels rest (b + 8*k)
  | .D 0 :: rest, b => wireLengths levels rest b
  | .open4 i :: rest, b =>
      Shape4.merkleLens4W levels [.open4 i] ++ wireLengths levels rest b
  | item :: rest, b =>
      Shape4.chainLensAux4 levels [item] b ++ wireLengths levels rest 0

def lengths := 7 :: (32 + headerBytes) :: wireLengths shape.levels schedule 0

def proofBytes := headerBytes + (schedule.map (Shape4.bytesI4 shape.levels)).sum
def traceBytes := (lengths.map (fun q => q+40)).sum
def signedWords := 599 + (proofBytes+7)/8 + (lengths.map (fun q => 5 + (q+7)/8)).sum

theorem lengths_checked : Shape4.fsLenOK4W shape.levels headerBytes schedule = true ∧
    lengths.length = 1585 ∧ lengths.foldl max 0 = 8304 := by decide +kernel

theorem output_checked : proofBytes = 166408 ∧ traceBytes = 278999 ∧
    signedWords = 56275 ∧ 9 + 2*signedWords = 112559 ∧
    9 + 2*signedWords ≤ RecursionFast.outCap := by decide +kernel

end Packed674.Unified

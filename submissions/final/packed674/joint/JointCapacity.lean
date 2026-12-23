import JointLayout

namespace Packed674.JointInner.Layout

/-- Dense storage in 64-bit words. Segment zero is virtual, and the final
    segment contains the output lanes. The stream and signature here are
    counted once, with no gaps or duplicate message blocks. -/
def stateWords (segments : Nat) := (nodeRow + 1) * 25 * segments
def traceWords := blocks (158063 + 216191) * 17
def signatureWords := 1 + (133 + 16) * 4
def capacity := 2^19

theorem six_too_large : stateWords 6 + traceWords > capacity := by decide

theorem four_budget :
    stateWords 4 = 320000 ∧ traceWords = 46784 ∧ signatureWords = 597 ∧
    capacity - (stateWords 4 + traceWords + signatureWords) = 156907 := by decide

/-- Count destination words in the current two typed page maps, before
    reserving the bit planes. The four-state estimate cannot house them. -/
def movedWords (moves : List (Nat × Nat × Nat)) :=
  64 * (moves.map (fun m => m.2.2)).sum

set_option maxRecDepth 8192 in
theorem four_with_typed_too_large :
    movedWords Lvm6.NodeB.comMoves0 = 183744 ∧
    movedWords Lvm6.NodeB.comMoves1 = 229504 ∧
    stateWords 4 + traceWords + signatureWords +
      movedWords Lvm6.NodeB.comMoves0 + movedWords Lvm6.NodeB.comMoves1 > capacity := by
  decide

end Packed674.JointInner.Layout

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

end Packed674.JointInner.Layout

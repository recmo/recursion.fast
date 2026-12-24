import UnifiedOuter

open Lvm.X Lvm6.Inner4Ary.XDesc Packed674.Unified.Machine

def main : IO Unit := do
  for (name,p) in [("front",front),("descent",descent),("node",node),("leaf",leaf),
      ("unified",decoder),("ordinary",decInner4),("all inner branches",combined)] do
    IO.println s!"{name} size={sizeIR p} fixed={cost p 0} upperSlope={(Packed674.JointInner.View.limit p).slope} output={outs p 0}"
  let term := Packed674.Unified.Emit.terminal
  let total := sizeIR term + sizeIR combined + 84
  IO.println s!"terminal size={sizeIR term} total={total} spare={2^20-total}"
  unless total ≤ 2^20 do throw <| IO.userError "extractor program exceeds progCap"

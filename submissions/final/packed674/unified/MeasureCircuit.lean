import TerminalCore

open Packed674.Unified Packed674.Unified.Cost Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm
def main : IO Unit := do
  let entries := (Lvm6.Q.qltEntries6F Emit.plan Cost.layout).length
  unless 1024 < entries && entries ≤ 2048 do throw <| IO.userError "recheck QLT width"
  IO.println s!"chain table entries={entries}"
  let red ← measure "reductions" Cost.reductions
  let _ ← measure "padded-links" (linkProgram4 Emit.plan Emit.openings Cost.layout)
  let links ← measure "direct-links" Cost.directLinks
  let sig ← measure "signature" Cost.signature
  let all ← measure "core" Cost.core
  IO.println s!"shared opening cells={all - red - links - sig}"
  unless all == 293324 && links == 27818 do throw <| IO.userError "unexpected circuit cost"
  let tree ← measure "baseline-tree" famLeaf4
  let node ← measure "baseline-node" (famPure4 layLeaf4 layPure4)
  IO.println s!"baseline cells={tree+node}"
  for states in [3,4,6] do
    let words := all + states*25*2560 + 2052*17 + 597
    IO.println s!"states={states} raw words={words} 20-bit margin={(2^19 : Int) - words} 21-bit margin={(2^20 : Int) - words}"

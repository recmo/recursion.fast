import UnifiedMachine

open Lvm.X Lvm6.Inner4Ary.XDesc Packed674.Unified.Machine

def main : IO Unit := do
  for (name,p) in [("front",front),("descent",descent),("node",node),("leaf",leaf),
      ("unified",decoder),("ordinary",decInner4)] do
    IO.println s!"{name} size={sizeIR p} fixed={cost p 0} slope={cost p 1 - cost p 0} output={outs p 0}"

import RowGuard
import UnifiedInstance

open Packed674.Columns14.Internal Packed674.Unified.Terminal

def main : IO Unit := do
  let a := Packed674.Compact.rows program liveLay
  let raw := corrections a
  IO.println s!"Found {raw.length} raw terms in {a.size} entries"
  let mut combined : Array Lvm.Typed.EntT := #[]
  for e in raw do
    let i := combined.findIdx fun t => min t.o 2 == min e.o 2 && t.x == e.x && t.y == e.y
    if i < combined.size then
      combined := combined.modify i fun t => {t with c := t.c + e.c}
    else combined := combined.push e
  let c := (combined.filter (fun t => t.c != 0)).toList
  IO.println s!"Found {c.length} nonzero terms"
  unless rowGuard a do throw (IO.userError "overlapping matrix rows")
  unless c.length = 98 do throw (IO.userError "unexpected redirected column count")
  let mut seen := #[]
  for e in c do
    let j := (e.y-1116175)/2
    let i := e.y-1116163
    if seen.contains e.y then throw (IO.userError "duplicate public column")
    seen := seen.push e.y
    if i < 8 then
      unless e.o == 1 && e.x == (if i < 4 then 79557+8*i else 79555+8*(i-4)) && e.c == 1 do
        throw (IO.userError "child input mismatch")
    else
      unless min e.o 2 == 2 && e.x == (if j == 44 then 67624 else 67361+2*j) &&
        e.c == (if (e.y-1116175)%2 == 0 then 1 else yUnit) do
        throw (IO.userError "accumulator mismatch")
  IO.println s!"Checked {a.size} terms with {c.length} redirected columns below row 524288"

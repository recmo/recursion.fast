import TerminalCells

open Packed674.Unified Packed674.Unified.Terminal
open Lvm Lvm.Loop Lvm.Typed Lvm6 Lvm6.Inner4Ary

def main : IO Unit := do
  let q := Terminal.program
  let s := Terminal.specification
  let cells := (q.blocks.map fun b => b.size * b.tw .K).sum
  let rows := (q.blocks.map fun b => b.size * b.tpl.length).sum
  IO.println s!"program cells={cells} rows={rows} blocks={q.blocks.length}"
  IO.println s!"aux words={s.auxWords.sum} blocks={s.auxWords.length}"
  let .ok l := Matrix.solve q s | throw <| IO.userError "layout failed"
  let lay := l.lay
  IO.println s!"classes={repr l.geo}"
  unless Terminal.aliases lay do throw <| IO.userError "typed input view disagrees with layout"
  let auxRows := (lay.aux.map fun b => b.rows.length * 2^b.l).sum
  IO.println s!"glue slots={l.slotsP} wb={l.wb} comLog={l.comLog} aux rows={auxRows}"
  let ok := Gsp.okBX lay q
  let wf := Gsp.wfBH q
  let twins := Gsp.twinsOkBH q
  let scalar := Gsp.noE3BH q lay
  IO.println s!"layout={ok} wf={wf} twins={twins} scalar={scalar}"
  unless ok && wf && twins && scalar do throw <| IO.userError "invalid typed circuit"
  unless Terminal.guard lay do throw <| IO.userError "auxiliary or read checks failed"
  IO.println "all cell aliases and auxiliary checks passed"
  let es := V.rowsKG q lay
  IO.println s!"matrix entries={es.size}"
  let mut maxX := 0
  let mut maxY := 0
  let mut used := Array.replicate (2^l.comLog) false
  for (_,k) in es do
    let x := (k >>> 2) % (2^20)
    let y := k >>> 22
    maxX := max maxX x
    maxY := max maxY y
    if y < used.size then used := used.set! y true
  let n := used.foldl (fun c b => if b then c+1 else c) 0
  IO.println s!"matrix x={maxX+1} y={maxY+1} active committed words={n}"
  let mut packed := Array.replicate used.size false
  for (b,len) in lay.aux.zip s.auxWords do
    let base := Lvm6.LayData.auxBw b
    for i in [base:base+len] do
      unless used[i]! && !packed[i]! do throw <| IO.userError s!"bad bit-plane alias {i}"
      packed := packed.set! i true
  unless cells == 293408 && rows == 310609 && auxRows == 219043 &&
      es.size == 2104722 && n == 510422 && l.comLog == 20 do
    throw <| IO.userError "unexpected terminal layout"
  for y in [0:used.size] do
    if used[y]! then
      if packed[y]! then
        unless decide (Placement.isBit y) do throw <| IO.userError s!"unmapped bit {y}"
      else
        unless (Placement.moved y).isSome do throw <| IO.userError s!"unmapped word {y}"
  IO.println s!"physical K words={Placement.occupied} remaining={2^20-Placement.occupied}"
  for k in [6,8,10,12,14] do
    let page := 2^k
    let mut runs : Array (Nat × Nat) := #[]
    let mut pages := 0
    for p in [0:used.size/page] do
      if (List.range page).any (fun j => used[p*page+j]! && !packed[p*page+j]!) then
        pages := pages+1
        match runs.back? with
        | some (a,b) => if b == p then runs := runs.pop.push (a,p+1) else runs := runs.push (p,p+1)
        | none => runs := runs.push (p,p+1)
    IO.println s!"page={page} active={pages*page} runs={runs.size}"
    if k == 6 || k == 14 then IO.println s!"ranges={runs.toList}"
    if k == 14 && runs.toList != [(0,17), (48,53)] then
      throw <| IO.userError "physical page plan changed"

import TerminalMatrix

open Packed674.Unified.Terminal Lvm Lvm6 Lvm6.V

def main : IO Unit := do
  let q := Packed674.Unified.Terminal.program
  let .ok l := Matrix.solve q specification | throw <| IO.userError "layout failed"
  unless Gsp.okBX l.lay q do throw <| IO.userError "invalid layout"
  let es := rowsKG q l.lay
  IO.println s!"indexed matrix entries={es.size}"
  (← IO.getStdout).flush
  let cache := Matrix.build es
  let p := cache.plan
  let groups := p.grpMid.foldl (fun s a => s+a.size) 0
  let unitTerms := p.loPats.foldl (fun s a => s+a.unitIdx.size) 0
  let otherTerms := p.loPats.foldl (fun s a => s+a.coeffGrps.foldl (fun n g => n+g.2.size) 0) 0
  IO.println s!"groups={p.grpMid.size} middle={groups} low patterns={p.loPats.size} units={unitTerms} weighted={otherTerms}"
  (← IO.getStdout).flush
  unless cache.checked q l.lay do throw <| IO.userError "matrix disagrees with circuit"
  IO.println "matrix check passed"
  (← IO.getStdout).flush
  let pt : List FE2 := (List.range 43).map fun i => ⟨⟨(i+5).toUInt64⟩, ⟨(i*i+1).toUInt64⟩⟩
  let start ← IO.monoNanosNow
  let value := cache.eval pt
  let stop ← IO.monoNanosNow
  IO.println s!"matrix evaluated in {(stop-start)/1000000} ms, limbs=({value.re.val},{value.im.val})"
  unless value.re.val == 1311561097407773011 && value.im.val == 10356891465783386094 do
    throw <| IO.userError "terminal matrix test vector changed"

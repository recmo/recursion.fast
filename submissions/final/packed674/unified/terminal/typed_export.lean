import TerminalCells

open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.CompactB (pushU64LE)
set_option autoImplicit false

-- Emit the exact sparse matrix consumed by Matrix.Cache, plus a short
-- schedule for decomposing each auxiliary bit column in the native solver.
def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected matrix output file"
  let q := Terminal.program
  let .ok l := Matrix.solve q specification | throw <| IO.userError "layout failed"
  let ly := l.lay
  unless Gsp.okBX ly q && Terminal.guard ly && Terminal.aliases ly do
    throw <| IO.userError "terminal layout check failed"
  let es := V.rowsKG q ly
  let bits := bitsRowsOf (specs sigOut)
  let aux := ly.aux.toArray
  IO.println s!"matrix entries={es.size} powers={powers.length} bit sources={bits.length}"
  (← IO.getStdout).flush
  let mut out := "UniTy001".toUTF8
  for x in [es.size, powers.length + bits.length] do out := pushU64LE out x.toUInt64
  for ((a,g),i) in powers.zipIdx do
    let dest := LayData.auxBw aux[i]!
    for x in [ly.wordK (a+2), dest, 64-g] do out := pushU64LE out x.toUInt64
  for ((s,x),i) in bits.zipIdx do
    let dest := LayData.auxBw aux[powers.length+2*i]!
    let src := if s.rd then ly.wordK (s.wc x) else 2^21
    for v in [src,dest,64] do out := pushU64LE out v.toUInt64
  for (c,k) in es do
    out := pushU64LE (pushU64LE (pushU64LE out k.toUInt64) c.re.val) c.im.val
  IO.FS.writeBinFile path out

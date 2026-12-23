import RecursionFast.Badge
import TerminalMatrix
import Lvm6VTwBTy
import Lvm6Inner4Whir4Ext

open RecursionFast Lvm6 Lvm6.V Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Whir4Ext (ofVF)
open Lvm (FE2)
open Lvm.E2V (eqAtF)
open Packed674.Unified.Terminal

private def schedule : List Item4 :=
  rep4 20 [.G 1] ++ rep4 20 (rnd4 2 2) ++ rnd4 3 2 ++ rep4 21 (rnd4 2 2) ++ [.E 1, .B]

private def sumcheck (value plane : FE2) (eval : List FE2 → FE2) : VF Bool :=
  VF.bind fZero fun z =>
  VF.bind (fWireSumQ2B z.2) fun w =>
  VF.bind fSep fun _ =>
  let coeff := phiG4F eval w.1 (z.1 ++ w.2.1.1)
  VF.pure (decide (w.2.1.2 = coeff * value ∧ w.2.2 = plane))

private def phase (value plane : FE2) (eval : List FE2 → FE2) (π : ByteArray) (seed : Digest) : OProg Bool :=
  walk4 π [] schedule ⟨0, ByteArray.empty, seed, [], [], []⟩ fun ns =>
    .ret (decide (ns.off = π.size) && runVF4 (ofVF (sumcheck value plane eval)) π ns.acc)

private def fixtureMatrix (pt : List FE2) : FE2 :=
  let rows := eqAtF (pt.drop 2 |>.take 20) 0 + eqAtF (pt.drop 2 |>.take 20) 321650 +
    eqAtF (pt.drop 2 |>.take 20) 1048575
  rows * (eqAtF (pt.take 2) 0 * eqAtF (pt.drop 22) 0 +
    eqAtF (pt.take 2) 1 * eqAtF (pt.drop 22) 1 +
    eqAtF (pt.take 2) 3 * eqAtF (pt.drop 22) 2)

private def actualMatrix : IO (List FE2 → FE2) := do
  let q := Packed674.Unified.Terminal.program
  let .ok l := Matrix.solve q specification | throw <| IO.userError "layout failed"
  let cache := Matrix.build (rowsKG q l.lay)
  unless Gsp.okBX l.lay q && cache.checked q l.lay do
    throw <| IO.userError "invalid terminal matrix"
  pure cache.eval

def fixtureTrace (bytes : ByteArray) : Option Trace := Id.run do
  let mut off := 0
  let mut tr := #[]
  for _ in [:bytes.size / 40] do
    if off = bytes.size then break
    if off + 40 > bytes.size then return none
    let size := RFBadge.u64At bytes off
    off := off + 8
    if size > queryCap ∨ off + size + 32 > bytes.size then return none
    let query := bytes.extract off (off + size)
    off := off + size
    tr := tr.push (query, RFBadge.digestAt bytes off)
    off := off + 32
  if off != bytes.size then return none
  return some tr.toList

def main (args : List String) : IO Unit := do
  let [dir,mode] := args | throw <| IO.userError "expected directory and --fixture, --empty or --actual"
  let eval ← match mode with
    | "--fixture" => pure fixtureMatrix
    | "--empty" => pure (fun _ => 0)
    | "--actual" => actualMatrix
    | _ => throw <| IO.userError "unknown mode"
  let π ← IO.FS.readBinFile (dir ++ "/typed-sum.bin")
  let some (_ :: (_,seed) :: tr) := fixtureTrace (← IO.FS.readBinFile (dir ++ "/typed-sum.trace"))
    | throw <| IO.userError "bad trace"
  let checkBytes ← IO.FS.readBinFile (dir ++ "/typed-sum.check")
  unless checkBytes.size == 32 do throw <| IO.userError "bad check data"
  let valueAt := fun (i : Nat) => (⟨⟨(RFBadge.u64At checkBytes i).toUInt64⟩,
    ⟨(RFBadge.u64At checkBytes (i+8)).toUInt64⟩⟩ : FE2)
  let check := phase (valueAt 0) (valueAt 16) eval
  unless (check π seed).runSeq tr == some true do throw <| IO.userError "typed sumcheck rejected"
  for i in [160,π.size-1] do
    let bad := π.set! i (π.get! i ^^^ 1)
    if (check bad seed).runSeq tr == some true then throw <| IO.userError "changed body accepted"
  IO.println s!"Terminal sumcheck ({mode}) accepted {π.size} bytes and {tr.length} queries."

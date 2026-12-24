import SparseFast

open RecursionFast Packed674.Machine Packed674.Machine.Chain
set_option autoImplicit false

example (π : Proof) (h : sparseCheckFast π (sparseRestoreFast π) = true) : SparseInput π := by
  rw [sparseRestoreFast_eq] at h
  exact sparse_checked_fast π h

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected sparse fixture directory"
  let pi ← IO.FS.readBinFile (dir ++ "/inplace.bin")
  let logical ← IO.FS.readBinFile (dir ++ "/terminal.bin")
  unless sparseRestoreFast pi == logical && sparseCheckFast pi logical do
    throw <| IO.userError "fast wire mismatch"
  for i in [0,1,7,6207,6208,7616,17248,18824,21223,21224,pi.size] do
    let p := pi.extract 0 i
    unless sparseRestoreFast p == sparseRestore p do
      throw <| IO.userError s!"restore disagreement at length {i}"
    unless sparseCheckFast p (sparseRestoreFast p) == sparseCheck p (sparseRestore p) do
      throw <| IO.userError s!"guard disagreement at length {i}"
  IO.println "Fast wire exact on fixture and truncations. Both guards agree."
  for (label,f) in [("original",fun p => sparseCheck p (sparseRestore p)),
      ("single buffer",fun p => sparseCheckFast p (sparseRestoreFast p))] do
    let t ← IO.monoNanosNow
    for _ in [:10] do
      unless f pi do throw <| IO.userError "guard failed"
    let elapsed := (← IO.monoNanosNow) - t
    IO.println s!"{label} interpreter mean {elapsed/10} ns"

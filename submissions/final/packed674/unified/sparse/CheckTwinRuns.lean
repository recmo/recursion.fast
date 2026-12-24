import SparsePhi

/- Standalone diagnostic, excluded from the staged submission. Compile
   against the same Lean library as the verifier. Each line after the
   shape report gives original and folded durations in nanoseconds.
   Alternate the execution order to limit warm-cache bias. -/
open Lvm Lvm6.V

private def point (seed : Nat) : List FE2 :=
  (List.range 43).map fun i =>
    ⟨⟨((seed+i+19)*1428572867381).toUInt64⟩,⟨((seed+65839*i+97)*32959190519).toUInt64⟩⟩

private def timeOne (f : List FE2 → FE2 × FE2) (p : List FE2) : IO (Nat × (FE2 × FE2)) := do
  let start ← IO.monoNanosNow
  let x := f p
  let stop ← IO.monoNanosNow
  return (stop-start,x)

private def shape (before after : PT) : String :=
  s!"{before.str.size} -> {after.str.size} + {after.rest.wr.size - before.rest.wr.size}"

def main : IO Unit := do
  let node := shape phiPlainNoGKPure4 TwinRuns.foldedNode
  let leaf := shape phiPlainNoGKLeaf4 TwinRuns.foldedLeaf
  IO.println s!"fast={pairFast2LOk4} node {node} leaf {leaf}"
  unless pairFast2LOk4 do throw (IO.userError "paired evaluator inactive")
  for seed in [:16] do
    let p := point seed
    let newFirst := seed%2 == 1
    let a ← timeOne (if newFirst then TwinRuns.paired else phiFastInner4Pair) p
    let b ← timeOne (if newFirst then phiFastInner4Pair else TwinRuns.paired) p
    unless a.2 == b.2 do throw (IO.userError "mismatch")
    let (old, fast) := if newFirst then (b.1, a.1) else (a.1, b.1)
    IO.println s!"{old} {fast}"

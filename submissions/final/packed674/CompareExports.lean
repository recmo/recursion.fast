import Main

-- Reuse the installed comparator's challenge comparison, axiom checks and
-- default kernel replay on the two exports from the development build.
open Comparator

def checkExports : M Unit := do
  let challenge ← IO.FS.readFile "challenge.export"
  let solution ← IO.FS.readFile "solution.export"
  let start ← IO.monoMsNow
  verifyMatch challenge solution
  IO.println s!"verifyMatch {(← IO.monoMsNow) - start} ms"

def runExports : IO Unit := do
  let cfg : Config := {
    challenge_module := "Challenge"
    solution_module := "Solution"
    theorem_names := #["RecursionFast.Challenge.certified"]
    definition_names := some #["RecursionFast.Challenge.submission"]
    permitted_axioms := #["propext","Classical.choice","Quot.sound"]
    enable_nanoda? := some false
    external_kernels? := none }
  let job ← IO.asTask (Comparator.M.run checkExports cfg) (prio := .dedicated)
  IO.ofExcept job.get
#eval runExports

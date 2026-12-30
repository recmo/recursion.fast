/- Local timing diagnostic. Never imported by the certificate. -/
import Lean.Replay
import Lean.CoreM

open Lean

/-- Replay the research modules in build order, loading their common imports once. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  if names.isEmpty then throw <| IO.userError "expected module names in build order"
  let mut imports : Array Import := #[]
  let mut data := #[]
  for name in names do
    let path ← findOLean name
    let parts ← readModuleDataParts #[path]
    let some (m, _) := parts[0]? | throw <| IO.userError s!"missing module {name}"
    for dep in m.imports do
      unless names.contains dep.module || imports.any (·.module == dep.module) do
        if dep.module.toString.startsWith "Radius" then
          throw <| IO.userError s!"unlisted research dependency {dep.module}"
        imports := imports.push dep
    data := data.push (name,m)
  withImportModules imports {} fun env => do
    let mut kernel := env.toKernelEnv
    let total ← IO.monoMsNow
    for (name,m) in data do
      let mut decls := {}
      for n in m.constNames, ci in m.constants do
        decls := decls.insert n ci
      let t ← IO.monoMsNow
      kernel ← kernel.replay decls
      IO.println s!"{name} replay {(← IO.monoMsNow) - t} ms, {m.constants.size} declarations"
    IO.println s!"Kernel replay of {data.size} modules took {(← IO.monoMsNow) - total} ms"

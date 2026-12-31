"""Build the speed overlay and replay the affected Lean declarations together."""
from graphlib import TopologicalSorter
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
research = here.parent
work = Path(sys.argv[1]).resolve()
tree = next((p.parents[3] for p in map(Path, os.environ["LEAN_PATH"].split(os.pathsep))
             if p.parts[-4:] == (".lake", "build", "lib", "lean")
             and (p / "SpeedDispatch.olean").is_file()), None)
if tree is None:
    raise ValueError("include the staged certificate tree's .lake/build/lib/lean in LEAN_PATH")
work.mkdir(exist_ok=True, parents=True)
lib = tree / ".lake/build/lib/lean"
env = dict(os.environ, LEAN_PATH=f"{work}:{lib}:{os.environ['LEAN_PATH']}")
sources = {f.stem: f for f in (tree / "submission").glob("*.lean")}
if "SpeedDispatch" not in sources:
    raise ValueError("expected the staged private 1600 package")
overlay = {name: research / "internal" / f"{name}.lean"
           for name in ("SparsePhi", "SpeedMatrix", "SpeedLanes4", "LoweredProjection")}
overlay["BitLabels"] = research / "BitLabels.lean"
for name in ("Ladder", "Cantor", "Matrix", "Chain", "Checks", "Replay", "Recovered", "RecoveredProbes",
             "SpeedChecks", "RouteSound", "RouteTrace"):
    overlay[name] = here / f"{name}.lean"
for source in sorted(here.glob("*76*.lean")):
    if not source.name.startswith("Test"):
        overlay[source.stem] = source
sources.update(overlay)
deps = {name: set(re.findall(r"^\s*import\s+(\w+)", path.read_text(), re.M)) & sources.keys()
        for name, path in sources.items()}
affected = []
for name in TopologicalSorter(deps).static_order():
    if name not in overlay and deps[name].isdisjoint(affected):
        continue
    affected.append(name)
    if name not in overlay:
        # The kernel will replay these compiled declarations against the new
        # definitions. Imported code is never rewritten or marked as trusted.
        if not (lib / f"{name}.olean").exists():
            raise FileNotFoundError(name)
        continue
    source = sources[name]
    dest = work / source.name
    shutil.copyfile(source, dest)
    print("Checking", name, flush=True)
    subprocess.run(["lean", "-j1", "-s524288", "-o", f"{name}.olean", dest.name],
                   env=env, cwd=work, check=True)
if not {"SpeedDispatch", "Solution", "Dispatch76", "Seed76", "ReaderLog76", "Batch76", "Template76"} <= set(affected):
    raise ValueError("incomplete dispatch replay")
(work / "order.txt").write_text("\n".join(affected) + "\n")
print("Replaying", len(affected), "modules", flush=True)
subprocess.run(["lean", "-j1", "-s524288", "--run", research / "RadiusReplay.lean", *affected],
               env=env, cwd=work, check=True)

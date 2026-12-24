"""Link the existing comparator's native objects for the local Lean driver."""
import os
from pathlib import Path
import shlex
import subprocess
import sys

home = Path(os.environ["COMPARATOR_HOME"]).resolve()
response = home / ".lake/build/bin/comparator.rsp"
objects = [Path(arg) for arg in shlex.split(response.read_text()) if arg.endswith(".c.o.export")]
if not objects or not all(p.is_absolute() and p.is_file() for p in objects):
    raise SystemExit("Build the comparator in this checkout first")
if home / ".lake/build/ir/Main.c.o.export" not in objects:
    raise SystemExit("Main comparator object missing from link response")
out = Path(sys.argv[1]).resolve()
out.parent.mkdir(parents=True, exist_ok=True)
subprocess.run(["leanc", "-shared", *objects, "-o", out], check=True)
print(out)

"""Rebuild every module affected by source changes against a prior checked tree.

Use a fresh output directory. This is a development check. The comparator
and gate still require a clean rf-cert run on the packaged tree.
"""
import argparse
from pathlib import Path
import os
import subprocess
import time

from package import graph


def check(run, lean, out):
    tree = run / "work/tree"
    base = tree / "submission"
    built = tree / ".lake/build/lib/lean"
    out.mkdir(parents=True)
    deps, order = graph(lean)
    changed = set()
    for name in order:
        src = name + ".lean"
        if (not (base / src).exists() or not (built / (name + ".olean")).exists()
                or (lean / src).read_bytes() != (base / src).read_bytes()
                or changed.intersection(deps[name])):
            changed.add(name)
    pending = [m for m in order if m in changed]
    (out / "order").write_text("".join(m + "\n" for m in pending))
    lp = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=tree, text=True)
    env = dict(os.environ, LEAN_PATH=str(out) + ":" + lp.strip(), LEAN_NUM_THREADS="1")
    print(f"Checking {len(pending)} of {len(order)} modules", flush=True)
    for i, name in enumerate(pending, 1):
        with (out / (name + ".log")).open("w") as log:
            subprocess.run(["bash", "-c", "ps -eo pid,etime,rss,comm --sort=-rss | head"],
                           stdout=log, check=True)
            start = time.monotonic()
            subprocess.run(["lean", "-j1", "-s131072", "-R", lean, "-o", out / (name + ".olean"),
                            lean / (name + ".lean")], env=env, cwd=tree,
                           stdout=log, stderr=subprocess.STDOUT, check=True)
            print(f"{i}/{len(pending)} {name} {time.monotonic()-start:.1f}s", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("run", "lean", "out"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    check(**vars(parser.parse_args()))

"""Alternate dense and accelerated readers on identical saved signed proofs."""
import os
from pathlib import Path
import re
from statistics import median
import subprocess

root = Path.cwd()
env = os.environ.copy()
for key in ("CHECK_SPEED", "CHECK_PROJECTION", "POSITION_MATRIX"):
    env.pop(key, None)
for q, calls in [(14, 982), (15, 985)]:
    cwd = root / f"replay/stream/trial{q}"
    times = {"dense": [], "finish": []}
    for i in range(8):
        for name in list(times)[::1 if i % 2 == 0 else -1]:
            result = subprocess.run([root / f"{name}{q}", "verify"], cwd=cwd,
                                    env=env, check=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            match = re.search(rf"accepted {calls} queries ([\d.]+)ms", result.stdout)
            if not match:
                raise ValueError(result.stdout)
            times[name].append(float(match[1]))
    for name, samples in times.items():
        print(q, name, "median ms", round(median(samples), 3),
              "runs", *(round(t, 3) for t in samples))
    print("decrease %", round(100*(1-median(times["finish"])/median(times["dense"])), 2))

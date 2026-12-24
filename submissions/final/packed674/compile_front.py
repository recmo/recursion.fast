"""Incremental development build of the #674 Lean tree with the current profile.
This is not the trusted comparator. Only unchanged transitive source closures
can reuse a development .olean, and the final gate must build from source.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=3)
parser.add_argument("--fast-replay", action="store_true",
                    help="build the two optimized #674 sources in an isolated tree")
parser.add_argument("--cache", type=Path)
parser.add_argument("--stage", type=Path, default=Path(".lake/674work"))
parser.add_argument("targets", nargs="*", default=["Solution"])
args = parser.parse_args()
stage = args.stage.resolve()
src = stage/"submissions/final/lean"
work = stage/("fast120" if args.fast_replay else "profile120")
work.mkdir(exist_ok=True)
dest = work/"olean"
dest.mkdir(exist_ok=True)
files = {p.stem:p.read_bytes() for p in src.glob("*.lean")}
name = "Lvm6Params17BS"
assert files[name].count("def logCapBits : ℕ := 96".encode()) == 1
files[name] = files[name].replace("def logCapBits : ℕ := 96".encode(),
                                  "def logCapBits : ℕ := 120".encode())
for p in Path(__file__).with_name("overlay").glob("*.lean"):
    files[p.stem] = p.read_bytes()
if args.fast_replay:
    for m in ("CombinedBudget","Lvm6Inner4Whir4Ext"):
        files[m] = (stage/"reuse"/(m+".lean")).read_bytes()
deps = {m: set(re.findall(r"^import\s+([\w'.]+)",data.decode(),re.M)) & files.keys()
        for m,data in files.items()}
closure = {}
def visit(m):
    if m not in closure:
        closure[m] = deps[m]
        for j in deps[m]:
            visit(j)
for m in args.targets:
    visit(m)
env = dict(os.environ,LEAN_PATH=str(dest)+":"+os.environ["LEAN_PATH"])
ordered = list(TopologicalSorter(closure).static_order())
keys, reused = {}, set()
for m in ordered:
    key = sha256(files[m]+b''.join(keys[j] for j in sorted(deps[m]))).digest()
    keys[m] = key
    if args.fast_replay:
        old = stage/"profile120"/"olean"
        if (old/(m+".key")).is_file() and (old/(m+".key")).read_bytes()==key:
            shutil.copyfile(old/(m+".olean"),dest/(m+".olean"))
            (dest/(m+".key")).write_bytes(key)
            reused.add(m)
    if args.cache and deps[m] <= reused:
        origin = args.cache/"submission"/(m+".lean")
        obj = args.cache/".lake/build/lib/lean"/(m+".olean")
        if origin.exists() and origin.read_bytes()==files[m] and obj.exists():
            shutil.copyfile(obj,dest/obj.name)
            (dest/(m+".key")).write_bytes(key)
            reused.add(m)
    (work/(m+".lean")).write_bytes(files[m])
print("closure",len(closure),"compatible cache",len(reused),flush=True)
def build(m):
    obj = dest/(m+".olean")
    stamp = dest/(m+".key")
    if stamp.exists() and stamp.read_bytes()==keys[m] and obj.exists():
        return True
    stamp.write_bytes(b"")
    with (work/(m+".log")).open("wb") as log:
        proc = sp.run(["lean","-j2","-o",obj,m+".lean"],env=env,cwd=work,
                      stdout=log,stderr=sp.STDOUT)
    if proc.returncode:
        return False
    stamp.write_bytes(keys[m])
    return True

sorter = TopologicalSorter(closure)
sorter.prepare()
failed, queue, running = [], [], {}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while sorter.is_active():
        queue.extend(sorted(sorter.get_ready()))
        while queue and len(running)<args.jobs:
            m = queue.pop()
            running[pool.submit(build,m)] = m
        if not running:
            break
        for future in wait(running, return_when=FIRST_COMPLETED).done:
            m = running.pop(future)
            if future.result():
                sorter.done(m)
                print("OK",m,flush=True)
            else:
                failed.append(m)
                print("FAIL",m,flush=True)
print("failed",failed,flush=True)
sys.exit(bool(failed))

"""Development checks of the staged Lean sources using packed rf-cert imports.

By default, rebuild edited and new modules in dependency order. Use --affected
to also rebuild unchanged modules downstream of edits. Neither mode replaces
a fresh rf-cert build. Use --plan to inspect the build without invoking Lean.
"""
import argparse
import fcntl
import hashlib
import os
from pathlib import Path
import subprocess
import time

from release import graph


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("entry", type=Path)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--plan", action="store_true")
    parser.add_argument("--affected", action="store_true")
    parser.add_argument("modules", nargs="*", help="optional roots, e.g. JointWiring Solution")
    args = parser.parse_intermixed_args()
    tree = (args.run / "work/tree").resolve(strict=True)
    lib = tree / ".lake/build/lib/lean"
    source = (args.entry / "lean").resolve(strict=True)
    cache = args.cache.resolve()
    if cache.is_relative_to(args.entry.resolve()) or cache.is_relative_to(tree):
        parser.error("keep the olean cache separate from the entry and baseline")
    deps, order = graph(source)
    need = set(args.modules or deps)
    if need - deps.keys():
        parser.error(f"unknown staged modules: {sorted(need - deps.keys())}")
    for m in reversed(order):
        if m in need:
            need.update(deps[m])

    # The cache key includes transitive source dependencies even when quick
    # mode reuses an intermediate baseline olean. Never search stale objects.
    keys, jobs, affected = {}, {}, set()
    for m in order:
        if m not in need:
            continue
        path = source / (m + ".lean")
        original = tree / "submission" / path.name
        baseline = lib / (m + ".olean")
        text = path.read_bytes()
        changed = not (baseline.is_file() and original.is_file() and original.read_bytes() == text)
        key = hashlib.sha256(text)
        key.update(str(tree).encode())
        key.update(str(args.affected).encode())
        if baseline.is_file():
            key.update(str(baseline.stat().st_mtime_ns).encode())
        for dep in deps[m]:
            key.update(keys[dep])
        keys[m] = key.digest()
        if changed or affected.intersection(deps[m]):
            affected.add(m)
        if changed or (args.affected and m in affected) or m in args.modules:
            jobs[m] = cache / "objects" / key.hexdigest() / (m + ".olean")

    print(f"{len(need)} dependencies, {len(affected)} affected, {len(jobs)} selected, "
          f"{sum(not obj.exists() for obj in jobs.values())} uncached", flush=True)
    if args.plan:
        for m, obj in jobs.items():
            print("cached" if obj.exists() else "compile", m)
        return
    cache.mkdir(parents=True, exist_ok=True)
    baseline_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=tree, text=True).strip()
    paths = [baseline_path]
    for m, obj in jobs.items():
        if not obj.exists():
            obj.parent.mkdir(parents=True, exist_ok=True)
            log = cache / (m + ".log")
            print("Checking", m, flush=True)
            # One Lean invocation per lock acquisition so native and other
            # development jobs can use the host between independent modules.
            with open("/tmp/rf674-native.lock", "a") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                if not obj.exists():
                    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
                    tmp = obj.with_suffix(".tmp.olean")
                    with log.open("wb") as stream:
                        subprocess.run(["bash", "-c", "ps -eo pid,etime,rss,comm --sort=-rss | head"],
                                       stdout=stream, check=True)
                        result = subprocess.run(
                            ["lean", "-j1", "-s131072", "-R", source, "-o", tmp, source / (m + ".lean")],
                            stdout=stream, stderr=subprocess.STDOUT, env=env)
                    if result.returncode:
                        print(log.read_text(errors="replace")[-5000:])
                        raise SystemExit(f"{m} failed, see {log}")
                    tmp.replace(obj)
            time.sleep(0.1)
        paths.insert(0, str(obj.parent))
    (cache / "lean-path").write_text(os.pathsep.join(paths) + "\n")
    print("Incremental development checks complete. Run rf-cert separately.")


if __name__ == "__main__":
    main()

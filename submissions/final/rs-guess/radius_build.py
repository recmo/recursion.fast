"""Time a fresh parallel Lean build of a generated theorem and its imports."""
import re
import subprocess
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait


def closure(work, target):
    """Topologically order the flat, single-import-per-line research sources."""
    deps = {}
    visiting = set()

    def visit(name):
        if name in deps:
            return
        if name in visiting:
            raise ValueError(f"cyclic import of {name}")
        visiting.add(name)
        text = (work / f"{name}.lean").read_text()
        imports = re.findall(r"^[ \t]*import (Radius\w+)", text, re.M)
        for dep in imports:
            visit(dep)
        visiting.remove(name)
        deps[name] = set(imports)

    visit(target)
    return deps


def compile_closure(work, target, env, jobs):
    deps = closure(work, target)
    # Start long chains early and leave small independent shards for the end.
    priority = {name: 0 for name in deps}
    for name in reversed(deps):
        if re.match(r"RadiusScalar[01]Part", name):
            priority[name] += (work / f"{name}.lean").stat().st_size / 400
        for parent in deps[name]:
            priority[parent] = max(priority[parent], priority[name] + 1)

    start = time.monotonic()

    def check(name):
        t = time.monotonic()
        command = ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   f"{name}.lean", "-o", f"{name}.olean"]
        output = subprocess.run(command, cwd=work, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        if output.returncode:
            raise RuntimeError(f"{name} exited with {output.returncode}\n{output.stdout}")
        if name == target:
            print(output.stdout, end="")
        print(name, round(time.monotonic()-t, 3), "s, elapsed",
              round(time.monotonic()-start, 3), flush=True)

    pending = set(deps)
    done = set()
    active = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            ready = sorted((n for n in pending if deps[n] <= done),
                           key=lambda n: (-priority[n], n))
            for name in ready[:jobs-len(active)]:
                pending.remove(name)
                active[pool.submit(check, name)] = name
            if not active:
                raise ValueError("cyclic imports")
            for future in wait(active, return_when=FIRST_COMPLETED).done:
                future.result()
                done.add(active.pop(future))
    print("Built", len(done), "modules in", round(time.monotonic()-start, 3),
          "s with", jobs, "workers", flush=True)
    return list(deps)

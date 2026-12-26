"""Build the complete candidate in a fresh directory using the organiser's Lean path."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from tempfile import mkdtemp

from stage_merkle import stage


def prepare(dest):
    src = Path(__file__).resolve().parents[1] / "lean"
    for path in src.glob("*.lean"):
        shutil.copyfile(path, dest / path.name)
    stage(dest)
    path = dest / "Solution.lean"
    text = path.read_text()
    for old, new in [
        ("import TerminalWiring", "import ColumnCertificate"),
        ("Packed674.Unified.submission Packed674.Unified.Emit.terminal",
         "Packed674.Columns14.submission"),
        ("Packed674.Unified.Emit.certificate_of_wiring Packed674.Unified.Terminal.wiring",
         "Packed674.Columns14.certificate_at_width (by decide)"),
    ]:
        if text.count(old) != 1:
            raise ValueError(old)
        text = text.replace(old, new)
    path.write_text(text)


def build(name):
    with open(name + ".log", "w") as log:
        proc = subprocess.run(["lean", "-j2", "-s65536", "-o", name + ".olean",
                               name + ".lean"], stdout=log, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(Path(name + ".log").read_text()[-2000:], flush=True)
        raise RuntimeError(name)
    print("checked", name, flush=True)


def main():
    repo = Path(__file__).resolve().parents[3]
    base = Path(os.environ.get("RS_LAKE_ROOT", repo)).resolve()
    dest = Path(mkdtemp(prefix="certificate14.", dir=repo / ".lake"))
    print(dest, flush=True)
    prepare(dest)
    os.chdir(dest)
    os.environ["LEAN_PATH"] = str(dest) + ":" + subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=base,
        env={k: v for k, v in os.environ.items() if k != "LEAN_PATH"}, text=True).strip()
    sources = {p.stem: p for p in dest.glob("*.lean")}
    graph = TopologicalSorter()
    for name, path in sources.items():
        imports = re.findall(r"^import (\w+)$", path.read_text(), re.M)
        graph.add(name, *(k for k in imports if k in sources))
    graph.prepare()
    pending = {}
    with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS", "2"))) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                pending[pool.submit(build, name)] = name
            for job in wait(pending, return_when=FIRST_COMPLETED).done:
                job.result()
                graph.done(pending.pop(job))
    Path("Audit.lean").write_text("import Solution\n#print axioms RecursionFast.Challenge.certified\n")
    result = subprocess.check_output(["lean", "-j1", "Audit.lean"], text=True)
    print(result)
    if "depends on axioms: [propext, Classical.choice, Quot.sound]" not in result:
        sys.exit("Unexpected certificate axioms")


if __name__ == "__main__":
    main()

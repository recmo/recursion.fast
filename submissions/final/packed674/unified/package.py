"""Stage the unified Lean import closure from the certified joint dependency tree."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
JOINT = HERE.parent / "joint"
sys.path.insert(0, str(JOINT))
from release import EXTERNAL, FINAL, ROOT, IMPORT, check_sizes, graph

GENERATORS = {
    "UnifiedReader": ("reader", "Lvm6Inner4XFront.lean"),
    "UnifiedFront": ("front", ""),
    "UnifiedLevels": ("levels", "Lvm6Inner4XDesc.lean"),
    "UnifiedProjections": ("projections", "Lvm6Inner4XDesc.lean"),
    "UnifiedForest": ("forest", "Lvm6Inner4Whir4Ext.lean"),
    "UnifiedSimulation": ("simulation", "Lvm6Inner4Whir4Ext.lean"),
}


def scheduler(source):
    begin, end = "section ScopePackedDispatch\n", "end ScopePackedDispatch"
    if source.count(begin) != 1 or source.count(end) != 1:
        raise ValueError("unexpected scheduler bundle")
    dispatch = (HERE.parent / "PackedDispatch.lean").read_text()
    body = "\n".join(line for line in dispatch.splitlines() if not line.startswith("import "))
    return source.split(begin)[0] + begin + body + "\n" + end + source.split(end)[1]


def solution(rendered, module, theorem):
    if not re.fullmatch(r"(?:Unified|Terminal)\w+", module):
        raise ValueError("expected a local terminal wiring module")
    if not re.fullmatch(r"[a-zA-Z_][\w']*(?:\.[a-zA-Z_][\w']*)*", theorem):
        raise ValueError("expected a Lean theorem name")
    view = "Packed674.Unified"
    changes = {
        "import RecursionFast.Contract":
            f"import RecursionFast.Contract\nimport UnifiedOuter\nimport {module}",
        "def submission : Submission := sorry":
            f"def submission : Submission :=\n  {view}.submission {view}.Emit.terminal",
        "theorem certified : CertificateR declared submission := sorry":
            "theorem certified : CertificateR declared submission := by\n"
            "  have eq : declared = Lvm6.XB.declared6B := rfl\n  rw [eq]\n"
            f"  exact {view}.Emit.certificate_of_wiring {theorem}",
    }
    for old, new in changes.items():
        if rendered.count(old) != 1:
            raise ValueError("unexpected challenge layout")
        rendered = rendered.replace(old, new)
    return rendered


def stage(run, dest, wiring):
    if wiring:
        from repack import repack
        from live_stage import live_stage
        from grid_stage import grid_stage
    base = run / "work/tree/submission"
    if not (base / "SharedTerminal.lean").is_file():
        raise ValueError("expected the certified joint run directory")
    lean = dest / "lean"
    lean.mkdir()
    claim = dest / "claim.json"
    shutil.copyfile(FINAL / "claim.json", claim)
    rendered = dest / "Challenge.lean"
    subprocess.run([sys.executable, "-I", ROOT / "harness/render-challenge.py",
                    ROOT / "harness/challenge/Challenge.lean.in", claim, rendered], check=True)
    if rendered.read_bytes() != (run / "work/tree/challenge/Challenge.lean").read_bytes():
        raise ValueError("claim differs from the baseline")
    entry = solution(rendered.read_text(), *wiring) if wiring else None
    rendered.unlink()
    todo = ["Solution"] if wiring else ["UnifiedOuter", "UnifiedFrontFast", "TerminalSound", "UnifiedCodec", "UnifiedLive"]
    while todo:
        name = todo.pop()
        if name.split(".")[0] in EXTERNAL:
            continue
        if not re.fullmatch(r"\w+", name) or name.startswith("Shared"):
            raise ValueError(f"unexpected dependency {name}")
        target = lean / (name + ".lean")
        if target.exists():
            continue
        if name == "Solution":
            text = entry
        elif name in GENERATORS:
            script, source = GENERATORS[name]
            text = subprocess.check_output([sys.executable, "-B", HERE / (script + ".py"),
                                            base / source], text=True)
        else:
            folder = HERE if name.startswith(("Unified", "Terminal")) else (
                JOINT if name.startswith("Joint") else base)
            text = (folder / target.name).read_text()
            if name == "PackedBundle0346":
                text = scheduler(text)
            if wiring and folder == base:
                text = grid_stage(name, live_stage(name, repack(name, text)))
        target.write_text(text)
        todo.extend(IMPORT.findall(text))
        todo.extend(re.findall(r"^open private .*? from ([\w.]+)\s*$", text, re.MULTILINE))
    graph(lean)
    return lean, claim


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("out", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--partial", action="store_true", help="omit Solution for development")
    mode.add_argument("--wiring", nargs=2, metavar=("MODULE", "THEOREM"))
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if (args.out / "lean").exists() or (args.out / "claim.json").exists():
        parser.error("use an output directory without lean/ or claim.json")
    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        lean, claim = stage(args.run, Path(tmp), args.wiring)
        check_sizes(lean, claim, args.out)
        lean.rename(args.out / "lean")
        claim.rename(args.out / "claim.json")
    if args.partial:
        print("Development sources only. Solution is absent and certification is pending.")


if __name__ == "__main__":
    main()

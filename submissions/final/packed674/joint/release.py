"""Stage the Lean half of the joint entry from a packed rf-cert run.

Use a separate output directory. An existing prover/ is included in the size
checks. Staging neither runs Lean nor supplies any missing proof.
"""
import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
FINAL = HERE.parents[1]
ROOT = FINAL.parents[1]
EXTERNAL = {"Batteries", "CompPoly", "Init", "Mathlib", "RecursionFast", "Std"}
IMPORT = re.compile(r"^(?:public )?import ([\w.]+)\s*$", re.MULTILINE)
OBSOLETE = re.compile(
    r"\b(?:node_of_header|Packet\.Valid\.node|paid\.valid\.node|NodeB\.nodeB|"
    r"jointExtract_of_eligible|certificate_of_joint_extraction|jointExtract|"
    r"jointCertificate|packedCertificate|recursive_secure|entry_secure)\b"
)


def graph(folder):
    """Check all local imports, including private declarations opened by module."""
    files = {f.stem: f for f in sorted(folder.glob("*.lean"))}
    if not files:
        raise ValueError(f"no staged Lean sources under {folder}")
    deps = {}
    for name, f in files.items():
        text = f.read_text()
        refs = IMPORT.findall(text)
        refs.extend(re.findall(r"^open private .*? from ([\w.]+)\s*$", text, re.MULTILINE))
        deps[name] = sorted({r for r in refs if r.split(".")[0] not in EXTERNAL})
        missing = set(deps[name]) - files.keys()
        if missing:
            raise ValueError(f"{name} imports missing modules {sorted(missing)}")
        bad = OBSOLETE.search(text)
        if bad:
            raise ValueError(f"{name} still references {bad[0]}")
        if re.search(r"^\s*(?:sorry|admit|axiom)\b|:=\s*(?:sorry|admit)\b|\bPLACEHOLDER\b",
                     text, re.MULTILINE):
            raise ValueError(f"{name} contains a proof placeholder")
    return deps, list(TopologicalSorter(deps).static_order())


def check_sizes(lean, claim, output):
    caps = tomllib.loads((ROOT / "harness/season.toml").read_text())["entry"]
    files = [(Path("lean") / f.name, f.stat().st_size) for f in lean.iterdir()]
    files.append((Path("claim.json"), claim.stat().st_size))
    for f in output.rglob("*"):
        rel = f.relative_to(output)
        if f.is_symlink():
            raise ValueError(f"entry contains symlink {rel}")
        if rel.parts[0] in ("lean", "claim.json") or f.is_dir():
            continue
        if not f.is_file():
            raise ValueError(f"nonregular entry path {rel}")
        files.append((rel, f.stat().st_size))
    stats = {"files": len(files), "bytes": sum(n for _, n in files),
             "file_bytes": max(n for _, n in files), "claim_bytes": claim.stat().st_size}
    for part in ["lean", "prover"]:
        sizes = [n for f, n in files if f.parts[0] == part]
        stats[part + "_files"] = len(sizes)
        stats[part + "_bytes"] = sum(sizes)
    for k, n in stats.items():
        if n > caps[k]:
            raise ValueError(f"season cap exceeded: {k} = {n} > {caps[k]}")
    print(" ".join(f"{k}={n}/{caps[k]}" for k, n in stats.items()))
    if not stats["prover_files"]:
        print("No prover files present. Recheck size caps when the native entry is assembled.")


def cut(path, start, stop):
    s = path.read_text()
    if s.count(start) != 1:
        raise ValueError(f"{path.name}: expected a single {start!r}")
    a = s.index(start)
    b = s.index(stop, a)
    path.write_text(s[:a] + s[b:])


def run(script, *args):
    return subprocess.check_output([sys.executable, "-B", HERE / script, *args])


def assemble(tree, tmp, wiring):
    base = tree / "submission"
    lean = tmp / "lean"
    lean.mkdir()
    claim = tmp / "claim.json"
    shutil.copyfile(FINAL / "claim.json", claim)
    rendered = tmp / "Challenge.lean"
    subprocess.run([sys.executable, "-I", ROOT / "harness/render-challenge.py",
                    ROOT / "harness/challenge/Challenge.lean.in", claim, rendered], check=True)
    if rendered.read_bytes() != (tree / "challenge/Challenge.lean").read_bytes():
        raise ValueError("the packed rf-cert run used a different rendered claim")
    for f in base.glob("*.lean"):
        if f.name != "Solution.lean":
            shutil.copyfile(f, lean / f.name)
    run("phase_typed/stage.py", base, lean)
    run("phase_sponge/stage.py", base, lean)
    (lean / "Lvm6Inner4Out.lean").write_bytes(run("emitter.py", base / "Lvm6Inner4Out.lean"))
    (lean / "JointCircuitComponents.lean").write_bytes(
        run("circuit/components.py", base / "Lvm6Inner4Node.lean"))
    # Drop only the retired node implication and certificates. The new
    # extractor still uses expanded_header, joint_choice and Binding.opening.
    node = lean / "PackedNodeRelation.lean"
    cut(node, "theorem node_of_header ", "private theorem mode_append ")
    cut(node, "theorem Packet.Valid.node ", "end Packed674.Machine")
    cut(lean / "PackedBundle0362.lean", "theorem jointExtract_of_eligible ", "end\nend Packed674.Machine")
    last = lean / "PackedBundle0363.lean"
    cut(last, "section ScopePackedJointExtractCertificate\n", "section ScopePackedOpeningLaw\n")
    s = last.read_text()
    last.write_text(s[:s.index("section ScopePackedJointExtract\n")].rstrip() + "\n")

    # The diagnostic recursive verifier required the old terminal theorem.
    # Preserve the shared definitions used by the joint machine certificate.
    shutil.copyfile(HERE.parent / "unary/Fast.lean", lean / "Fast.lean")
    cut(lean / "Fast.lean", "def fast : Lvm.T.SProg", "end Packed674.Unary.Fast")
    omitted = {"JointTypedMap", "JointXBaseline", "JointPrivate", "JointParameters"}
    for f in HERE.glob("Joint*.lean"):
        if f.stem not in omitted and (wiring or f.stem != "JointWiring"):
            shutil.copyfile(f, lean / f.name)
    cut(lean / "JointSecurity.lean", "theorem recursive_secure ", "theorem recursive_complete ")
    cut(lean / "JointEntry.lean", "/-- An interface for the missing machine", "end Packed674.JointInner")
    if wiring:
        run("solution.py", rendered, lean, *wiring)
    deps, order = graph(lean)
    if wiring:
        # Keep only the actual import closure of the challenge module.
        live = {"Solution"}
        for name in reversed(order):
            if name in live:
                live.update(deps[name])
        for name in deps.keys() - live:
            (lean / (name + ".lean")).unlink()
    return lean, claim


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("entry", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--partial", action="store_true", help="development stage without Solution")
    mode.add_argument("--wiring", nargs=2, metavar=("MODULE", "THEOREM"),
                      default=("JointWiring", "Packed674.JointInner.Circuit.wiring"))
    args = parser.parse_args()
    tree = (args.run / "work/tree").resolve(strict=True)
    out = args.entry.resolve()
    if out == FINAL or out.is_relative_to(tree):
        parser.error("use a separate staging directory")
    with tempfile.TemporaryDirectory() as work:
        lean, claim = assemble(tree, Path(work), None if args.partial else args.wiring)
        check_sizes(lean, claim, out)
        dest = out / "lean"
        if dest.exists():
            extra = {f.name for f in dest.iterdir()} - {f.name for f in lean.iterdir()}
            if extra:
                parser.error(f"unexpected files in {dest}, use a clean target: {sorted(extra)}")
        dest.mkdir(exist_ok=True, parents=True)
        for f in [claim, *lean.iterdir()]:
            target = out / f.relative_to(work)
            if not target.is_file() or target.read_bytes() != f.read_bytes():
                shutil.copyfile(f, target)
    print(f"Staged {dest}. " + ("Partial build, no Solution." if args.partial else
                               "Lean compilation and rf-cert are separate checks."))


if __name__ == "__main__":
    main()

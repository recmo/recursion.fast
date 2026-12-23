"""Generate Solution from a rendered challenge and an explicit terminal wiring theorem.

The output directory must already contain verify.sh's development sources.
Print the additional local modules in dependency order for the caller to compile.
"""
import argparse
from pathlib import Path
import re
import shutil


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("challenge", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("module")
    parser.add_argument("theorem")
    args = parser.parse_args()
    if not re.fullmatch(r"Joint\w+", args.module):
        parser.error("expected a Joint module name")
    if not re.fullmatch(r"[a-zA-Z_][\w']*(?:\.[a-zA-Z_][\w']*)*", args.theorem):
        parser.error("expected a Lean theorem name")
    src = Path(__file__).resolve().parent
    known = {p.stem for p in args.out.glob("*.lean")}
    if not {"JointXReady", "JointFinish"} <= known or "Solution" in known:
        parser.error("expected fresh verify.sh sources")
    pending = set()
    order = []

    def visit(name):
        if name in known:
            return
        if name in pending:
            parser.error(f"cyclic module dependency at {name}")
        path = src / f"{name}.lean"
        if not path.is_file():
            parser.error(f"missing wiring dependency {path}")
        pending.add(name)
        for dep in re.findall(r"^\s*(?:public\s+)?import\s+(Joint\w+)\b",
                              path.read_text(), re.MULTILINE):
            visit(dep)
        pending.remove(name)
        known.add(name)
        order.append(path)

    visit(args.module)
    view = "Packed674.JointInner.View"
    emit = "Packed674.JointInner.Emit"
    imports = dict.fromkeys(["RecursionFast.Contract", "JointXReady", "JointFinish", args.module])
    changes = {
        "import RecursionFast.Contract": "\n".join(f"import {m}" for m in imports),
        "def submission : Submission := sorry":
            f"def submission : Submission :=\n  {view}.submission ({view}.endProgram {emit}.finishJoint)",
        "theorem certified : CertificateR declared submission := sorry":
            "theorem certified : CertificateR declared submission := by\n"
            "  have eq : declared = Lvm6.XB.declared6B := rfl\n"
            "  rw [eq]\n"
            f"  exact {view}.certificate_of_wiring {emit}.finishJoint\n"
            f"    {emit}.finish_sem {emit}.finish_static {args.theorem}",
    }
    solution = args.challenge.read_text()
    for before, after in changes.items():
        if solution.count(before) != 1:
            parser.error(f"unexpected challenge layout near {before!r}")
        solution = solution.replace(before, after)
    for path in order:
        shutil.copyfile(path, args.out / path.name)
        print(path.stem)
    (args.out / "Solution.lean").write_text(solution)


if __name__ == "__main__":
    main()

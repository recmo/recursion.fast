"""Install the 17/11/9 Rust modules and derive the basis table from Lean."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from typed_pack import pack

here = Path(__file__).resolve().parent
packed = here.parents[1]


def install(crates, dest):
    dest.mkdir(parents=True, exist_ok=True)
    for path in (here / "fast11").glob("*.rs"):
        shutil.copyfile(path, dest / path.name)
    shutil.copyfile(here.parent / "sparse/layout.rs", dest / "layout.rs")
    shutil.copyfile(packed / "opening.rs", dest / "opening.rs")
    shared(crates, dest)


def stage(crates, dest, matrix):
    sparse = here.parent / "sparse"
    install(crates, dest)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        data = Path(tmp)
        subprocess.run([sys.executable, "-B", sparse / "eliminate.py", matrix, data], check=True)
        subprocess.run(["rustc", "--edition", "2024", "-O", sparse / "eliminate_equiv.rs",
                        "-o", data / "equiv"], check=True)
        subprocess.run([data / "equiv", data / "reference.bin", data], check=True)
        columns = data / "CompactColumns.lean"
        subprocess.run([sys.executable, "-B", here / "compact_columns.py", data, columns], check=True)
        if columns.read_bytes() != (packed.parent / "lean/CompactColumns.lean").read_bytes():
            raise ValueError("matrix and Lean column substitution differ")
        (dest / "reduced.bin").write_bytes(pack((data / "matrix.raw").read_bytes()))
        shutil.copyfile(data / "keep.bin", dest / "keep.bin")


def shared(crates, dest):
    for name in ("bridge_shared", "tree_shared"):
        shutil.copyfile(packed / f"{name}.rs", dest / f"{name}.rs")
    for name in ("typed", "typed_sum", "sponge", "sponge_gkr", "stack"):
        path = here / f"{name}.rs"
        shutil.copyfile(path, dest / path.name)
    with (dest / "tau.rs").open("w") as out:
        subprocess.run([sys.executable, "-B", packed / "joint/native/tau.py",
                        crates / "../../submissions/final/lean/Lvm6TowerBridge.lean"],
                       stdout=out, check=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("crates", type=Path)
    parser.add_argument("dest", type=Path)
    parser.add_argument("matrix", type=Path)
    args = parser.parse_args()
    stage(args.crates.resolve(), args.dest, args.matrix)

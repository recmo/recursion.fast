"""Stage the L0 tree experiment with the same packed crates as fast11."""
import argparse
from pathlib import Path
import shutil

here = Path(__file__).resolve().parent
fast = here.parents[1] / "fast11"
packed = here.parents[3]


def stage(crates, dest, baseline=False):
    src = dest / "src"
    src.mkdir(parents=True, exist_ok=True)
    (dest / "Cargo.toml").write_text(f"""[package]
name = "bench_l0"
version = "0.1.0"
edition = "2024"
[workspace]
[dependencies]
r3core = {{ path = "{crates}/r3core", features = ["p17"] }}
fs6 = {{ path = "{crates}/fs6", features = ["p17"] }}
verifier = {{ path = "{crates}/verifier" }}
primitives = {{ package = "experimental_primitives", path = "{crates}/primitives" }}
parallel = {{ package = "experimental_parallel", path = "{crates}/parallel" }}
""")
    for name in ("domain", "profile", "tree"):
        shutil.copyfile(fast / f"{name}.rs", src / f"{name}.rs")
    shutil.copyfile(here / "bench.rs", src / "bench.rs")
    suffix = "const SUFFIX: usize = 64;" if baseline else "use profile::SUFFIX;"
    (src / "main.rs").write_text(suffix + "\n" + (here / "main.rs").read_text())
    shutil.copyfile(packed / "tree_shared.rs", src / "tree_shared.rs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("crates", type=Path)
    parser.add_argument("dest", type=Path)
    parser.add_argument("--baseline", action="store_true", help="use #1053's 64-byte suffix")
    args = parser.parse_args()
    stage(args.crates.resolve(), args.dest.resolve(), args.baseline)

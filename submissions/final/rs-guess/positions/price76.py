"""Generate and check the refitted 14/11/9 radius proof and its domain bridge."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
research = here.parent


def build(lake, kernel, dst, jobs):
    sys.path.insert(0, str(research))
    import radius_build
    import radius_local

    dst.mkdir(parents=True)
    incidence = [dst / "first.json", dst / "mid.json"]
    for mode, output in zip(("--core", "--rungs"), incidence, strict=True):
        subprocess.run([sys.executable, "-B", "radius_greedy.py", mode, "--refit",
                        "--incidence", output], check=True, cwd=research)
    radius_local.build(dst, lake, pair_rows=True, wide=radius_local.REFIT,
                       incidence=incidence, scalar_tables=True, l2_tables=True,
                       jobs=jobs, greedy=True)
    names = list(radius_build.closure(dst, "RadiusCombined"))
    (dst / "order.txt").write_text("\n".join(names) + "\n")
    (dst / "Refit76.lean").write_text((here / "Refit76.lean.in").read_text())
    paths = os.pathsep.join([str(dst), str(kernel), os.environ["LEAN_PATH"]])
    subprocess.run(["lean", "-j1", "-s524288", "-o", "Refit76.olean", "Refit76.lean"],
                   env=dict(os.environ, LEAN_PATH=paths), cwd=dst, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("lake", "kernel", "dst"):
        parser.add_argument(arg, type=lambda s: Path(s).resolve())
    parser.add_argument("--jobs", type=int, default=2)
    build(**vars(parser.parse_args()))

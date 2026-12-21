"""Local certificate and assembly checks, invoked by rf-cert inside Bubblewrap."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
HARNESS = ROOT / "harness"
KERNELS = ROOT / ".lake/yukon/kernels"
sys.path.insert(0, str(HARNESS))
import evaluate  # noqa: E402
from rfh import prover  # noqa: E402


def setup():
    subprocess.run(["lake", "exe", "cache", "get"], check=True)
    subprocess.run(["bash", HARNESS / "org-setup.sh", ROOT], check=True,
                   env=dict(os.environ, RF_ORG_SERVICE="0"))
    subprocess.run(["bash", HARNESS / "ci/build-kernels.sh", KERNELS], check=True)


def check(track, quick):
    entry = ROOT / "submissions" / track
    assembly = entry / "prover"
    if track == "example":
        entry = ROOT / "tests/harness/ws-entry"
        assembly = HARNESS / "toy-prover/honest"

    season = tomllib.loads((HARNESS / "season.toml").read_text())
    print(evaluate.entry_caps(entry, season["entry"]), flush=True)
    out = Path("/results")
    if quick:
        subprocess.run([sys.executable, "-I", HARNESS / "render-challenge.py",
                        HARNESS / "challenge/Challenge.lean.in", entry / "claim.json",
                        out / "Challenge.lean"], check=True)
        subprocess.run([sys.executable, "-I", ROOT / "scripts/source-rule.py",
                        entry / "lean"], check=True)
    else:
        env = subprocess.check_output(["bash", HARNESS / "ci/build-kernels.sh",
                                       "--env-only", KERNELS], text=True)
        tools = dict(line.split("=", 1) for line in env.splitlines())
        report = out / "certificate.json"
        subprocess.run([sys.executable, "-I", HARNESS / "evaluate.py", "cert",
                        "--org", ROOT, "--entry", entry, "--work", out / "work",
                        "--out", report], env={**os.environ, **tools}, check=True)
        # The harness also exits zero for provisional certificates.
        if json.loads(report.read_text())["status"] != "ok":
            sys.exit("Certificate was not fully checked.")

    ok, info = prover.build(str(assembly), str(out), season["memory"]["prover"],
                            season["caps"]["build_s"], season["caps"]["setup_cap"])
    (out / "prover.json").write_text(json.dumps(info, indent=2) + "\n")
    if not ok:
        sys.exit(f"Prover build failed: {info}")
    print(f"Linked prover ({info['binary_bytes']} bytes).")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["setup", "example", "final", "every"])
    parser.add_argument("--quick", action="store_true", help="skip certificate verification")
    args = parser.parse_args()
    try:
        if args.action == "setup":
            setup()
        else:
            check(args.action, args.quick)
    except (evaluate.Reject, subprocess.CalledProcessError) as error:
        sys.exit(str(error))

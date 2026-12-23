"""Check the ordinary merge at the stream statement with the compiled badge."""
import os
from pathlib import Path
import subprocess
import sys


def main(badge, stream, step):
    vk = (stream / "vk.hex").read_text().strip()
    ids = (stream / "statements").read_bytes()
    proof = stream / f"proof-{step}.bin"
    if not 3 <= step <= len(ids) // 32:
        raise ValueError("missing recursive statement")
    with subprocess.Popen(
        [badge, "--serve"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        env=dict(os.environ, LEAN_NUM_THREADS="1"), text=True,
    ) as proc:
        for i, expected in [(step - 1, "reject"), (step, "accept")]:
            statement = ids[32 * (i - 1):32 * i].hex()
            print(vk, statement, proof, file=proc.stdin, flush=True)
            verdict, ns = proc.stdout.readline().split()
            print(f"statement {i}, proof {step}: {verdict} ({ns} ns)")
            if verdict != expected:
                raise ValueError(f"expected {expected} for statement {i}")
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("badge failed")


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]), int(sys.argv[3]))

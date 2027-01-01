"""Local diagnostic only. Sample a Gate-built Linux x86-64 badge on a saved stream."""
from array import array
from bisect import bisect_right
from collections import Counter
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

loader, badge, stream = map(lambda s: Path(s).resolve(), sys.argv[1:])
runs = int(os.getenv("PROFILE_RUNS", "150"))
if runs < 1:
    raise ValueError("PROFILE_RUNS must be positive")
if (stream / "statement").is_file():
    statement = (stream / "statement").read_text().strip()
    proof = stream / "proof.bin"
else:
    statement = (stream / "statements").read_bytes()[-32:].hex()
    proof = stream / "proof-16.bin"
line = f"{(stream / 'vk.hex').read_text().strip()} {statement} {proof}\n"
times = []
symbols = subprocess.check_output(["nm", "-n", badge], text=True)
table = sorted((int(address, 16), name) for parts in map(str.split, symbols.splitlines())
               if len(parts) == 3 for address, typ, name in [parts] if typ in "tT")
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path / ".lake").mkdir()
    samples = path / ".lake/pc"
    so = path / "sample.so"
    subprocess.run(["cc", "-O2", "-shared", "-fPIC", Path(__file__).with_name("sample76.c"),
                    "-o", so, "-ldl"], check=True)
    with subprocess.Popen([loader, "--preload", so, badge, "--serve"], cwd=path,
                          env=dict(os.environ, LEAN_NUM_THREADS="1"),
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        for i in range(1 + runs):
            proc.stdin.write(line)
            proc.stdin.flush()
            result = proc.stdout.readline()
            if not result.startswith("accept"):
                raise RuntimeError(result)
            if i == 0:
                cut = samples.stat().st_size // 8
            else:
                times.append(int(result.split()[1]) / 1e6)
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("badge failed")
    pc = array("Q", samples.read_bytes())


def profile(events, repetitions):
    counts = Counter()
    for addr in events:
        offset = addr - pc[0]
        idx = bisect_right(table, (offset, "~")) - 1
        if idx < 0:
            counts["external"] += 1
            continue
        base, name = table[idx]
        counts[name if offset - base < 100000 else "external"] += 1
    for name, count in counts.most_common(16):
        print(count, f"{100*count/len(events):.2f}%", f"{count/repetitions:.2f} samples/check", name)


# The first word is the load address. Startup includes the first proof
# here, unlike the independent warm-up used by reader_bench76.py.
if os.getenv("PROFILE_STARTUP") == "1":
    print(cut - 1, "samples during startup and the first check")
    profile(pc[1:cut], 1)
print(len(pc)-cut, "samples after the first check", runs, "runs, median ms", median(times))
profile(pc[cut:], runs)

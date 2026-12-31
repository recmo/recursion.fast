"""Local diagnostic only. Sample a Gate-built Linux x86-64 badge on a saved stream."""
from array import array
from bisect import bisect_right
from collections import Counter
import os
from pathlib import Path
import subprocess
import sys
import tempfile

loader, badge, stream = map(lambda s: Path(s).resolve(), sys.argv[1:])
line = " ".join([(stream / "vk.hex").read_text().strip(),
                 (stream / "statements").read_bytes()[-32:].hex(),
                 str(stream / "proof-16.bin")]) + "\n"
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
        for i in range(151):
            proc.stdin.write(line)
            proc.stdin.flush()
            result = proc.stdout.readline()
            if not result.startswith("accept"):
                raise RuntimeError(result)
            if i == 0:
                cut = samples.stat().st_size // 8
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("badge failed")
    pc = array("Q", samples.read_bytes())
counts = Counter()
for addr in pc[cut:]:
    offset = addr - pc[0]
    idx = bisect_right(table, (offset, "~")) - 1
    base, name = table[idx]
    counts[name if 0 <= offset-base < 100000 else "external"] += 1
print(len(pc)-cut, "samples after the first check")
for name, count in counts.most_common(16):
    print(count, f"{100*count/(len(pc)-cut):.2f}%", name)

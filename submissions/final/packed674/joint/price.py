"""Reprice the baseline trial grids and emit fresh Lean kernel checks."""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()
plan = Path(__file__).with_name("JointParameters.lean").read_text()
print("import PackedBands\nnamespace Lvm6.Balanced.Adaptive.DensePrefix.HalfStack")
print("set_option maxHeartbeats 6000000\nset_option maxRecDepth 8192")
print("set_option exponentiation.threshold 32768")


def lower(y, p, q):
    v = p-q
    for _ in range(48):
        y = y*y >> 100
        bit = y >= 2**101
        v = 2*v + bit
        y >>= bit
    return v


rows = re.findall(r'⟨(\d+),\d+,\d+,\d+,(\d+),(\d+),\d+,\d+,2\^(\d+),(\d+),', plan)
assert len(rows) == 3
for i, row in enumerate(rows):
    n, d, m, log, loss = map(int, row)
    keep = 2**log
    print(f"def layer{i} : Layer := ⟨{n},{d},{m},{keep},{loss}⟩")
    trials = {}
    for key, raw in re.findall(rf'def (test{i}_\d+) : RawTrial := (.*)', source):
        trials[key] = [lower(*map(int, t)) for t in re.findall(r'⟨(\d+),(\d+),(\d+)⟩', raw)]

    def price(match):
        name, _, size, weight, a, b, v, _ = match[1].split(',')
        t = int(size)
        x, y, z, lx, lu = trials[name]
        assert [x, y, z] == list(map(int, (a, b, v)))
        k = max(x, z, 3*x+y-z)
        fee = -(-k*(t*loss*(d+1)*keep + m*(t*(t-1)//2)*1000)//(1000*keep))
        cost = -lu*n-lx*(t-1)*(d+1)+fee
        return f'⟨{name},{fee},{t},{weight},{a},{b},{v},{cost}⟩'

    bands = re.findall(rf'^def band{i}_\d+ : RawBand := .*$', source, re.M)
    assert len(bands) == [32, 29, 29][i]
    for line in bands:
        print(re.sub(r'⟨(test[^⟩]+)⟩', price, line))
    print(f"def rows{i} := [" + ", ".join(f"band{i}_{j}" for j in range(len(bands))) + "]")
    print(f"theorem covered{i} : bandsOK rows{i} = true := by decide +kernel")
    print(f"theorem checked{i} : rows{i}.all (fun b => b.check layer{i}) = true := by decide +kernel")
print("end Lvm6.Balanced.Adaptive.DensePrefix.HalfStack")

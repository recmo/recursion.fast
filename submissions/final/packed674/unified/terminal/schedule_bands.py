"""Reprice only the changed terminal layer using the packed kernel's trials."""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()
plan = Path(__file__).with_name('schedule.lean').read_text()
line = re.search(r'def last : Row :=\s*⟨([^⟩]+)⟩', plan)[1].split(',')
n,d,m,loss = (int(line[i]) for i in [0,4,5,9])
retained = 2 ** int(line[8].split('^')[1])

print('''import PackedBands
import schedule
namespace Lvm6.Balanced.Adaptive.DensePrefix.TerminalSchedule
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 32768
def target : Layer :=
  let r := Packed674.TerminalSchedule.last
  ⟨r.n,r.degree,r.agreement,r.retained,r.loss⟩''')


def lower(y, p, q):
    v = p-q
    for _ in range(48):
        y = y*y >> 100
        bit = y >= 2**101
        v = 2*v + bit
        y >>= bit
    return v


logs = {}
for key, raw in re.findall(r'def (test2_\d+) : RawTrial := (.*)', source):
    logs[key] = [lower(*map(int, t)) for t in re.findall(r'⟨(\d+),(\d+),(\d+)⟩', raw)]


def price(match):
    name, _, size, weight, a, b, v, _ = match[1].split(',')
    t = int(size)
    x, y, z, lx, lu = logs[name]
    assert [x, y, z] == list(map(int, (a, b, v)))
    k = max(x,z,3*x+y-z)
    fee = -(-k*(t*loss*(d+1)*retained + m*(t*(t-1)//2)*1000)//(1000*retained))
    cost = -lu*n-lx*(t-1)*(d+1)+fee
    return f'⟨{name},{fee},{t},{weight},{a},{b},{v},{cost}⟩'


bands = re.findall(r'^def band2_\d+ : RawBand := .*$', source, re.M)
assert (len(logs),len(bands)) == (70,29)
for line in bands:
    print(re.sub(r'⟨(test[^⟩]+)⟩', price, line))
print('def priced := [' + ','.join(f'band2_{j}' for j in range(len(bands))) + ']')
print('''theorem covered : bandsOK priced = true := by decide +kernel
theorem checked : priced.all (fun b => b.check target) = true := by decide +kernel
theorem valid : ∀ b ∈ priced, b.mix.Valid target.n (2^64) target.d target.m target.N target.loss :=
  fun b hb => RawBand.valid b target (List.all_eq_true.mp checked b hb)
end Lvm6.Balanced.Adaptive.DensePrefix.TerminalSchedule''')

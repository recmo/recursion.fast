"""Audit the raw output, including compact wire accounting and fixture identity."""
import csv
import hashlib
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
writer = csv.writer(sys.stdout,lineterminator='\n')
def milliseconds(match):
    return round(float(match[1])*{'s':1000,'ms':1,'µs':0.001}[match[2]],6)

def count(trace):
    data = trace.read_bytes()
    i = n = 0
    while i < len(data):
        i += 40 + int.from_bytes(data[i:i+8],'little')
        n += 1
    assert i == len(data)
    return n

writer.writerow(['stage','profile','trial','prover_ms','reader_ms','proof_bytes',
                 'queries','trace_bytes','L0_paths','L1_paths','L2_paths','sha256'])
for side in ('master','76'):
    root = out/side
    pi,trace = root/'joint.bin',root/'joint.trace'
    for i in [1,2,3]:
        log = (root/f'run{i}').read_text()
        timing = re.search(r'prover ([0-9.]+)(\w+)',log)
        size,n = map(int,re.search(r'joint bytes (\d+) queries (\d+)',log).groups())
        assert pi.stat().st_size==size and n==count(trace)
        writer.writerow(['intermediate',side,i,milliseconds(timing),'',size,n,trace.stat().st_size,
                         '','','',hashlib.sha256(pi.read_bytes()).hexdigest()])
profiles = (14,13,12,9)
assert len({hashlib.sha256((out/f't{c}/open').read_bytes()).digest() for c in profiles}) == 4
for seed in range(739391,739394):
    for c in profiles:
        root = out/f't{c}'/str(seed)
        log = (root/'log').read_text()
        assert 'eight negative checks passed' in log
        p = re.search(r'opening ([0-9.]+)(\w+), logical (\d+), compact (\d+), siblings \[(\d+), (\d+), (\d+)\]',log)
        v = re.search(r'dense reference replay ([0-9.]+)(\w+)',log)
        proof,trace = root/'compact.bin',root/'opening.trace'
        size = proof.stat().st_size
        assert int(p[3]) == (root/'logical.bin').stat().st_size and int(p[4]) == size
        paths = list(map(int,p.groups()[4:]))
        draws = 17 if c==9 else 15
        assert int(p[3])-size == 168 + (16-c)*16*draws - 48
        assert int(p[3])-sum(paths) == (14520 if c==9 else 13768)
        writer.writerow(['opening',c,seed,milliseconds(p),milliseconds(v),size,count(trace),
                         trace.stat().st_size,*paths,hashlib.sha256(proof.read_bytes()).hexdigest()])

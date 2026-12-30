"""Check serialized openings and signed-trace input lengths."""
import csv
import hashlib
from pathlib import Path
import re
from statistics import median
import sys

out = Path(sys.argv[1])
writer = csv.writer(sys.stdout, lineterminator='\n')
writer.writerow(['profile', 'seed', 'bytes', 'paths0', 'paths1', 'paths2',
                 'fixed', 'prover_s', 'reader_ms', 'calls', 'trace_bytes', 'sha256'])
profiles = [('short444', 13168), ('short434', 11390), ('shortpaid', 11390),
                       ('full444', 14400), ('full434', 12750), ('fullpaid', 12750)]
if '--fit97' in sys.argv:
    profiles = [('fit97paid', 11870)]
for profile, fixed in profiles:
    rows = []
    for seed in range(739391, 739394):
        root = out/profile/str(seed)
        log = (root/'log').read_text()
        assert log.endswith('eight negative checks passed\n')
        proof = (root/'compact.bin').read_bytes()
        m = re.search(r'opening ([.\d]+)s, logical (\d+), compact (\d+), siblings \[(\d+), (\d+), (\d+)\]', log)
        paths = list(map(int, m.groups()[3:]))
        assert (root/'logical.bin').stat().st_size == int(m[2])
        assert len(proof) == int(m[3]) == fixed + sum(paths)
        ms = float(re.search(r'dense reference replay ([.\d]+)ms', log)[1])
        trace = (root/'opening.trace').read_bytes()
        pos = calls = 0
        while pos < len(trace):
            pos += 40 + int.from_bytes(trace[pos:pos+8], 'little')
            calls += 1
        assert pos == len(trace)
        row = [len(proof), *paths, fixed, float(m[1]), ms, calls, pos]
        rows.append(row)
        writer.writerow([profile, seed, *row, hashlib.sha256(proof).hexdigest()])
    print(profile, *map(median, zip(*rows)), file=sys.stderr)

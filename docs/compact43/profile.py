"""Summarize one completed bench-secure.py run directory with LVM6_R5_LAPS."""
import ast
import csv
import json
from pathlib import Path
import re
import sys

writer = csv.writer(sys.stdout, lineterminator='\n')
writer.writerow(['build','mode','step','wall_s','pi_bytes','trace','witness','commit0',
                 'gkr','sponge','typed','open_inclusive','child_commit1','child_commit2',
                 *(f'L{i}_{key}' for i in range(3) for key in ('prep_domain','eval','merkle'))])
for path in map(Path, sys.argv[1:]):
    result = json.loads((path/'result.json').read_text())
    for mode in ('timed', 'secure'):
        for r in result[mode]:
            i = r['step']
            log = (path/f'{mode}{i}'/'log').read_text()
            stats = log.splitlines()[-1].split(' | ')[-1].split(' startup')[0]
            phases = dict(x.rsplit(' ', 1) for x in stats.split(', '))
            inner = [dict(ast.literal_eval(s))['commit'] for s in
                     re.findall(r'r5 open level \d laps (.*)', log)]
            detail = [float(t)*{'s':1, 'ms':.001, 'µs':1e-6}[unit] for line in
                      log.splitlines() if line.startswith('profile L') for t,unit in
                      re.findall(r'([\d.]+)(ms|µs|s)', line)]
            assert len(inner) == 2
            writer.writerow([path.parent.name,mode,i,round(r['seconds'],6),r['pi_bytes'],
                r['queries'],*(phases.get(k,'') for k in ('witness','commit','6.2 tree',
                '6.3 sponge','6.4a typed','open')), *inner,
                *([f'{v:.6f}' for v in detail] or [''] * 9)])

"""Audit serialized trial sizes and write a reproducible sample table."""
from pathlib import Path
import csv
import hashlib
import re
import sys
from statistics import median

def parse(base,profile,seed):
    folder=base/f'{profile}-{seed}'
    data=(folder/'trial.bin').read_bytes()
    log=(folder/'log').read_text()
    if not log.endswith('checked endpoints and seven mutations\n'):
        raise ValueError(f'incomplete trial {folder}')
    def groups(pattern):
        m=re.search(pattern,log)
        if not m:
            raise ValueError(f'missing {pattern} in {folder}')
        return m.groups()
    elapsed,front,opening,p0,p1,p2,n=groups(
        r'prove ([.\d]+)s front (\d+) opening (\d+) siblings \[(\d+), (\d+), (\d+)\] total with reveal (\d+)')
    read,unit,calls=groups(r'dense replay ([.\d]+)(ms|s) queries (\d+)')
    gkr,gunit,raw=groups(r'GKR ([.\d]+)(ms|s) (\d+) bytes')
    front,opening,p0,p1,p2,n=map(int,(front,opening,p0,p1,p2,n))
    reveal=59 if profile=='five' else 0
    if n!=len(data) or n!=front+opening+reveal:
        raise ValueError(f'inconsistent wire length {folder}')
    fixed=opening-p0-p1-p2
    if (front,fixed,int(raw)) != ((4563,11982,5192) if reveal else (3549,13168,4000)):
        raise ValueError(f'unexpected fixed charges {folder}')
    return dict(seed=seed,profile=profile,bytes=n,front=front,reveal=reveal,
                fixed_opening=fixed,path0=p0,path1=p1,path2=p2,queries=int(calls),
                prover_s=float(elapsed),gkr_ms=round(float(gkr)*(1000 if gunit=='s' else 1),6),
                reader_ms=round(float(read)*(1000 if unit=='s' else 1),6),
                sha256=hashlib.sha256(data).hexdigest())

def main(base):
    rows=[parse(base,p,s) for s in range(739391,739397) for p in ('six','five')]
    writer=csv.DictWriter(sys.stdout,fieldnames=rows[0],lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    for p in ('six','five'):
        print(p, {k:median(r[k] for r in rows if r['profile']==p)
              for k in ('bytes','prover_s','reader_ms','queries','gkr_ms')},file=sys.stderr)
    diff=[y['bytes']-x['bytes'] for x,y in zip(rows[::2],rows[1::2],strict=True)]
    print('paired differences',diff,'median',median(diff),file=sys.stderr)

if __name__=='__main__':
    main(Path(sys.argv[1]))

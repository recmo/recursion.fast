"""Incrementally check a stage.py tree under a shared build lock, then optionally compare.

The development cache key is the same transitive source digest as compile_front.py.
Only the new entry's olean directory and the organiser's dependencies are exposed
to Lean. No build products go under entry/.
"""
import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time

WORK = Path('.lake/674work').resolve()
HERE = Path(__file__).resolve().parent


def run(cmd, args, env, cwd, out):
    sp.run(['bash','-c','ps -eo pid,etime,rss,comm --sort=-rss | head'],stdout=out,check=True)
    return sp.run(['flock','-o',args.lock,*cmd],cwd=cwd,env=env,stdout=out,stderr=sp.STDOUT).returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage',type=Path)
    parser.add_argument('--cache',type=Path,action='append',default=[])
    parser.add_argument('--lock',default='/tmp/rf674-shared-build2.lock')
    parser.add_argument('--threads',type=int,choices=[1,2],default=1)
    parser.add_argument('--compare',action='store_true')
    parser.add_argument('--plan',action='store_true')
    parser.add_argument('--lean-path',type=Path,help='file containing organiser LEAN_PATH')
    args=parser.parse_args()
    stage=args.stage.resolve()
    data=json.loads((stage/'manifest.json').read_text())
    entry=stage/'entry'
    source=entry/'lean'
    obj=stage/'olean'
    logs=stage/'logs'
    start=time.monotonic()
    def report(*a):
        print(f'{time.monotonic()-start:8.2f}s',*a,flush=True)
    files={str(f.relative_to(entry)):sha256(f.read_bytes()).hexdigest()
           for f in entry.rglob('*') if f.is_file()}
    if files != data['entry_sha256']:
        raise SystemExit('Stage changed after assembly. Regenerate with stage.py.')
    graph=data['dependencies']
    if set(graph) != {f.stem for f in source.glob('*.lean')}:
        raise SystemExit('Incomplete module manifest')
    order=list(TopologicalSorter(graph).static_order())
    keys={}
    cached={}
    caches=[obj,*[p.resolve()/'olean' for p in args.cache],WORK/'fast120/olean']
    for m in order:
        src=(source/(m+'.lean')).read_bytes()
        deps=set(re.findall(r"^import\s+([\w'.]+)",src.decode(),re.M)) & graph.keys()
        if deps != set(graph[m]):
            raise SystemExit(f'Import mismatch in {m}')
        key=sha256(src+b''.join(keys[d] for d in sorted(deps))).digest()
        keys[m]=key
        for c in caches:
            stamp=c/(m+'.key')
            if not stamp.is_file() or stamp.read_bytes()!=key or not (c/(m+'.olean')).is_file():
                continue
            origin=c.parent/('entry/lean' if (c.parent/'entry').is_dir() else '.')/(m+'.lean')
            if not origin.is_file() or origin.read_bytes()!=src:
                continue
            cached[m]=c
            break
    report(len(order),'modules,',len(cached),'exact cache hits,',len(order)-len(cached),'to check')
    if args.plan:
        return
    obj.mkdir(exist_ok=True)
    logs.mkdir(exist_ok=True)
    for artifact in obj.glob('*.olean'):
        if cached.get(artifact.stem)!=obj:
            raise SystemExit(f'Unverified build product {artifact}. Restage the entry.')
    raw=args.lean_path.read_text().strip() if args.lean_path else os.getenv('LEAN_PATH')
    if not raw:
        raw=sp.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    roots=[Path(v).resolve() for v in raw.split(os.pathsep) if v]
    roots=[v for v in roots if not v.is_relative_to(WORK)]
    for v in roots:
        if any((v/(m+'.olean')).exists() for m in graph):
            raise SystemExit(f'Organiser path contains entry modules: {v}')
    base=os.pathsep.join(map(str,roots))
    (stage/'organiser-path').write_text(base+'\n')
    env=dict(os.environ,LEAN_PATH=str(obj)+os.pathsep+base,LEAN_NUM_THREADS=str(args.threads))
    for m,c in cached.items():
        if c!=obj:
            for ext in ('.olean','.key'):
                shutil.copyfile(c/(m+ext),obj/(m+ext))
    for j,m in enumerate(order):
        if m in cached:
            continue
        path=logs/(m+'.log')
        report('checking',j+1,m)
        tmp=logs/(m+'.olean')
        with path.open('wb') as out:
            rc=run(['lean',f'-j{args.threads}','-o',tmp,m+'.lean'],args,env,source,out)
        if rc:
            report('FAILED',m,'code',rc,'see',path)
            sys.exit(1)
        tmp.replace(obj/(m+'.olean'))
        (obj/(m+'.key')).write_bytes(keys[m])
    report('Build complete',stage)
    if args.compare:
        if data['diagnostic']:
            raise SystemExit('Diagnostic entry has no certificate')
        cmd=['bash',HERE/'compare_exports.sh',stage,entry/'claim.json']
        with (stage/'compare.log').open('wb') as out:
            rc=run(cmd,args,dict(os.environ,LEAN_PATH=base),Path.cwd(),out)
        report('Comparator exit',rc,'see',stage/'compare.log')
        sys.exit(rc)


if __name__=='__main__':
    main()

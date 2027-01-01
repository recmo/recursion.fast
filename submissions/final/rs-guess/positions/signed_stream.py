"""Run a signed development stream.

MATCHED76=1 shares steps 1–15 between AVX2 master and the 14/11/9 build.
Set REFERENCE1053=1 as well to include the historical 17/11/9 terminal
from ref1053/linked. All builds must share intermediate assembly and setup tables.
Each terminal makes its own signatures, so replay uses the same fixed order.
"""
from pathlib import Path
import runpy
import subprocess
import sys
import os
import time
import json

bench = runpy.run_path(str(Path(__file__).resolve().parents[2]/'tools/bench-secure.py'))
control = bench['control']

def request(binary,work,env,inputs,vk,i):
    work.mkdir()
    (work/'vk.hex').write_text(vk+'\n')
    with (work/'log').open('wb') as log, subprocess.Popen(
            [binary,'first' if i==1 else 'step',work],cwd=work,env=env,
            stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=log) as proc:
        try:
            assert proc.stdout.readline()==b'ready\n',work
            for name,value in inputs.items():
                (work/name).write_bytes(value)
            start=time.monotonic()
            result,_=proc.communicate(b'go\n',timeout=1200)
            elapsed=time.monotonic()-start
            assert proc.returncode==0 and result.strip()==b'done',work
        finally:
            if proc.poll() is None: proc.kill()
            (work/'oracle.key').unlink(missing_ok=True)
    data=(work/'proof.bin').read_bytes()
    return data,statements[i-1].hex(),dict(step=i,seconds=elapsed,bytes=len(data))

dest, setup = map(lambda x:Path(x).resolve(),sys.argv[1:3])
matched = os.getenv('MATCHED76') == '1'
if matched:
    prefix = dest/'avx76/linked'
    finals = ('master', 'avx76')
    if os.getenv('REFERENCE1053') == '1':
        finals += ('ref1053',)
elif os.getenv('JOINED76') == '1':
    prefix = dest/'control26/linked'
    finals = ('control26', 'public14', 'public15')
else:
    prefix = dest/'avx2'
    finals = ()
root = dest/'stream'
root.mkdir(mode=0o700)
sock = root/'oracle.sock'
env = dict(RF_SETUP=str(setup), RF_ORACLE=str(sock), LVM_THREADS='8')
seeds = [os.urandom(32) for i in range(16)]
(root/'seeds.json').write_text(json.dumps([s.hex() for s in seeds]))
paths=[]
for i,seed in enumerate(seeds):
    path=root/f'leaf-{i+1}.bin'
    path.write_bytes(bench['draws'].leaf_data(seed,1<<17))
    paths.append(path)
digest=bench['digest']
statements,_=digest.stream_statements(digest.leaf_digests(paths,dest/'service/release/rf-oracle',8))
(root/'statements').write_bytes(b''.join(statements))
with subprocess.Popen([dest/'service/release/rf-oracle','--socket',sock,'--io-timeout','1200'],
                      stdin=subprocess.PIPE, stdout=subprocess.PIPE,text=True) as svc:
    vk = next(x.split()[1] for x in control(svc,'','ready') if x.startswith('vk '))
    key = control(svc,'key','key ')[0].split()[1]
    stats=[]
    for i,seed in enumerate(seeds[:15],1):
        inputs={'leaf.json':b'{"n":131072}', 'leaf.bin':bench['draws'].leaf_data(seed,1<<17),
                'oracle.key':(key+'\n').encode()}
        if i>1:
            inputs.update({'prev.bin':proof, 'prev.stmt':(stmt+'\n').encode()})
        work=root/f'timed{i}'
        proof,stmt,rec=request(prefix,work,env,inputs,vk,i)
        control(svc,'drop','dropped')
        print(rec,flush=True)
        stats.append(rec)
        (root/'baseline.json').write_text(json.dumps(stats,indent=2))
    if finals:
        # Compare actual linked provers on the same checkpoint. Each makes
        # its own pair of signatures. Replay in precisely the same order.
        def finish_joined(mode, previous):
            for name in finals:
                work = root/f'{mode}16-{name}'
                files = {'leaf.json': b'{"n":131072}', 'leaf.bin': paths[15].read_bytes(),
                         'prev.bin': previous, 'prev.stmt': (stmt+'\n').encode()}
                if mode == 'timed':
                    files['oracle.key'] = (key+'\n').encode()
                env16 = dict(env, RF_SETUP=str(dest/name/'setup'))
                packet, _, rec = request(dest/name/'linked', work, env16, files, vk, 16)
                control(svc,'drop','dropped')
                if mode == 'secure' and packet != (root/f'timed16-{name}'/'proof.bin').read_bytes():
                    raise RuntimeError(f'replay differs for {name}')
                (work/'statement').write_text(statements[15].hex())
                print(mode, name, rec, 'proof', int.from_bytes(packet[:8],'little'), flush=True)
        finish_joined('timed',proof)
        control(svc,'replay','replay ready')
        for i in range(1,16):
            files={'leaf.json':b'{"n":131072}', 'leaf.bin':paths[i-1].read_bytes()}
            if i>1:
                files.update({'prev.bin':proof, 'prev.stmt':(statements[i-2].hex()+'\n').encode()})
            proof,_,rec=request(prefix,root/f'secure{i}',env,files,vk,i)
            control(svc,'drop','dropped')
            if proof != (root/f'timed{i}'/'proof.bin').read_bytes():
                raise RuntimeError(f'replay differs at step {i}')
            print('secure',rec,flush=True)
        finish_joined('secure', proof)
        line=control(svc,'stats','stats')[0]
        print(line,flush=True)
        counts={k:int(v) for k,v in (f.split('=') for f in line.split()[1:])}
        assert counts['signatures']==counts['replays']==29+2*len(finals)
        assert not counts['refusals'] and not counts['mismatches']
        sys.exit(0)
    work=root/'timed16'
    work.mkdir()
    for name,value in [('prev.bin', proof), ('prev.stmt',(stmt+'\n').encode()),
                       ('vk.hex',(vk+'\n').encode()),('leaf.bin',bench['draws'].leaf_data(seeds[15],1<<17))]:
        (work/name).write_bytes(value)
    def child(timed, name='child'):
        output=work/('child.bin' if name=='child' else 'proof.bin')
        output.unlink(missing_ok=True)
        if timed:
            (work/'oracle.key').write_bytes(inputs['oracle.key'])
        try:
            start=time.monotonic()
            subprocess.run([dest/name],cwd=work,env=env,check=True)
            print(name,'seconds',time.monotonic()-start,flush=True)
        finally:
            (work/'oracle.key').unlink(missing_ok=True)
        control(svc,'drop','dropped')
        return output.read_bytes()
    baseline=child(True,'master16')
    print('baseline proof',int.from_bytes(baseline[:8],'little'),flush=True)
    (root/'baseline.bin').write_bytes(baseline)
    signed=child(True)
    (root/'child.bin').write_bytes(signed)
    # The matrix job has no need for the oracle key.
    if script := os.getenv("POSITION_MATRIX"):
        subprocess.run([sys.executable,"-B",script,root/"child.bin"],cwd=dest,check=True)
    drivers = ['finish14','finish15'] if os.getenv('DRAWS') == 'recovered' else ['finish']
    finals = []
    for driver in drivers:
        trial=child(True,driver)
        name='trial'+driver[6:]
        (root/(name+'.bin')).write_bytes(trial)
        print(name,'proof',int.from_bytes(trial[:8],'little'),flush=True)
        finals.append((driver,trial))
    control(svc,'replay','replay ready')
    for i in range(1,16):
        timed=root/f'timed{i}'
        # AVX2 startup creates/truncates the work files, including leaf.bin.
        files={'leaf.json':b'{"n":131072}', 'leaf.bin':bench['draws'].leaf_data(seeds[i-1],1<<17)}
        assert files['leaf.bin']==paths[i-1].read_bytes()
        if i>1:
            files.update({'prev.bin':proof, 'prev.stmt':(statements[i-2].hex()+'\n').encode()})
        proof,_,rec=request(dest/'avx2',root/f'secure{i}',env,files,vk,i)
        control(svc,'drop','dropped')
        if proof!=(timed/'proof.bin').read_bytes():
            raise RuntimeError(f'replay differs at step {i}')
        print('secure',rec,flush=True)
    work=root/'secure16'
    work.mkdir()
    for name in ['prev.bin','prev.stmt','vk.hex','leaf.bin']:
        (work/name).write_bytes((root/'timed16'/name).read_bytes())
    for name,expected in [('master16',baseline),('child',signed),*finals]:
        if child(False,name)!=expected:
            raise RuntimeError(f'replay differs for {name}')
    line=control(svc,'stats','stats')[0]
    print(line,flush=True)
    counts={k:int(v) for k,v in (f.split('=') for f in line.split()[1:])}
    assert counts['signatures']==counts['replays'] and not counts['refusals'] and not counts['mismatches']

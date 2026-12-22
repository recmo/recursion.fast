"""Fresh key, local prover, then an oracle-only opening. Sign the standalone trace and compare both files."""
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

base=Path(os.environ.get('PACKED674_STAGE','.lake/674work'))
binary=base/'src/target/release/examples/packed674'
env={**os.environ,'LVM_THREADS':'8','LVM6_WIDE_SERVICE':'8'}
for var in ('FIXTURE_KEY','RF_ORACLE','TAMPER','VERIFY_ONLY','CHECK_PROJECTION','FRONT_FIXTURE'):
    env.pop(var,None)
with tempfile.TemporaryDirectory(dir=base) as tmp:
    socket=str(Path(tmp)/'socket')
    env["OPENING_SIGN_SOCKET"]=socket
    with sp.Popen([sys.argv[1],'--socket',socket],stdin=sp.PIPE,stdout=sp.PIPE,text=True) as proc:
        def line():
            s=proc.stdout.readline()
            if not s:
                raise RuntimeError('oracle terminated')
            return s.strip()
        def send(s):
            print(s,file=proc.stdin,flush=True)
        try:
            while line()!='ready':
                pass
            send('key')
            tag,key=line().split()
            assert tag=='key'
            seed=sys.argv[2] if len(sys.argv)>2 else '674'
            print('local',flush=True)
            sp.run([binary,seed,base/'local.bin'],check=True,env={**env,'FIXTURE_KEY':key},timeout=120)
            send('replay')
            assert line()=='key '+key and line()=='replay ready'
            print('remote oracle',flush=True)
            sp.run([binary,seed,base/'remote.bin'],check=True,env={**env,'RF_ORACLE':socket},timeout=120)
            assert (base/'local.bin').read_bytes()==(base/'remote.bin').read_bytes()
            assert (base/'local.bin.signed').read_bytes()==(base/'remote.bin.signed').read_bytes()
            print('byte-identical openings, traces and signatures')
        finally:
            proc.stdin.close()
            proc.wait(timeout=15)

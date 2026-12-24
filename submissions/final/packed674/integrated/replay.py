"""Development only. Replay a deterministic stream with a fresh rf-oracle signing key.

Run from repository root with the integrated executable, rf-oracle and a new output directory.
This checks signed bytes and service counters. Lean acceptance and official timing are separate.
"""
import argparse
from contextlib import contextmanager
import fcntl
import hashlib
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import time

sys.path.insert(0, str(Path('harness').resolve()))
from rfh import digest, draws, signed

@contextmanager
def request_slot(path):
    if path is None:
        yield
        return
    with path.open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        sp.run(['bash','-c','ps -eo pid,etime,rss,comm --sort=-rss | head'],check=True)
        yield

def stream(args):
    final_driver = getattr(args, 'unified_driver', None)
    driver = final_driver or getattr(args, 'intermediate_driver', None)
    if driver and args.steps < 4:
        raise ValueError('need two signed children, a checkpoint and a fresh leaf')
    out = args.output.resolve()
    out.mkdir()
    setup = out / 'setup'
    setup.mkdir()
    n = 1 << 17
    leaves = []
    for i in range(1, args.steps + 1):
        seed = hashlib.sha256(f'packed674/{args.seed}/{i}'.encode()).digest()
        path = out / f'leaf-{i}.bin'
        path.write_bytes(draws.leaf_data(seed, n))
        leaves.append(path)
    threads = min(8,len(os.sched_getaffinity(0)))
    statements, _ = digest.stream_statements(digest.leaf_digests(leaves, args.oracle, threads))
    (out / 'statements').write_bytes(b''.join(statements))
    print(f'seed={args.seed} steps={args.steps} final={statements[-1].hex()}', flush=True)
    box = ['bwrap','--unshare-all','--die-with-parent','--new-session','--proc','/proc',
           '--dev','/dev','--tmpfs','/tmp','--ro-bind',args.binary.resolve(),'/prover/prover',
           '--clearenv','--setenv','TMPDIR','/tmp','--setenv','PATH','/prover',
           '--setenv','RF_SETUP','/setup']
    if args.cpu:
        box.extend(['--setenv','LVM_CPU',args.cpu])
    sp.run(box + ['--bind',setup,'/setup','--chdir','/setup','--','/prover/prover','setup','/setup'],
           timeout=args.timeout,check=True)
    with tempfile.TemporaryDirectory() as sockets, sp.Popen(
            [args.oracle,'--socket',Path(sockets)/'oracle.sock','--threads',str(threads),'--io-timeout',str(args.timeout)],
            stdin=sp.PIPE,stdout=sp.PIPE,text=True) as svc:
        def line():
            s = svc.stdout.readline()
            if not s:
                raise RuntimeError('rf-oracle closed its control pipe')
            return s.strip()
        def command(cmd):
            print(cmd,file=svc.stdin,flush=True)
            return line()
        try:
            vk = None
            while (reply := line()) != 'ready':
                if reply.startswith('vk '):
                    vk = reply[3:]
            assert vk and len(vk) == 64
            (out/'vk.hex').write_text(vk+'\n')
            tag, key = command('key').split()
            assert tag == 'key'
            for mode in ('timed','secure'):
                if mode == 'secure':
                    assert command('replay') == 'key '+key and line() == 'replay ready'
                total = 0.0
                for i, leaf in enumerate(leaves,1):
                    cmd = 'first' if i == 1 else 'step'
                    with (request_slot(args.request_lock), tempfile.TemporaryDirectory(dir=out) as tmp,
                          (out/f'{mode}-{i}.log').open('wb') as log):
                        work = Path(tmp)
                        (work/'vk.hex').write_text(vk+'\n')
                        opts = ['--ro-bind',setup,'/setup','--bind',work,'/work','--bind',sockets,
                                '/run/rf','--chdir','/work','--setenv','HOME','/work','--setenv',
                                'RF_ORACLE','/run/rf/oracle.sock','--','/prover/prover',cmd,'/work']
                        start = time.monotonic()
                        request_box = box
                        if driver and i == args.steps:
                            # Local development only, before linking all requests together.
                            request_box = box.copy()
                            request_box[box.index(args.binary.resolve())] = driver.resolve()
                        with sp.Popen(request_box+opts,stdin=sp.PIPE,stdout=sp.PIPE,stderr=log) as p:
                            try:
                                if p.stdout.readline().strip() != b'ready':
                                    raise RuntimeError(f'{mode} {i} did not signal ready')
                                ready = time.monotonic() - start
                                (work/'leaf.bin').write_bytes(leaf.read_bytes())
                                (work/'leaf.json').write_text('{"n": 131072}\n')
                                if i > 1:
                                    (work/'prev.stmt').write_text(statements[i-2].hex()+'\n')
                                    (work/'prev.bin').write_bytes((out/f'proof-{i-1}.bin').read_bytes())
                                if mode == 'timed':
                                    (work/'oracle.key').write_text(key+'\n')
                                start = time.monotonic()
                                reply, _ = p.communicate(b'go\n',timeout=args.timeout)
                                elapsed = time.monotonic() - start
                                if p.returncode or reply.strip() not in (b'done',b''):
                                    raise RuntimeError(f'{mode} {i} exit={p.returncode} stdout={reply!r}')
                            finally:
                                if p.poll() is None:
                                    p.kill()
                        assert command('drop') == 'dropped live=0'
                        data = (work/'proof.bin').read_bytes()
                    total += elapsed
                    target = out/f'proof-{i}.bin'
                    if mode == 'timed':
                        target.write_bytes(data)
                    elif target.read_bytes() != data:
                        raise ValueError(f'output mismatch at step {i}')
                    proof = signed.parse(data)
                    size = len(proof.pi) if proof else len(data)
                    print(f'{mode} {i} ready={ready:.3f}s step={elapsed:.3f}s file={len(data)} '
                          f'pi={size} queries={len(proof.trace) if proof else "-"} '
                          f'sha256={hashlib.sha256(data).hexdigest()}',flush=True)
                    assert size <= 1<<20
                stats = command('stats')
                print(f'{mode} total={total:.3f}s {stats}',flush=True)
                values = dict(kv.split('=') for kv in stats.split()[1:])
                assert values['mismatches'] == '0'
                if mode == 'secure':
                    assert values['signatures'] == values['replays']
                    if final_driver:
                        assert proof and proof.idx == 2 * args.steps - 2
                        assert proof.pi[0] == 83 and proof.pi[7] == 3
                        assert len(proof.trace) <= 16384
                        assert values['signatures'] == str(2 * args.steps - 1)
                        assert values['refusals'] == '0'
                        print('Unified terminal replay matched. Badge acceptance remains separate.')
                    elif driver:
                        assert proof and proof.idx == 2 * args.steps - 3
                        assert proof.pi[:8] == b'SUniWH02' and len(proof.pi) == 166408
                        assert len(proof.trace) == 1585 and len(data) == 450199
                        assert proof.pi[8:40] == statements[-2]
                        assert proof.pi[72:104] == bytes.fromhex(vk)
                        assert digest.node_stmt(proof.pi[8:40], proof.pi[40:72]) == statements[-1]
                        assert values['signatures'] == str(2 * args.steps - 2)
                        assert values['refusals'] == '0'
                        print('Intermediate replay matched. Terminal BEEP was not run.')
                    elif args.require_terminal:
                        assert args.steps >= 3 and proof and proof.idx == 2 * args.steps - 1
                        assert proof.pi.startswith(b'S') and proof.pi[7:8] == bytes([3])
                        assert len(proof.trace) <= 16384
                        assert values['signatures'] == str(2 * args.steps)
                        assert values['refusals'] == '0'
                    elif args.require_joint:
                        assert args.steps >= 3 and proof and proof.idx == 2 * (args.steps - 1)
                        assert proof.pi[:8] == b'SJoint01'
                        assert len(proof.pi) == 225256 and len(proof.trace) == 2112
                        assert values['signatures'] == str(2 * args.steps - 1)
                        assert values['refusals'] == '0'
                    elif args.require_inner:
                        assert args.steps >= 3 and proof and proof.idx == 2 * (args.steps - 1)
                        assert proof.pi[:16] == b'Slvm4\0\0\x02' + (2).to_bytes(8, 'little')
                        assert len(proof.pi) == 95800 and len(proof.trace) == 886
                        assert values['signatures'] == str(2 * args.steps - 1)
                        assert values['refusals'] == '0'
                    elif args.steps == 16 or args.require_packed:
                        assert proof and proof.pi.startswith(b'S') and proof.pi[7:8] == bytes([3])
                        if args.require_packed:
                            assert proof.idx == 2 * (args.steps - 1)
                            assert values['signatures'] == str(2 * args.steps - 1)
                            assert values['refusals'] == '0'
        finally:
            svc.stdin.close()
            svc.wait(timeout=10)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary',type=Path)
    parser.add_argument('oracle',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--seed',default='674')
    parser.add_argument('--steps',type=int,default=16,choices=range(1,17))
    parser.add_argument('--timeout',type=int,default=600)
    parser.add_argument('--request-lock',type=Path)
    parser.add_argument('--cpu',choices=('v2','v4','v4p'))
    expected = parser.add_mutually_exclusive_group()
    expected.add_argument('--unified-driver',type=Path,
                          help='development only, exercise J and terminal BEEP after a checkpoint')
    expected.add_argument('--intermediate-driver',type=Path,
                          help='development only, exercise J on the last request after a checkpoint')
    expected.add_argument('--require-packed',action='store_true')
    expected.add_argument('--require-terminal',action='store_true',
                          help='check the signed joint intermediate followed by terminal BEEP')
    expected.add_argument('--require-joint',action='store_true')
    expected.add_argument('--require-inner',action='store_true',
                          help='check the ordinary Pure4 merge before unary compression')
    stream(parser.parse_args())

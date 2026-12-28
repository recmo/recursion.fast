"""Alternate P17 prover builds under the same signed local oracle fixture."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import statistics
import subprocess
import tempfile


local = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'prover-src/tools/run-local.py'))


def benchmark(root, oracle, pairs, steps, threads):
    # Only the sixteenth request invokes the Shape B kernels.
    variants = ('positions', 'virtual') if steps == 16 else ('steal', 'defer', 'both')
    with tempfile.TemporaryDirectory() as work:
        sock = work + '/socket'
        env = dict(RF_ORACLE=sock, LVM_THREADS=str(threads), LVM6_PI='snark',
                   HOME=work, PATH='/nonexistent')
        with subprocess.Popen([oracle, '--socket', sock], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, text=True) as service:
            def control(cmd, prefix):
                if cmd:
                    print(cmd, file=service.stdin, flush=True)
                lines = []
                while True:
                    line = service.stdout.readline()
                    if not line:
                        raise RuntimeError('oracle stopped')
                    lines.append(line.rstrip())
                    if line.startswith(prefix):
                        return lines

            vk = control(None, 'ready')[0].split()[1]
            key = control('key', 'key ')[0].split()[1]
            expected = []

            def stream(name, secure=False):
                if expected:
                    replay = control('replay', 'replay ready')
                    if replay[0].split()[1] != key:
                        raise ValueError('oracle changed')
                stmt = proof = None
                elapsed = []
                with tempfile.TemporaryDirectory(dir=work) as run:
                    for i in range(1, steps + 1):
                        dest = os.path.join(run, str(i))
                        inputs = local['stage_inputs'](dest, 1 << 17, i, stmt, proof, vk,
                                                       None if secure else key)
                        proof, _, t, log = local['request'](str(root / name),
                            'first' if i == 1 else 'step', dest, inputs, env)
                        if control('drop', 'dropped')[-1] != 'dropped live=0':
                            raise RuntimeError('live connection')
                        stmt = log[-1].split(' c ')[1].split()[0]
                        if i > len(expected):
                            expected.append((stmt, proof))
                            print('fixture', i, len(proof), hashlib.sha256(proof).hexdigest())
                        elif (stmt, proof) != expected[i-1]:
                            raise ValueError(f'{name} changed signed output {i}')
                        elapsed.append(t)
                print(name, 'secure' if secure else 'local', elapsed, flush=True)
                return sum(elapsed), elapsed[-1]

            stream('base')
            stream('base', secure=True)
            for variant in variants:
                results = []
                for i in range(pairs):
                    order = ('base', variant)[::1 if i % 2 == 0 else -1]
                    run = {name: stream(name) for name in order}
                    results.append((run['base'], run[variant]))
                for index, label in enumerate(('stream', 'last request')):
                    times = [(a[index], b[index]) for a, b in results]
                    print(variant, label, 'median seconds', *map(statistics.median, zip(*times)),
                          'paired delta', statistics.median(b-a for a, b in times), flush=True)
            stats = dict(x.split('=') for x in control('stats', 'stats ')[0].split()[1:])
            # Shape B also signs the final leaf proof before the pure node.
            signatures = 2 * steps - 1 + int(steps == 16)
            if (int(stats['mismatches']) or int(stats['refusals']) or
                    int(stats['signatures']) != signatures or
                    int(stats['replays']) != signatures * (1 + 2*len(variants)*pairs)):
                raise ValueError(stats)
            print(stats)
            service.stdin.close()
            if service.wait() != 0:
                raise RuntimeError('oracle exit')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('oracle', type=Path)
    parser.add_argument('--pairs', type=int, default=4)
    parser.add_argument('--steps', type=int, choices=range(1, 17), default=2,
                        help='16 for final kernel builds, 1–15 for tree builds')
    parser.add_argument('--threads', type=int, default=8)
    args = parser.parse_args()
    if args.pairs < 2 or args.pairs % 2:
        parser.error('use a positive even pair count')
    benchmark(args.root.resolve(), args.oracle.resolve(), args.pairs, args.steps, args.threads)

"""Sample a local compiled badge. Diagnostic requests are never scored."""
import argparse
import array
import bisect
import collections
import os
from pathlib import Path
import subprocess
import tempfile


def capture(args, output):
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / 'sample.so'
        subprocess.run(['gcc', '-Wall', '-Wextra', '-O2', '-shared', '-fPIC',
                        Path(__file__).with_suffix('.c'), '-o', lib], check=True)
        cmd = [args.loader, '--preload', lib, args.badge, '--serve']
        env = dict(os.environ, LEAN_NUM_THREADS='1', RF_SAMPLE_FD=str(output.fileno()))
        vk = (args.stream / 'vk.hex').read_text().strip()
        stmt = (args.stream / 'statements').read_bytes()[-32:].hex()
        proof = (args.stream / f'proof-{args.steps}.bin').resolve()
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              pass_fds=(output.fileno(),), text=True, env=env) as proc:
            try:
                for i in range(args.count + 1):
                    print(vk, stmt, proof, file=proc.stdin, flush=True)
                    response = proc.stdout.readline()
                    if not response.startswith('accept '):
                        raise RuntimeError(f'Unexpected badge response {response!r}')
                    if i == 0:
                        startup = output.tell()
                proc.stdin.close()
                if proc.wait(timeout=30):
                    raise RuntimeError('badge failed')
            finally:
                if proc.poll() is None:
                    proc.kill()
    return startup


def symbols(badge):
    addresses, names = [], []
    with subprocess.Popen(['nm', '-n', '--defined-only', badge],
                          stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            fields = line.split()
            if len(fields) == 3 and fields[1] in ('T', 't'):
                addresses.append(int(fields[0], 16))
                names.append(fields[2])
        if proc.wait():
            raise RuntimeError('nm failed')

    def name(pc):
        if not addresses[0] <= pc <= addresses[-1]:
            return ''
        return names[bisect.bisect_right(addresses, pc)-1]
    return name


def summary(counts):
    # Inclusive attribution. A sample can contain more than one of these frames.
    for stem in ('initialize_RFBadgeVerify', 'Matrix_buildChecked', 'Matrix_validate',
                 'guardLeaf4At', 'guardPure4', 'SigOkF', 'traceBytesB',
                 'TrialEntry_layout', 'JointPrefix_replayPrefix', 'Compact_capture',
                 'Matrix_directGK', 'Trial_ascend', 'Trial_trialOpenRows',
                 'Trial_trialLast', 'Recover9_', 'Columns14_fastCheck',
                 'Columns14_factorTables', 'Columns14_runTables', 'Grid_Tables_lanes',
                 'Columns14_routeArrayAt', 'Columns14_routedProducts'):
        hits = sum(n for stack, n in counts.items() if any(stem in name for name in stack))
        if hits:
            print(f'{stem:<30} {hits:5} {100*hits/counts.total():5.1f}%')


def report(args):
    with tempfile.TemporaryFile() as output:
        start = capture(args, output)
        output.seek(0)
        base = int.from_bytes(output.read(8), 'little')
        symbol = symbols(args.badge)
        for label, block in [('startup + first request', output.read(start-8)),
                             ('repeated requests', output.read())]:
            words = array.array('Q', block)
            counts = collections.Counter()
            if len(words) % 64:
                raise RuntimeError('incomplete stack sample')
            for i in range(0, len(words), 64):
                stack = tuple(name for pc in words[i+2:i+64] if pc and (name := symbol(pc-base)))
                counts[stack] += 1
            print(label, counts.total())
            summary(counts)
            if not args.raw:
                continue
            for stack, n in counts.most_common():
                print(n, *stack, sep='\t')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('loader', 'badge', 'stream'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--steps', type=int, default=5)
    parser.add_argument('--count', type=int, default=100)
    parser.add_argument('--raw', action='store_true', help='also print all sampled call stacks')
    report(parser.parse_args())

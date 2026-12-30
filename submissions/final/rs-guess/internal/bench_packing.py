"""Alternate compiled badges on a fixture directory per signed stream.

Each directory contains vk.hex, statements, proof-16.bin and packed/proof-16.bin.
Use check_packing.py --out STREAM/packed for each baseline file.
Run from the repository root on a single pinned core.
"""
import argparse
from contextlib import ExitStack
import subprocess
import time
import os
from pathlib import Path
import statistics
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'packed674/unified'))
from check_final import checks, signed, warmed_run


def request(stream, path):
    vk = (stream/'vk.hex').read_text().strip()
    stmt = (stream/'statements').read_bytes()[-32:].hex()
    return f'{vk} {stmt} {path.resolve()}'


def check_packing(stream, tmp):
    """Check all four layouts against unchanged answers and signature."""
    full = stream/'proof-16.bin'
    packed = stream/'packed/proof-16.bin'
    orig, new = map(lambda p: signed.parse(p.read_bytes()), (full, packed))
    assert orig and new and orig.trace == new.trace
    assert full.read_bytes()[8+len(orig.pi):] == packed.read_bytes()[8+len(new.pi):]
    cases = [(full, True), (packed, True)]
    data = packed.read_bytes()

    def case(name, raw, expected=False):
        target = tmp/name
        target.write_bytes(raw)
        cases.append((target, expected))

    if new.pi[3767] >> 6 == 3:
        # Keep the 22-byte displacement alone by undoing the high slot.
        pi = bytearray(new.pi)
        pi[3767] &= 0xbf
        pi.extend(pi[4824:4840])
        pi[4824:4840] = bytes(16)
        case('tag10', len(pi).to_bytes(8, 'little') + pi + data[8+len(new.pi):], True)
    elif new.pi[3767] >> 6 == 1:
        bad = bytearray(data)
        bad[8+3735] |= 2
        case('padding', bad)
    for offset in (0,7,3767,4824,len(new.pi)-1):
        bad = bytearray(data)
        bad[8+offset] ^= 1
        case(f'flip-{offset}', bad)
    case('truncated', data[:-1])
    case('short-proof', (3767).to_bytes(8, 'little') + new.pi[:3767] + data[8+len(new.pi):])
    return [(request(stream, p), ok) for p, ok in cases]



def interleave(args, badges, warm):
    """Keep both processes alive and alternate every pair on a single core."""
    def measure(proc, line, expected=True):
        start = time.monotonic_ns()
        proc.stdin.write((line + '\n').encode())
        proc.stdin.flush()
        response = proc.stdout.readline()
        elapsed = time.monotonic_ns() - start
        status, ns = response.split()
        if status != (b'accept' if expected else b'reject'):
            raise RuntimeError(response)
        return max(elapsed, int(ns))

    with ExitStack() as stack:
        processes = {}
        for badge in badges:
            cmd = ([args.loader] if args.loader else []) + [badge, '--serve']
            proc = stack.enter_context(subprocess.Popen(
                cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                env=dict(os.environ, LEAN_NUM_THREADS='1')))
            processes[badge] = proc
            measure(proc, f"{os.urandom(32).hex()} {os.urandom(32).hex()} {warm}", False)
        for stream in args.streams:
            lines = {b: request(stream, (stream if b == args.original else stream/'packed')
                                / 'proof-16.bin') for b in badges}
            results = {b: [] for b in badges}
            for n in range(-4, args.repeat):
                for b in (badges[::-1] if n % 2 else badges):
                    ns = measure(processes[b], lines[b])
                    if n >= 0:
                        results[b].append(ns)
            for b, times in results.items():
                ratios = [x/y for x, y in zip(times, results[badges[0]])]
                print(b, stream, statistics.median(times), statistics.median(ratios),
                      *times, flush=True)
        for proc in processes.values():
            proc.stdin.close()
            if proc.wait(timeout=30):
                raise RuntimeError('badge failed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--loader', type=Path)
    parser.add_argument('--original', type=Path, help='badge for uncompressed inputs')
    parser.add_argument('--badge', action='append', type=Path, required=True)
    parser.add_argument('--pairs', type=int, default=2)
    parser.add_argument('--repeat', type=int, default=12)
    parser.add_argument('--mutations', action='store_true')
    parser.add_argument('streams', nargs='+', type=Path)
    parser.add_argument('--interleave', action='store_true',
                        help='alternate every check, omit mutation and startup tests')
    args = parser.parse_args()
    if args.interleave and args.mutations:
        parser.error('run mutation checks separately')
    badges = ([args.original] if args.original else []) + args.badge
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        warm = root/'warm.bin'
        warm.write_bytes(checks.warm_file())
        if args.interleave:
            return interleave(args, badges, warm)
        for batch in range(args.pairs):
            order = args.streams[::-1] if batch % 2 else args.streams
            for badge in (badges[::-1] if batch % 2 else badges):
                cmd = ([args.loader] if args.loader else []) + [badge,'--serve']
                inputs = [(f'{os.urandom(32).hex()} {os.urandom(32).hex()} {warm}',False)]
                for stream in order*args.repeat:
                    sub = stream if badge == args.original else stream/'packed'
                    inputs.append((request(stream, sub/'proof-16.bin'),True))
                if args.mutations and badge != args.original:
                    for j, stream in enumerate(order):
                        tmp = root/str(j)
                        tmp.mkdir(exist_ok=True)
                        inputs.extend(check_packing(stream,tmp))
                lines, expected = zip(*inputs)
                result, why, startup = warmed_run(cmd,list(lines))
                if why or tuple(r[0] for r in result) != expected:
                    raise RuntimeError((badge,why,expected,result))
                for i, stream in enumerate(order):
                    ns = [r[1] for r in result[1+i:1+len(order)*args.repeat:len(order)]]
                    print(badge, batch, stream, round(startup,3), statistics.median(ns), *ns, flush=True)


if __name__ == '__main__':
    main()

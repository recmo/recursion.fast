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
    lib = args.sampler.resolve(strict=True)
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


# Assign each sample to its innermost recognizable phase. Subroutines such
# as directGK and lanes stay in the enclosing front or projection bucket.
PHASES = (
    ('initialization', ('initialize_RFBadgeVerify', 'initialize_TimeDispatch')),
    ('signature and trace', ('SigOkF', 'traceBytesB', 'traceDigestF')),
    ('header and layout', ('hdrKey6BC', 'SharedEntry_layout', 'TrialEntry_layout',
                           'PrivateEntry_layout', 'Internal_unpack', 'Internal_expand',
                           'Cert_isB', 'SharedLayout_expand', 'SharedReader_unpack')),
    ('replay prefix', ('PrivatePrefix_replayPrefix', 'PrivatePrefix_appendSlot',
                       'PrivateEntry_replayPrefix', 'SharedDense_replayPrefix',
                       'SharedDense_appendSlot', 'JointPrefix_replayPrefix')),
    ('matrix', ('Internal_fastMatrix', 'Internal_MatrixSpeed_', 'Internal_checkedMatrix', 'Internal_changeEval')),
    ('front', ('Internal_fastCapture', 'Internal_capture', 'Internal_rounds', 'Internal_middle',
               'Internal_top', 'Internal_fastBlock', 'SharedLayout_capture', 'Compact_capture')),
    ('projection', ('Internal_together', 'Columns14_fastCheck', 'Columns14_cachedProject', 'Internal_project')),
    ('recovery', ('Recover9_',)),
    ('opening', ('Trial_ascend', 'Trial_trialOpenRows', 'Trial_trialLast', 'SharedReader_trialLast',
                 'SharedReader_trialOpening14', 'Trial_pair', 'Trial_sibling', 'Layer_sibling', 'Layer_insert')),
)


def partition(counts):
    result = collections.Counter()
    for stack, n in counts.items():
        phase = next((label for name in stack for label, stems in PHASES
                      if any(stem in name for stem in stems)), 'other')
        result[phase] += n
    return result


def summary(counts):
    # Inclusive attribution. A sample can contain more than one of these frames.
    for stem in ('initialize_TimeDispatch', 'initialize_CheckedMatrix', 'Internal_checkedData',
                 'PrivateEntry_layout', 'PrivatePrefix_replayPrefix', 'Internal_expand',
                 'Internal_rounds', 'Internal_capture', 'Internal_checkedMatrix',
                 'Internal_fastCapture', 'Internal_fastMatrix', 'Internal_together', 'Internal_extraPart',
                 'Internal_changeEval', 'Internal_project', 'Columns14_routedPages',
                 'Columns14_cachedProject',
                 'Trial_sibling', 'initialize_RFBadgeVerify', 'Matrix_buildChecked', 'Matrix_validate',
                 'guardLeaf4At', 'guardPure4', 'SigOkF', 'traceBytesB',
                 'SharedEntry_layout', 'SharedDense_replayPrefix', 'SharedDense_appendSlot',
                 'SharedLayout_expand', 'SharedLayout_capture', 'SharedReader_unpack',
                 'SharedReader_trialLast', 'SharedReader_trialOpening14',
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
        if start < 8 or output.tell() <= start:
            raise RuntimeError('sampler did not produce both startup and request records')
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
            for phase, n in partition(counts).most_common():
                print(f'nearest {phase:<24} {n:5} {100*n/counts.total():5.1f}%')
            if not args.raw:
                continue
            for stack, n in counts.most_common():
                print(n, *stack, sep='\t')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('loader', 'badge', 'stream'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--sampler', type=Path, default=Path('.lake/sample2.so'),
                        help='cached shared library built from badge_sample.c')
    parser.add_argument('--steps', type=int, default=5)
    parser.add_argument('--count', type=int, default=100)
    parser.add_argument('--raw', action='store_true', help='also print all sampled call stacks')
    report(parser.parse_args())

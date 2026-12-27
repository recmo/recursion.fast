"""Rebase draw charges and the mask law on the shared transcript."""
from pathlib import Path
import sys


MODULES = ('Late', 'Domain', 'Scan', 'Mask', 'Law', 'Plans')


def stage(deps, out):
    for name in MODULES:
        src = (deps / f'Joint{name}.lean').read_text()
        for dep in MODULES:
            src = src.replace('import Joint' + dep + '\n', 'import Shared' + dep + '\n')
        if name == 'Late':
            a = src.index('/-- Both opening schedules')
            b = src.index('def obligation', a)
            src = src[:a] + '''/-- Recover the committed root from the shared seed query for each layer. -/
def chargedRoot (k : Fin 3) (t : Log) : Digest :=
  let q := queryAt (drawPast k t) (![2,167,219] k)
  win q (q.size-40)

''' + src[b:]
        if name == 'Plans':
            assert src.count('![252,304,326]') == 1
            src = src.replace('![252,304,326]', '![198,250,272]')
        (out / f'Shared{name}.lean').write_text(src)


if __name__ == '__main__':
    stage(Path(sys.argv[1]), Path(sys.argv[2]))

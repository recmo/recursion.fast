"""Specialize the graded assignment and stopping proofs to the shared query order."""
from pathlib import Path
import sys


MODULES = ('Hidden', 'Pulls', 'Seed', 'Fold', 'Routes', 'Policy', 'Exceptions')


def stage(deps, out):
    for name in MODULES:
        src = (deps / f'Joint{name}.lean').read_text()
        for dep in ('Finish', *MODULES):
            src = src.replace('import Joint' + dep, 'import Shared' + dep)
        src = src.replace('from JointDomain', 'from SharedDomain')
        if name == 'Fold':
            # SharedReplay already needs the observed prices.
            src = src[:src.index('def priceAt')] + src[src.index('variable {k : Fin 3}'):]
        if name == 'Policy':
            for old, new in (('2,221,273', '2,167,219'), ('204,256,308', '150,202,254'),
                             ('203,255,307', '149,201,253')):
                if src.count(old) != 1:
                    raise ValueError(f'unexpected query indices {old}')
                src = src.replace(old, new)
        (out / f'Shared{name}.lean').write_text(src)


if __name__ == '__main__':
    stage(Path(sys.argv[1]), Path(sys.argv[2]))

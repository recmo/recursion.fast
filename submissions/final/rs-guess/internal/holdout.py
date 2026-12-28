"""Reprice the bit-packed selector and verify the actual Rust policy tables."""
import argparse
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import stopping
from grades import schedule


# One horizon across all three layers. The staged 1841 input still uses
# the historical 48-window tables and must be validated before replacing them.
HORIZON = {1841: 48, 1600: 26}


def train(split, horizon=None):
    if horizon is None:
        horizon = HORIZON[split]
    if not 0 <= horizon <= 48:
        raise ValueError('search horizon must be between 0 and 48')
    saving = 1344 + 688
    opts = dict(recover=True, grades=schedule(split), fixed_saving=saving)
    assert stopping.FIXED - stopping.RECOVERED - saving == 16824
    # Keep the same bonus threshold and work price for both schedules.
    return stopping.train(100000, 401, horizon, 6, 37846-saving, 400, **opts), opts


def grade_table(split):
    rows = ',\n'.join('    &' + str(list(row)) for row in schedule(split))
    return 'const GRADES: [&[usize];3] = [\n' + rows + '\n];'


def indices(base, values, flags):
    w, p, v = flags.shape
    half, step = stopping.BIN // 2, stopping.BIN
    return f'''            let windows = {w-1}usize.saturating_sub((work / WINDOW) as usize);
            let p = ((prefix + {half})/{step}).saturating_sub({base}).min({p-1});
            let k = {values.tolist()}.partition_point(|&x| x < (best + {half})/{step}).min({v-1});
            let j = (windows * {p} + p) * {v} + k;'''


def verify(directory, split, policy):
    if (directory / 'tree_shared.rs').read_text().count(grade_table(split)) != 1:
        raise ValueError(f'wrong Rust widths for split {split}')
    tree = (directory / 'tree.rs').read_text().split('fn continue_search(')[1]
    for i, row in enumerate(policy):
        flags = row[2]
        serialized = np.packbits(flags, bitorder='little').tobytes()
        if (directory / f'stop{i}.bin').read_bytes() != serialized:
            raise ValueError(f'policy differs at layer {i}')
        arm = tree.split(f'{i} => {{')[1].split('},')[0]
        if indices(*row) not in arm or f'include_bytes!("stop{i}.bin")[j/8] & (1 << (j%8)) != 0' not in arm:
            raise ValueError(f'wrong Rust index at layer {i}')


def install(directory, split, horizon=None):
    """Update only the widths, selector indices and packed decision tables."""
    old, _ = train(1841)
    verify(directory, 1841, old)
    policy, _ = train(split, horizon)
    shared = directory / 'tree_shared.rs'
    shared.write_text(shared.read_text().replace(grade_table(1841), grade_table(split)))
    path = directory / 'tree.rs'
    tree = path.read_text()
    for i, (before, after) in enumerate(zip(old, policy, strict=True)):
        if tree.count(indices(*before)) != 1 or after[2][0].any():
            raise ValueError(f'invalid selector at layer {i}')
        tree = tree.replace(indices(*before), indices(*after))
        (directory / f'stop{i}.bin').write_bytes(np.packbits(after[2], bitorder='little').tobytes())
    path.write_text(tree)
    verify(directory, split, policy)


def compare(directory, split=1841, horizon=None):
    if horizon is None:
        horizon = HORIZON[split]
    policy, opts = train(split, horizon)
    verify(directory, split, policy)
    for seed in (769071, 2950122):
        a,b,c,d = stopping.evaluate(policy, 50000, seed, **opts)
        # Starting a window charges a full window even if its first nonce
        # improves the proof. Mandatory searches are never cut short.
        optional = d - c
        assert (a >= b).all() and (optional >= 0).all()
        assert (optional % stopping.WINDOW == 0).all()
        assert (optional <= horizon * stopping.WINDOW).all()
        print(split, seed, 'windows', horizon, 'first', a.mean(), 'selected', b.mean(), 'trials', d.mean(),
              'p95/p99 trials', np.quantile(d, [.95, .99]), 'max optional', optional.max(),
              'below 36000', (b < 36000).mean(), 'below 36500', (b < 36500).mean(), 'below 37000', (b < 37000).mean())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--split', choices=(1841, 1600), type=int, default=1841,
                        help='mean charge bank out of 1895, default 1841')
    parser.add_argument('--horizon', type=int)
    args = parser.parse_args()
    compare(args.directory, args.split, args.horizon)

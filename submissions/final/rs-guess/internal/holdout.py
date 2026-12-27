"""Reprice the bit-packed selector and verify the actual Rust policy tables."""
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import stopping
from grades import schedule


def compare(directory):
    saving = 1344 + 688
    opts = dict(recover=True, grades=schedule(1841))
    fixed = stopping.FIXED - stopping.RECOVERED - saving
    assert fixed == 16824
    opts['fixed_saving'] = saving
    policy = stopping.train(100000, 401, 48, 6, 37846-saving, 400, **opts)
    tree = (directory / 'tree.rs').read_text()
    for i, (base, values, flags) in enumerate(policy):
        serialized = np.packbits(flags, bitorder='little').tobytes()
        if (directory / f'stop{i}.bin').read_bytes() != serialized:
            raise ValueError(f'policy differs at layer {i}')
        arm = tree.split('fn continue_search(')[1].split(f'{i} => {{')[1].split('},')[0]
        w, p, v = flags.shape
        for field in (f'{w-1}usize.saturating_sub', f'saturating_sub({base}).min({p-1})',
                      f'{values.tolist()}.partition_point', f'(windows * {p} + p) * {v} + k'):
            if field not in arm:
                raise ValueError(f'wrong Rust index at layer {i}')
    for seed in (769071, 2950122):
        a,b,c,d = stopping.evaluate(policy, 50000, seed, **opts)
        assert (a >= b).all() and (c <= d).all() and (d-c <= 48*stopping.WINDOW).all()
        print(seed, 'first', a.mean(), 'selected', b.mean(), 'trials', d.mean(),
              'below 36500', (b < 36500).mean(), 'below 37000', (b < 37000).mean())


if __name__ == '__main__':
    compare(Path(sys.argv[1]))

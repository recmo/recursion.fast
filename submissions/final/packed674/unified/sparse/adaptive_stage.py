"""Install the optional 17/12/9 search in a first-eligible staging directory.

Usage: python3 -B adaptive_stage.py DIR CHUNKS [--eleven]
Regenerate adaptive_limits.json with nine_adaptive.py CACHE --emit FILE.
"""
import argparse
import json
from pathlib import Path

from nine import NEW, NONCE_WIDTHS, SCHEDULE, once

HERE = Path(__file__).resolve().parent
LIMITS = HERE / 'adaptive_limits.json'
ELEVEN_LIMITS = HERE / 'adaptive_limits_11.json'

RULE = """
// One shared optional budget, measured in whole 2^25-draw chunks.
// Test the current best only at chunk boundaries. Fallback uses the first
// eligible nonce in order and can never revive optional search.
const CHUNKS: usize = @CHUNKS@;
const BATCH: usize = 1 << 18;
const CHUNK: usize = BATCH * 128;
const CAPS: [usize; 3] = [1 << 36, 1 << 34, 1 << 36];
const LIMITS: [[usize; CHUNKS + 1]; 2] = @LIMITS@;

fn allow_batch(i: usize, offset: usize) {
    assert!(offset <= CAPS[i] - BATCH, "exhausted draw nonce field");
}

fn done(i: usize, offset: usize, left: &mut usize, best: Option<usize>) -> bool {
    if *left != 0 {
        if offset % CHUNK != 0 {
            return false;
        }
        *left -= 1;
    }
    best.is_some_and(|size| *left == 0 || (i < 2 && size <= LIMITS[i][*left]))
}
"""

BEFORE = """    while offset < BUDGET[i] || best.is_none() {
        let len = if offset < BUDGET[i] {
            (BUDGET[i] - offset).min(hashes.len())
        } else {
            hashes.len()
        };"""
AFTER = """    loop {
        allow_batch(i, offset);
        let len = hashes.len();"""


def rewrite(module, tree, wire, chunks, *, eleven=False, tight=False, width=False):
    if not 0 <= chunks <= 511:
        raise ValueError("use 0..511 chunks of 33,554,432 draws")
    if sum((eleven, tight, width)) > 1:
        raise ValueError("choose a single adaptive profile")
    if eleven or tight or width:
        if tight or width:
            from tight_l0 import profile
            spec = profile(width)
        else:
            import eleven_domain as spec
        schedule, new, widths = spec.SCHEDULE, spec.NEW, spec.NONCE_WIDTHS
        domains = '1 << 23, 1 << 23, 12 << 18'
    else:
        schedule, new, widths = SCHEDULE, NEW, NONCE_WIDTHS
        domains = '1 << 23, 1 << 22, 9 << 18'
    if f'const N: [usize; 3] = [{domains}];' not in module:
        raise ValueError("unexpected domains")
    for (_,_,_,q), ticket, slot in zip(schedule, new, widths.items(), strict=True):
        if f'{q},\n        {ticket},' not in module or str(slot) not in wire:
            raise ValueError(f"wrong opening configuration at slot {slot}")
    limits = json.loads((spec.LIMITS if tight or width else ELEVEN_LIMITS if eleven else LIMITS).read_text())
    if (len(limits) != 2 or any(len(row) != 512 for row in limits)
            or any(type(x) is not int or not 0 <= x < 10000 for row in limits for x in row)):
        raise ValueError("malformed adaptive table")
    table = [row[:chunks+1] for row in limits]
    rule = RULE.replace('@CHUNKS@',str(chunks)).replace('@LIMITS@',json.dumps(table))
    rule = once(rule, '1 << 36, 1 << 34, 1 << 36',
                ', '.join(f'1 << {bits}' for bits in widths.values()))
    module = once(module,'const BUDGET: [usize; 3] = [0, 0, 0];',rule)
    module = once(module,'let mut path_sizes = [0; 3];',
                  'let mut path_sizes = [0; 3];\n    let mut left = CHUNKS;')
    module = once(module,'tree::choose(o, i, tr.state(), path_sizes[..i].iter().sum())',
                  'tree::choose(o, i, tr.state(), &mut left)')
    tree = once(tree,'state: Digest, prior: usize)', 'state: Digest, left: &mut usize)')
    tree = once(tree,'let mut hashes = vec![[0; 32]; 1 << 18];',
                'let mut hashes = vec![[0; 32]; BATCH];')
    tree = once(tree,BEFORE,AFTER)
    tree = once(tree,'if offset >= BUDGET[i] {','if *left == 0 {')
    tree = once(tree,'if best.as_ref().is_some_and(|x| compact_wire::fits(i, prior, x.0)) {',
                'if done(i, offset, left, best.as_ref().map(|x| x.0)) {')
    return module, tree


def stage(root, chunks, *, eleven=False, tight=False, width=False):
    root = Path(root)
    src, tree, wire = (root / f'{name}.rs' for name in ('mod','tree','compact_wire'))
    main, choose = rewrite(src.read_text(), tree.read_text(), wire.read_text(), chunks, eleven=eleven, tight=tight, width=width)
    src.write_text(main)
    tree.write_text(choose)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('chunks',type=int)
    parser.add_argument('--eleven',action='store_true')
    parser.add_argument("--tight",action="store_true")
    parser.add_argument("--width", action="store_true")
    args = parser.parse_args()
    stage(args.directory, args.chunks, eleven=args.eleven, tight=args.tight, width=args.width)

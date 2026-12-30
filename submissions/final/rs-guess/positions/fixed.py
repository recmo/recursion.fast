"""Stage paired opening tests with fixed nominal rates and query counts."""
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
base, out = map(Path, sys.argv[1:3])
name = sys.argv[3]
assert name in ('short444', 'short434', 'full444', 'full434', 'shortpaid', 'fullpaid', 'fit97paid')
full = name.startswith('full')
cols = '9' if full else '14'
subprocess.run([sys.executable, '-B', here/'terminal.py', base, out, cols], check=True)
src = out/'src'


def edit(file, *pairs):
    path = src/file
    s = path.read_text()
    for a, b in pairs:
        assert a in s, (file, a)
        s = s.replace(a, b)
    path.write_text(s)


edit('../Cargo.toml', ('bench_'+cols, 'bench_'+name))
edit('main.rs', ('packed674/opening/'+cols.zfill(2), 'packed674/fixed/'+name))
if full:
    edit('main.rs', ('COLS: usize = 9', 'COLS: usize = 16'))
    edit('bridge.rs', ('_ => 144', '_ => 128'))
    edit('profile.rs', ('7 * 16', '0'))
    path = src/'compact_wire.rs'
    s = path.read_text()
    path.write_text('use super::wire::{FIXED, FRONT, L1, L2, write_nonce};\n'
                    'use super::QUERY_BITS;\n' +
                    s[s.index('const NONCES'):s.index('// For 14')] +
                    (here/'nonce_table.rs').read_text())
elif name == 'fit97paid':
    edit('main.rs', ('COLS: usize = 14', 'COLS: usize = 16'))
    edit('bridge.rs', ('_ => 144', '_ => 95'))
    edit('profile.rs', ('2 * 16', '0'))
    path = src/'compact_wire.rs'
    s = path.read_text()
    path.write_text('use super::wire::{FIXED, FRONT, L1, L2, write_nonce};\n' +
                    s[s.index('const NONCES'):s.index('fn stream_order')] +
                    (here/'nonce_table.rs').read_text())
else:
    edit('bridge.rs', ('14 => 169', '14 => 84'))

if name.endswith('444'):
    sys.exit(0)

if full:
    edit('main.rs', ('[32768, 2048, 128]', '[16384, 2048, 128]'))
    edit('profile.rs', ('[1 << 23, 1 << 23', '[1 << 22, 1 << 23'),
         ('0,\n        15,\n        23,', '0,\n        14,\n        22,'),
         ('block(128, &thresholds([139, 156, 211, 259]))',
          'Block {active:&[6,7,8], seed:threshold(128), fold:&[threshold(139),threshold(156),threshold(211)]}'))
else:
    edit('main.rs', ('[24832, 1552, 97]', '[12416, 1552, 97]'))
    edit('profile.rs', ('[15204352,', '[7602176,'), ('layer(0,15,24,15,', 'layer(0,14,23,15,'),
         ('block(1144,&thresholds([2334, 2428, 2530, 1495]))',
          'Block {active:&[6,7,8], seed:threshold(1144), fold:&[threshold(2334),threshold(2428),threshold(2530)]}'))

edit('main.rs', ('vec![16, 69,', 'vec![16, 69, 133,'))
edit('profile.rs', ('folds: 4,', 'folds: if i==1 {3} else {4},'),
     ('row_bytes: ROW,', 'row_bytes: if i==1 {128} else {ROW},'))
# Zero extension is local to the fixed-width CRT and hash workspace.
edit('tree.rs', ('ROW - SUFFIX\n    } else {', 'ROW - SUFFIX\n    } else if i==1 {128} else {'),
     ('bytes_per_leaf == ROW ||', 'bytes_per_leaf == ROW || (i==1 && bytes_per_leaf==128) ||'),
     ('    if bytes_per_leaf < ROW {', '''    let expanded;
    let f = if i==1 {
        assert_eq!(f.len(), 8*LOW[i]);
        expanded = f.chunks_exact(8).flat_map(|x| x.iter().copied().chain([E::ZERO;8])).collect::<Vec<_>>();
        expanded.as_slice()
    } else { f };
    if bytes_per_leaf < ROW {'''))
edit('opening.rs', ('blocks[0], 4, &f);', 'blocks[0], LEVELS[i+1].folds, &f);'),
     ('let fields = row', 'let fields = row[..l.row_bytes/8]'),
     ('let len = 4 +', 'let len = l.folds +'), ('high[len-4..]', 'high[len-l.folds..]'))
edit('wire.rs', ('1_032', '784'))
edit('compact_wire.rs', ('; 21]', '; 20]'), ('    (L1 + 816, '+('16' if full else '17')+'),\n', ''),
     ('L1 + 920, '+('11' if full else '12'), 'L1 + 672, '+('11' if full else '13')),
     ('L1 + 1024', 'L1 + 776'))


if name.endswith('paid'):
    # Conditional on halving agreement while retaining all exceptional sites.
    # This is the draw inequality, not a proof of the new agreement bound.
    n, q, allowance, old = ((1 << 22, 17, 65000 + 658 + 20, 267698353477)
                            if full else (7602176, 15, 56000 + 20, 4902385640642))
    preimages = ((1 << 40) + n - 1) // n
    ticket = (1895 << (64 + 40*q - 139)) // (allowance * preimages)**q
    assert 0 < ticket < old
    edit('profile.rs', (str(old), str(ticket)))
    if not full:
        sys.path.insert(0, str(here.parent))
        from grades import schedule, required_bits
        grades = [required_bits(allowance, q, ticket, r, 1600) for r in range(23)]
        assert min(grades) >= 229
        edit('tree_shared.rs', (str(list(schedule(1600)[0])), str(grades)))

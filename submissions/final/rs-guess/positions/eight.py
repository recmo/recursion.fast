"""Standalone 20-bit full-rate 3/4/4 opening experiment, outside dispatch."""
import sys
import subprocess
from pathlib import Path
src = Path(__file__).parent
base, out = map(Path,sys.argv[1:3])
subprocess.run([sys.executable,'-B',src/'terminal.py',base,out,'9'],check=True)

def edit(name,*pairs):
    p=out/name
    s=p.read_text()
    for a,b in pairs:
        assert a in s,a
        s=s.replace(a,b)
    p.write_text(s)

edit('Cargo.toml',('bench_9','bench_8'))
edit('src/main.rs',('ROW, SUFFIX,','ROW,'),('COLS: usize = 9','COLS: usize = 8'),('opening/09','opening/08'),
     ('1 << 21','1 << 20'))
edit('src/bridge.rs',('144','128'),('i%16','i%8'),('i/16','i/8'),('1<<19','1<<18'),('16*LOW','8*LOW'))
edit('src/bridge_shared.rs',('16 * LOW','8 * LOW'),('1 << 21','1 << 20'))
edit('src/profile.rs', ('7 * 16','0'),('folds: 4,','folds: if i == 0 {3} else {4},'),
     ('row_bytes: ROW','row_bytes: if i == 0 {128} else {ROW}'),
     ('block(6889, &thresholds([8286, 9846, 13152, 13267]))',
      'Block {active: &[6,7,8], seed: threshold(6889), fold: &[threshold(8286),threshold(9846),threshold(13152)]}'))
# CRT workspace is still 16 lanes. Pad only its input. Fold eight lanes.
edit('src/tree.rs',('ROW - SUFFIX','128'),('144 | 176','128 | 144'),
     ('    if bytes_per_leaf < ROW {','''    let expanded;
    let f = if i==0 {
        assert_eq!(f.len(), 8*LOW[0]);
        expanded = f.chunks_exact(8).flat_map(|x| x.iter().copied().chain([E::ZERO;8])).collect::<Vec<_>>();
        expanded.as_slice()
    } else { f };
    if bytes_per_leaf < ROW {'''))
edit('src/opening.rs',('blocks[0], 4, &commitment','blocks[0], 3, &commitment'),
     ('let fields = row','let fields = row[..l.row_bytes/8]'),
     ('let len = 4 +','let len = l.folds +'),('high[len-4..]','high[len-l.folds..]'))
edit('src/wire.rs',('1_216','968'))
# The full eight-lane row has no zero suffix. Send the nonces separately.
p=out/'src/compact_wire.rs'
s=p.read_text()
t=s[s.index('const NONCES'):s.index('// For 14')].replace('; 21]','; 20]').replace('    (FRONT + 1000, 22),\n','').replace('1104','856').replace('1208','960')
p.write_text('''use super::wire::{FIXED, FRONT, L1, L2, write_nonce};
use super::QUERY_BITS;
''' +t+ (src/'nonce_table.rs').read_text())

"""Full-domain RRS opening driver. Requires a staged master terminal plus pin."""
import sys
import shutil
import subprocess
from pathlib import Path
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from stage_opening import edit, terminal, install
base, out = map(Path,sys.argv[1:3])
cols = int(sys.argv[3])
assert cols in (9,12,13,14)
crates = base/'pin/src/crates'
subprocess.run([sys.executable,'-B',terminal/'compact_l0/bench/stage.py',crates,out],check=True)
edit(out/'Cargo.toml', ('name = "bench_l0"', f'name = "bench_{cols}"'))
src = out/'src'
master = base/'src/terminal'
if 'let windows = 26usize' not in (master/'tree.rs').read_text():
    raise ValueError('expected master 26-window selector')
packed = terminal.parents[1]
shutil.copyfile(here.parent/'opening14.rs',src/'main.rs')
for name in ['bridge_shared','opening']:
    shutil.copyfile(packed/(name+'.rs'),src/(name+'.rs'))
for name in ['compact_wire','wire','signed']:
    shutil.copyfile(terminal/'fast11'/(name+'.rs'),src/(name+'.rs'))
install(src,cols==9)
if cols==9:
    edit(src/'main.rs',('[24832, 1552, 97]','[32768, 2048, 128]'))
else:
    for name in ['compact_wire.rs','wire.rs','signed.rs','tree.rs','tree_shared.rs','bit_labels.rs','opening.rs','domain.rs','profile.rs','stop0.bin','stop1.bin','stop2.bin']:
        shutil.copyfile(master/name,src/name)
    shutil.copyfile(master/'recover9.rs',src/'recover9.rs')
    edit(src/'main.rs',('mod signed;', 'mod signed;\nmod recover9;'))
    edit(src/'wire.rs',('HEADER: usize = 120','HEADER: usize = 840'))
edit(src/'main.rs',('mod layout;',f'const COLS: usize = {cols};'),('mod placement;',''),
     ('packed674/opening/14',f'packed674/opening/{cols:02}'),
     ('let mut seed = 739391u64;', 'let mut seed = std::env::args().nth(1).unwrap().parse::<u64>().unwrap();'))
edit(src/'tree.rs', ('176 | 192 | 224','144 | 176 | 192 | 208 | 224'))
edit(src/'profile.rs', (('5' if cols==9 else '2')+' * 16',str(16-cols)+' * 16'))
(src/'bridge.rs').write_text('''include!("bridge_shared.rs");
// Column major, with the same live coefficient count for the two public layouts.
fn live() -> usize {
    (match COLS { 14 => 169, 13 => 156, _ => 144 }) * 2048
}
fn physical(i: usize) -> usize { (i%16)*LOW[0] + i/16 }
fn padding(i: usize) -> bool { i%16 >= COLS || physical(i) >= live() }
pub fn supported() -> Vec<bool> {
    let mut support = vec![false;1<<19];
    for i in 0..16*LOW[0] {
        if !padding(i) { assert!(!std::mem::replace(&mut support[physical(i)],true)); }
    }
    assert_eq!(support.iter().filter(|x| **x).count(),live());
    support
}
''')

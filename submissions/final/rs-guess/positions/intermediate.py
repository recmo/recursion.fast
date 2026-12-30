"""Adapt a fresh witness/stage.sh joint crate to the 7/6 intermediate."""
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from stage_opening import edit
src = Path(sys.argv[1]) / 'src'
# The v3 GFNI pin borrows all of Scratch when only staged is read.
gkr = src.parent/'gkr/src/products_gfni.rs'
call = 'self.accumulate(s.staged_slice(), n_active, &mut s.acc);'
if call in gkr.read_text():
    edit(gkr, (call, 'let mut acc = *s.acc; self.accumulate(s.staged_slice(), n_active, &mut acc); *s.acc = acc;'))
if sys.argv[2] != 'signed':
    edit(src/'main.rs', ('set_num_threads(4)','set_num_threads(8)'),
     ('let (pi, trace) = prove', 'let start = std::time::Instant::now();\n    let (pi, trace) = prove'),
     ('let root = keccak::data_root','println!("prover {:?}", start.elapsed());\n    let root = keccak::data_root'))
if sys.argv[2] == 'master':
    sys.exit(0)
assert sys.argv[2] in ('76','signed')
edit(src/'shared.rs',
     ('ROW_LOG: usize = 14','ROW_LOG: usize = 15'),
     ('PAD_LANES: usize = 256','PAD_LANES: usize = 128'),
     ('WIDTH: usize = 194','WIDTH: usize = 97'),
     ('0..98 => Some(193 - s)','0..49 => Some(96 - s)'),
     ('128..192 => Some(95 - (s - 128))','64..96 => Some(47 - (s - 64))'),
     ('192..256 if s & 8 == 0 => Some(31 - ((s - 192) / 16 * 8 + s % 8))',
      '96..128 if s & 4 == 0 => Some(15 - ((s - 96) / 8 * 4 + s % 4))'),
     ('&header).forbid(vec![128, 512, 1552])','&header).forbid(vec![128, 776, 1024])'),
     ('&mut claim, 8);','&mut claim, 7);'), ('high.len(), 8','high.len(), 7'),
     ('&d.f), 64, 20','&d.f), 128, 20'),('positions(tr, 22, 27, 21)','positions(tr, 22, 31, 20)'),
     ('d.stride = 32','d.stride = 64'), ('&mut claim, 5);','&mut claim, 6);'),
     ('d.f.len(), 517','d.f.len(), 518'),('header.len(), 166408','header.len(), 161872'),
     ('trace.len(), 1585','trace.len(), 1624'),('        278999','        277143'))
edit(src/'rows.rs',('2,17,22,194,8,5,22,20,6,6,27,20,21,20','3,17,22,97,7,6,22,20,6,6,31,20,20,20'))
edit(src/'prove.rs',('166408','161872'),('1585','1624'))
# Use the actual Lean schedule for the length assertions.
(src/'lengths.txt').write_text((src.parent.parent/'lengths76').read_text())

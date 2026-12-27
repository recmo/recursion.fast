"""Experimental native bit labels. Never emits a scored package or format marker."""
import argparse
from pathlib import Path
import shutil

from grades import schedule
from stage_opening import edit
import stopping as s


def stage(dest, rows, policy):
    """Use a fresh 14-column terminal prepared by stage_opening.py --terminal."""
    s.compress(dest)
    s.stage(dest,policy)
    shutil.copyfile(Path(__file__).with_name('bit_labels.rs'),dest/'bit_labels.rs')
    table = ',\n'.join('    &'+str(list(row)) for row in rows)
    shared = dest/'tree_shared.rs'
    orig = shared.read_text()
    old = orig[orig.index('fn width('):orig.index('fn leaf(')]
    edit(shared,
         (old, '''mod labels { include!("bit_labels.rs"); }
const GRADES: [&[usize];3] = [
'''+table+'''
];
fn width(i: usize, node: usize) -> usize {
    if node == 1 { 256 } else { GRADES[i][LEVELS[i].height - node.ilog2() as usize] }
}
'''),
         ('0xe0 } else { 0xf0', '0xa0 } else { 0x80'),
         ('32 - width(i, node)', '256 - width(i, node)'),
         ('''        buf.extend_from_slice(&a[..24]);
        buf.resize(buf.len() + 32 - w, 0);
        buf.extend_from_slice(&a[24 + 32 - w..]);''',
          '''        let mut d = *a;
        labels::trim(&mut d, w);
        buf.extend_from_slice(&d);'''),
         ('''        for node in path(i, pos) {
            result.extend_from_slice(&self.nodes[node][..24]);
            result.extend_from_slice(&self.nodes[node][56 - width(i, node)..]);
        }''',
          '''        let mut writer = labels::Writer::default();
        for node in path(i, pos) {
            writer.push(&self.nodes[node], width(i, node));
        }
        result.extend(writer.finish());'''),
         ('    while let Some((id, d)) = live.pop_last() {',
          '    let mut reader = labels::Reader::default();\n    while let Some((id, d)) = live.pop_last() {'),
         ('            return (d == root', '            reader.finish(paths)?;\n            return (d == root'),
         ('''            let w = width(i, id);
            let mut h = [0; 32];
            h[..24].copy_from_slice(take(paths, 24)?);
            h[56 - w..].copy_from_slice(take(paths, w - 24)?);
            h''','            reader.read(paths, width(i, id))?'))
    # Both hash backends already handle complete 32-byte children. Mask
    # children in place once their subtrees are complete. Opening reads
    # only the retained bits, so it need never recover discarded bits.
    edit(dest/'tree.rs',
         ('let tag = 0xf0 + (32 - width(i, first)) as u8;',
          '''let tag = 0x80 + (256 - width(i, first)) as u8;
        let bits = width(i, 2 * first);
        for child in &mut after[..2*count] {
            labels::trim(child, bits);
        }'''),
         ('width(i, 2 * first),','32,'),
         ('0xe0 + (32 - width(i, first))','0xa0 + (256 - width(i, first))'),
         ('.map(|u| width(i, u)).sum::<usize>();',
          '.map(|u| width(i, u)).sum::<usize>().div_ceil(8);'))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stage',type=Path)
    p.add_argument('--bank',type=int,choices=(1841,1583,1600),default=1841)
    args = p.parse_args()
    rows = schedule(args.bank)
    # Shift the target by the estimated first-ticket saving, including
    # roughly 1.3 bytes of expected end padding across the three layers.
    target = {1841:37846,1583:37819,1600:37817}[args.bank]
    policy = s.train(100000,401,48,6,target,400,recover=True,grades=rows)
    if args.stage:
        stage(args.stage.resolve(),rows,policy)
    for seed in (769071,2950122):
        a,b,c,d = s.evaluate(policy,50000,seed,recover=True,grades=rows)
        assert (a>=b).all() and (c<=d).all() and (d-c<=48*s.WINDOW).all()
        print(args.bank,seed,'first',a.mean(),'selected',b.mean(),'trials',d.mean())

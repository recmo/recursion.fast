"""Exhaustive small scheduling tests and isolated native chooser tests."""
from functools import lru_cache
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import adaptive_stage as stage
from nine_adaptive import BATCH, FIXED, Layer, TICKETS, counts, native_limits, optimize


def exhaustive(layers, chunks, price):
    """Enumerate one-draw chunks, independently choosing stop or continue."""
    @lru_cache(maxsize=None)
    def value(i, j, incumbent):
        if i == len(layers):
            return 0.
        l = layers[i]
        stop = (incumbent+value(i+1,j,None)) if incumbent is not None else float('inf')
        if j == 0:
            return stop if incumbent is not None else l.mean + price/l.ticket + value(i+1,0,None)
        more = (1-l.ticket)*value(i,j-1,incumbent)
        for k,x in enumerate(l.x):
            # Below, the tiny path law is {first:1, second:2}.
            more += l.ticket*(k+1)/3*value(i,j-1,x if incumbent is None else min(incumbent,x))
        return min(stop, more)
    return value(0,chunks,None)


class Adaptive(unittest.TestCase):
    def test_bellman_and_forward(self):
        layers = [Layer({2:1,11:2},t,1,1) for t in (.5,.25,.125)]
        for j in range(10):
            for price in (0.,.01,2.):
                row,cuts = optimize(layers,j,price*1e9)
                self.assertAlmostEqual(row['mean']-FIXED+price*(row['trials']-j),
                                       exhaustive(layers,j,price))
                direct,_ = optimize(layers,j,policy=cuts)
                self.assertAlmostEqual(direct['mean'],row['mean'])
                self.assertAlmostEqual(direct['trials'],row['trials'])
                self.assertLessEqual(row['p95'],row['p99'])
                self.assertLessEqual(row['p99'],row['p999'])
        first,_ = optimize(layers,0)
        self.assertAlmostEqual(first['trials'],14.)
        self.assertEqual(first['missing'],[1.,0.,0.])

    @unittest.skipUnless(os.getenv('NINE_PMF'), 'set NINE_PMF to production cache')
    def test_table(self):
        paths = counts(Path(os.environ['NINE_PMF']))
        self.assertEqual(native_limits(paths),json.loads(stage.LIMITS.read_text()))
        layers = [Layer(h,t,128*BATCH) for h,t in zip(paths,TICKETS)]
        row,cuts = optimize(layers,238,1000.)
        self.assertEqual(cuts[:2],[r[:239] for r in native_limits_from_disk()])
        self.assertAlmostEqual(row['mean'],39645.71809,places=4)
        self.assertEqual(row['p99'],238*128*BATCH)
        self.assertEqual(row['p999'],8918663168)

    @unittest.skipUnless(os.getenv("ELEVEN_PMF"), "set ELEVEN_PMF to the 17/11/9 cache")
    def test_eleven_table(self):
        import eleven_domain as spec
        paths = counts(Path(os.environ["ELEVEN_PMF"]),schedule=spec.SCHEDULE)
        tickets = tuple(t/(1<<64) for t in spec.NEW)
        self.assertEqual(native_limits(paths,tickets),json.loads(stage.ELEVEN_LIMITS.read_text()))
        layers = [Layer(h,t,128*BATCH) for h,t in zip(paths,tickets)]
        row,_ = optimize(layers,238,1000.,fixed=19520)
        self.assertAlmostEqual(row['mean'],39438.37837,places=4)
        self.assertEqual(row['p99'],238*128*BATCH)
        self.assertEqual(row['p999'],9183690752)

    @unittest.skipUnless(os.getenv("ELEVEN_PMF"), "set ELEVEN_PMF to the 17/11/9 cache")
    def test_tight_table(self):
        import tight_l0 as spec
        from list_screen import screen
        paths = counts(Path(os.environ["ELEVEN_PMF"]),schedule=spec.SCHEDULE)
        limit, bits, size, _, _, tickets = screen(132000, 17)
        self.assertEqual(limit, spec.NEW[0])
        self.assertEqual(bits, 34)
        self.assertAlmostEqual(size, 40134.213317, places=5)
        self.assertEqual(screen(132000, 16)[4], 27015249920)
        self.assertEqual(native_limits(paths,tickets),json.loads(spec.LIMITS.read_text()))
        layers = [Layer(h,t,128*BATCH) for h,t in zip(paths,tickets)]
        row,_ = optimize(layers,223,1000.,fixed=19520)
        self.assertAlmostEqual(row["mean"],39359.6218,places=4)
        self.assertEqual(row["p999"],8738045952)

    @unittest.skipUnless(os.getenv("ELEVEN_PMF"), "set ELEVEN_PMF to the 17/11/9 cache")
    def test_width_table(self):
        import width_l0 as spec
        from list_screen import screen
        paths = counts(Path(os.environ["ELEVEN_PMF"]),schedule=spec.SCHEDULE)
        limit, bits, size, _, _, tickets = screen(130000, 17)
        self.assertEqual(limit, spec.NEW[0])
        self.assertEqual(bits, 34)
        self.assertAlmostEqual(size, 40134.213317, places=5)
        self.assertEqual(screen(130000, 16)[4], 21434466304)
        self.assertEqual(native_limits(paths,tickets),json.loads(spec.LIMITS.read_text()))
        layers = [Layer(h,t,128*BATCH) for h,t in zip(paths,tickets)]
        row,_ = optimize(layers,223,1000.,fixed=19520)
        self.assertAlmostEqual(row["mean"],39335.4675,places=4)
        self.assertEqual(row["p999"],8709996544)

    @unittest.skipUnless(os.getenv('NINE_TERMINAL'), 'set NINE_TERMINAL to staged first source')
    def test_staged_chooser(self):
        self.check_stage(Path(os.environ['NINE_TERMINAL']),False)

    @unittest.skipUnless(os.getenv('ELEVEN_TERMINAL'), 'set ELEVEN_TERMINAL to staged first source')
    def test_eleven_chooser(self):
        self.check_stage(Path(os.environ['ELEVEN_TERMINAL']),True)

    @unittest.skipUnless(os.getenv('ELEVEN_TERMINAL'), 'set ELEVEN_TERMINAL to staged first source')
    def test_tight_chooser(self):
        import tight_l0
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            for name in ('mod.rs','tree.rs','compact_wire.rs'):
                (d/name).write_bytes((Path(os.environ['ELEVEN_TERMINAL'])/name).read_bytes())
            original = (d/'mod.rs').read_text()
            tight_l0.stage(d, 'native')
            self.check_stage(d, False, tight=True)
            (d/'mod.rs').write_text(original)
            tight_l0.stage(d, 'native', width=True)
            self.check_stage(d, False, width=True)

    def check_stage(self,d,eleven,tight=False,width=False):
        files = [(d/f'{name}.rs').read_text() for name in ('mod','tree','compact_wire')]
        for bad in (-1,512):
            with self.assertRaises(ValueError):
                stage.rewrite(*files,bad,eleven=eleven,tight=tight,width=width)
        for k in (0,511):
            stage.rewrite(*files,k,eleven=eleven,tight=tight,width=width)
        with self.assertRaises(ValueError):
            stage.rewrite(*files,238,eleven=not eleven)
        main, tree = stage.rewrite(*files,238,eleven=eleven,tight=tight,width=width)
        with self.assertRaises(ValueError):
            stage.rewrite(main,tree,files[2],238,eleven=eleven,tight=tight,width=width)
        rule = main[main.index('const CHUNKS:'):main.index('const fn layer(')]
        chooser = tree[tree.index('pub fn choose('):tree.index('impl Tree {')]
        self.assertNotIn('BUDGET',chooser)
        # Keep the actual 128 batches per chunk but downsize each mocked
        # hash batch from 262144 to four entries. No original file is edited.
        rule = stage.once(rule, 'const BATCH: usize = 1 << 18;', 'const BATCH: usize = 4;')
        with tempfile.TemporaryDirectory() as work:
            src,exe = Path(work)/'check.rs',Path(work)/'check'
            caps = '[35,37,34]' if eleven or tight or width else '[36,34,36]'
            src.write_text(rule+STUBS+chooser+TESTS.replace('[36,34,36]',caps))
            subprocess.run(['rustc','--edition=2024','--test',src,'-o',exe],check=True)
            subprocess.run([exe,'--test-threads=1'],check=True)


def native_limits_from_disk():
    return json.loads(stage.LIMITS.read_text())


STUBS = """
pub type Digest = [u8;32];
pub trait Oracle { fn answer(&self, n: usize) -> usize; }
impl Oracle for Vec<(usize,usize)> {
    fn answer(&self,n: usize) -> usize {
        self.iter().find(|x| x.0==n).map_or(0, |x| x.1)
    }
}
mod oracle {
    use super::*;
    pub fn batch_nonces(o: &dyn Oracle, _: &Digest, start: u64, hashes: &mut [Digest]) {
        for (j,h) in hashes.iter_mut().enumerate() {
            h[..8].copy_from_slice(&o.answer(start as usize+j).to_le_bytes());
        }
    }
}
mod codec {
    pub fn pow_lane(h: &super::Digest) -> u64 { (h[..8] == [0;8]) as u64 }
}
struct Level { query_t: u64 }
const LEVELS: [Level;3] = [const { Level {query_t:1} };3];
fn positions(_: &dyn Oracle, _: usize, h: Digest) -> (Vec<usize>,Digest) {
    (vec![usize::from_le_bytes(h[..8].try_into().unwrap())],h)
}
fn path(_: usize, pos: &[usize]) -> Vec<usize> { pos.to_vec() }
fn width(_: usize, u: usize) -> usize { u }
"""

TESTS = """
#[test]
fn shared_budget() {
    let mut left = 4;
    // Above cutoff at the first boundary, then exact equality.
    let offers = vec![(3,LIMITS[0][3]+1), (CHUNK+2,LIMITS[0][2]), (3*CHUNK,1)];
    assert_eq!(choose(&offers,0,[0;32],&mut left).0,CHUNK as u64+2);
    assert_eq!(left,2);
    let offers = vec![(2,1), (3,1), (CHUNK+2,1)];
    assert_eq!(choose(&offers,1,[0;32],&mut left).0,2);
    assert_eq!(left,1);
    // L2 consumes every remaining batch even after finding a valid nonce.
    let offers = vec![(0,2),(CHUNK-1,1)];
    assert_eq!(choose(&offers,2,[0;32],&mut left).0,CHUNK as u64-1);
    assert_eq!(left,0);
}
#[test]
fn fallback_and_last() {
    for i in 0..3 {
        let mut left = 1;
        let offers = vec![(CHUNK+BATCH,100), (CHUNK+BATCH+1,1)];
        assert_eq!(choose(&offers,i,[0;32],&mut left).0,(CHUNK+BATCH) as u64);
        assert_eq!(left,0);
        let offers = vec![(1,100),(2,1)];
        assert_eq!(choose(&offers,i,[0;32],&mut left).0,1);
        assert_eq!(left,0);
    }
    let mut left = 2;
    assert_eq!(choose(&vec![(0,1),(2*CHUNK-1,1)],2,[0;32],&mut left).0,0);
    assert_eq!(left,0);
}
#[test]
fn capacity() {
    for (i,w) in [36,34,36].into_iter().enumerate() {
        allow_batch(i,(1usize<<w)-BATCH);
        assert!(std::panic::catch_unwind(||allow_batch(i,1usize<<w)).is_err());
    }
}
"""


if __name__ == '__main__':
    unittest.main()

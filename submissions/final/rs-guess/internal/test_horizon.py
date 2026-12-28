"""Regression checks for the private terminal's logical search budget."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import numpy as np
import holdout


class SearchHorizon(unittest.TestCase):
    def test_schedule_defaults(self):
        for split, expected in ((1600, 26), (1841, 48)):
            policy, _ = holdout.train(split)
            self.assertEqual([len(flags) - 1 for _, _, flags in policy], [expected] * 3)

    def test_bounds(self):
        for horizon in (-1, 49):
            with self.assertRaises(ValueError):
                holdout.train(1600, horizon)

    def test_shared_mandatory_draws(self):
        for split in (1841, 1600):
            first, opts = holdout.train(split, 0)
            short, _ = holdout.train(split, 8)
            a, b, c, d = holdout.stopping.evaluate(first, 2000, 315, **opts)
            np.testing.assert_array_equal(a, b)
            np.testing.assert_array_equal(c, d)
            x, y, mandatory, total = holdout.stopping.evaluate(short, 2000, 315, **opts)
            np.testing.assert_array_equal(a, x)
            np.testing.assert_array_equal(c, mandatory)
            self.assertTrue((y <= x).all() and (y < x).any())
            self.assertTrue((total >= mandatory).all())
            self.assertTrue((total - mandatory <= 8 * holdout.stopping.WINDOW).all())

    def test_prebuilt_mismatch(self):
        root = Path(__file__).resolve().parents[4]
        package = 'submissions/final/packed674/unified/terminal/package-native.sh'
        with tempfile.TemporaryDirectory() as tmp:
            build = Path(tmp)
            assembly = build / 'asm-accelerated' / 'final.s'
            assembly.parent.mkdir()
            entry = build / 'entry'
            for marker, requested in (('', '8'), ('# terminal-horizon=8\n', '48')):
                assembly.write_text(marker + '\n# terminal-cpu=v4\n\n'
                                    '# unified-wire=fast14-compact-15-12-9-private-1600\n')
                env = dict(os.environ, LINK_PREBUILT='1', REUSE_RECURSIVE='1',
                           UNIFIED_CPU='v4', TERMINAL_COLUMNS='14', TERMINAL_HORIZON=requested,
                           TERMINAL_DRAWS='15-12-9-private-1600')
                result = subprocess.run(['bash', package, build, assembly, entry],
                                        cwd=root, env=env, text=True, capture_output=True)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn('horizon mismatch', result.stderr)
                self.assertFalse(entry.exists())


if __name__ == '__main__':
    unittest.main()

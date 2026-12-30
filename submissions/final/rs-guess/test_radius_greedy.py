"""Regression tests for the contiguous-grid certificate generator."""
import json
from pathlib import Path
import tempfile
import unittest

from radius_greedy import Y, batch_sizes, grids, modules
from radius_profile import RECOVERED, REFIT


class GridTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.paths = [Path(tmp.name)/str(i) for i in range(2)]
        for layer, n in enumerate(RECOVERED.leaves):
            rows = [[0, Y, i, 1] for i in range(n)]
            self.paths[layer].write_text(json.dumps([layer, n, rows]))

    def test_partition(self):
        a, n, rows = json.loads(self.paths[0].read_text())
        rows[:1] = [[120, Y, 0, 1], [0, 120, 0, 1]]
        self.paths[0].write_text(json.dumps([a, n, rows]))
        self.assertEqual(grids(RECOVERED, self.paths[::-1])[0][0], [0, 120, Y])
        _, source = next(modules(RECOVERED, self.paths, max_batch=1))
        self.assertIn('Greedy.glue block0_0 (block0_1)', source)
        self.assertIn('Greedy.Checked tasks 0 0 10000000000', source)

    def test_reject_incomplete_or_overlapping(self):
        a, n, rows = json.loads(self.paths[0].read_text())
        for cells in ([], [(1, Y)], [(0, Y-1)], [(0, 100), (99, Y)],
                      [(0, 100), (101, Y)], [(0, 0), (0, Y)], [(False, Y)]):
            changed = [[l, h, 0, 1] for l, h in cells] + rows[1:]
            self.paths[0].write_text(json.dumps([a, n, changed]))
            with self.subTest(cells=cells), self.assertRaises(ValueError):
                grids(RECOVERED, self.paths)

    def test_duplicate_layer(self):
        with self.assertRaises(ValueError):
            grids(RECOVERED, [self.paths[1]]*2)

    def test_refit_witness(self):
        from radius_literal import leaves
        from radius_witness import slot
        self.assertEqual(REFIT.marks, RECOVERED.marks)
        self.assertEqual(sum(REFIT.protocols) + 326, 1147)
        for layer in (0, 1):
            rows = leaves(layer, REFIT)
            self.assertEqual(len(rows), REFIT.leaves[layer])
            terms = [t for *_, trials in rows for t in trials]
            self.assertEqual(len(terms), REFIT.trials[layer])
            groups = [g for t in terms for g in t[3]]
            self.assertEqual(len(groups), REFIT.groups[layer])
            for group in groups:
                for side in group[3:5]:
                    slot(side)

    def test_batch_size(self):
        for layer, count in enumerate(RECOVERED.leaves):
            sizes = batch_sizes(layer, RECOVERED, max_batch=8)
            self.assertEqual(len(sizes), count)
            self.assertTrue(all(1 <= b <= 8 for b in sizes))

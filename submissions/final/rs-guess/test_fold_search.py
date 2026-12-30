"""Independent checks for the folding search's byte and work bounds."""

import unittest
from itertools import product
from math import log
from types import SimpleNamespace
from unittest.mock import patch

import numpy as np

import fold_border as border
import fold_search as search
import fold_trials as trials
import joint
import radius_tail
import stopping


class FoldTests(unittest.TestCase):
    def test_ordered_paths(self):
        for n in range(2, 11):
            row = tuple(8 * (i + 27) for i in range((n - 1).bit_length()))
            upper = border.moments(n, row, 3)
            for q in range(1, 4):
                draws = np.array(list(product(range(n), repeat=q)))
                with patch.object(stopping, "LAYERS", [SimpleNamespace(n=n)]):
                    cost = stopping.costs(0, draws, grades=[row])
                exact = np.exp2(-cost / 45).mean()
                approx = search.moment(n, q, row, log(2) / 45)
                directed = upper[q] / border.S / n**q
                self.assertAlmostEqual(exact, approx, places=13)
                self.assertAlmostEqual(exact, directed, places=13)
                self.assertGreaterEqual(directed + 1e-15, exact)

    def test_reference(self):
        fixed = search.CORE + 16 * 97
        work = 0
        for i, (w, k, m, b, n, q) in enumerate(trials.BASE):
            live = (6, 7, 8, 9)
            _, g, cuts = trials.probes(k, b, live)
            self.assertEqual(
                trials.reserve(k, b, live, g, cuts), joint.reserve(k, b, g, cuts)
            )
            self.assertEqual(
                border.minimum_live(k, b, 4), live if i < 2 else (6, 7, 8, 8)
            )
            fixed += search.overhead(4, live) + 16 * (w - int(i == 2)) * q
            work += search.hashes(w) * n * search.BLOCK - 1
        self.assertEqual(fixed, 16344)
        self.assertEqual(work, 71827453)

    def test_shortening_range(self):
        for row in search.PAPER:
            self.assertGreaterEqual(row.bits, 17)
            price = max(3, (search.BLOCK // (row.m + 61)).bit_length() - 1)
            self.assertLessEqual((200 - row.bits) // price, 45)
            if price > 3:
                self.assertLessEqual((row.m + 61) * 2**price, search.BLOCK)

    def test_simplified_proof_keeps_reference_openings(self):
        for ref, row in zip(trials.BASE, trials.SIMPLE, strict=True):
            w, k, m, b, n, q = row
            self.assertEqual((w, k, n, q), (ref[0], ref[1], ref[4], ref[5]))
            self.assertTrue(any(
                (r.k, r.m, r.bits) == (k, m, b) and r.blocks >= n
                for r in search.PAPER
            ))
            live = (6, 7, 8, 9)
            work, seed, cuts = trials.probes(k, b, live)
            self.assertLessEqual(trials.reserve(k, b, live, seed, cuts), 1)
            self.assertLessEqual(work, 2300000 if w == 14 else 900000)

    def test_sparse_proof_parameters(self):
        fixed = search.CORE + 16 * 97
        for i, (w, k, m, b, n, q) in enumerate(trials.SPARSE):
            # L2 restricts its 21-block theorem to 19 blocks.
            self.assertIn(search.Bound(k, 21 if i == 2 else n, m, b), search.PAPER)
            live = (7, 8, 9, 9) if i == 0 else (6, 7, 8, 9)
            work, seed, cuts = trials.probes(k, b, live)
            self.assertLessEqual(trials.reserve(k, b, live, seed, cuts), 1)
            self.assertLessEqual(work, 420000 if i == 0 else 900000)
            fixed += search.overhead(4, live) + 16 * (w - int(i == 2)) * q
        self.assertEqual(fixed, 16392)

    def test_relaxations(self):
        t = (joint.U + 6199999) // 6200000
        self.assertGreater(
            100 * radius_tail.unfinished([t], search.TRIALS, False), radius_tail.S
        )
        self.assertLess(1895 * 6200000 * 8**border.QMAX, 2**139)
        self.assertLess(6200000 * joint.UNIT, 2**23 * joint.U)
        for i in range(-10, 11):
            self.assertEqual(border.log_floor(1 << (10 + i), 1024), 45 * i)

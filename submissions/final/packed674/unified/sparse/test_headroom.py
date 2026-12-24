"""Small independent checks for the #1053 search model."""
from itertools import product
from unittest import TestCase
from unittest.mock import patch

import headroom as h


class Headroom(TestCase):
    def test_best_given_success(self):
        # One draw misses with probability 1/2, or gives 3 or 9 equiprobably.
        with patch.object(h, "P", (.1,.2,.5)):
            self.assertAlmostEqual(h.saving({3:1,9:1},1),0)
            for n in range(2,6):
                samples = [min(x) for x in product((10,10,3,9),repeat=n) if min(x)<10]
                self.assertAlmostEqual(h.saving({3:1,9:1},n),6-sum(samples)/len(samples))

    def test_time_and_reserve(self):
        with patch.object(h, "P", (.25,.375,.5)), patch.object(h, "BATCH", 1):
            for budget in range(9):
                _,tail,_ = h.work_law((0,0,0),batch=1,tickets=h.P)
                ok,gain = h.last_window({3:1,9:1},budget)
                self.assertAlmostEqual(ok,1-tail(budget))
                self.assertGreaterEqual(gain,0)
                self.assertEqual(h.last_window({3:1,9:1},budget,budget),(ok,0))
                self.assertLessEqual(h.last_window({3:1,9:1},budget,1)[1],gain)
            self.assertGreater(gain,0)

    def test_sparse_row_budget(self):
        bounds = (130000,12000,1000)
        self.assertAlmostEqual(h.screen(bounds,(17,11,9))[0],40134.21,places=2)
        self.assertAlmostEqual(h.screen(bounds,(16,11,9))[0],39435.91,places=2)
        self.assertAlmostEqual(h.screen(bounds,(15,11,9))[0],38734.81,places=2)

import unittest

from runtime_frontier import BATCH, TICKETS, fit, forecast, overrun, work_law


class RuntimeTests(unittest.TestCase):
    def test_mixed_units(self):
        log = "\n".join(f"L{i} search {i+1} trials, 0 sibling bytes\nL{i} search+open {t} payload 0"
                        for i, t in enumerate(("1s", "500ms", "500000µs")))
        self.assertEqual(fit(log, 3), (1., 1/3))
        with self.assertRaises(ValueError):
            fit(log, 1)
        with self.assertRaises(ValueError):
            fit(log+log, 10)

    def test_first_eligible(self):
        row = dict(base=0, missing=[1., 0., 0.])
        law = work_law((0, 0, 0), tickets=TICKETS)
        for k in (0, 1, 23, 1000, 10000, 50000):
            self.assertEqual(overrun(row, k*BATCH+11), law[1](k*BATCH))

    def test_tail_boundary(self):
        row = dict(base=4*BATCH, missing=[0., 0., .05], trials=5*BATCH,
                   p95=4*BATCH, p99=8*BATCH, p999=10*BATCH)
        self.assertEqual(overrun(row, 4*BATCH-1), 1.)
        self.assertAlmostEqual(overrun(row, 5*BATCH-1), .05)
        self.assertAlmostEqual(overrun(row, 5*BATCH), .05*(1-TICKETS[-1])**BATCH, places=10)
        values = forecast(row, 1., 1/BATCH, 2., 10.)
        self.assertEqual(values["projected"]["p99"], 18.)
        self.assertAlmostEqual(values["cap_probability"], .05)


if __name__ == "__main__":
    unittest.main()

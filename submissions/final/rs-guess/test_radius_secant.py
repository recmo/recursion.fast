"""Regression checks for the two-tangent estimate and its collision split."""
import unittest
from unittest.mock import patch

from radius_blend import U, log, up
import radius_slots as slots
from radius_secant import P, exp_hi, improve
import numpy as np


class Secant(unittest.TestCase):
    def test_exponential_bounds(self):
        for x in (-40, -20, -1, 0, 1, 20, 40):
            # The product of two outward-rounded reciprocals brackets one.
            self.assertGreaterEqual(exp_hi(P*x)*exp_hi(-P*x), P*P)
        self.assertEqual(exp_hi(0), P)

    def test_clipping_gain(self):
        bounds = np.zeros(10000, dtype=np.int64)
        improve(bounds, 24838, 63500, 10, 10**7)
        # Neither orientation may exceed the mean or the clipping threshold.
        self.assertTrue(np.all(bounds <= np.arange(10000)*1000))
        self.assertLessEqual(bounds.max(), 24838*10**7//63500)
        self.assertGreater(bounds[5000], 3500000)
        self.assertGreater(bounds[2500], 2250000)

    def test_collision_split(self):
        k, m, n = 24838, 63500, 12582912
        clip = [0, 0, [], []]
        q = 10**7
        empty = slots.S - 45*q
        rank = 63*U
        F = log(1 << 64,k+2)
        charge = max(F + log(q,empty), 9*U) + rank-U
        fee = n*log(empty,slots.S)-9*rank*k+10*log(1,n*10+1)-360*U
        term = [1,10,2,[[9,q,slots.D//2,clip,clip,U,0]]]
        with patch.multiple(slots, secant=True, partition=True, tilt=True,
                            ladder=True, k=k,m=m,n=n,N=270000,
                            prices=lambda *args: (-U,0,U)):
            for band in (9,10,11,12):
                denom = 2500000 if band in (10,11) else 14000000
                for low, d in ((True,denom),(False,270000)):
                    self.assertEqual(slots.prepare(term,3,low=low,band=band)[3],
                                     fee-up(45*m*charge,d))

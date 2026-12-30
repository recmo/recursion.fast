"""Checks for the restricted shortening choice and both collision regimes."""
import unittest
from unittest.mock import patch

from radius_blend import U, log, up
from radius_lift import chord
from radius_mesh import slope
import radius_slots as slots


class Mesh(unittest.TestCase):
    def test_selected_row_is_conservative(self):
        cases = ((25, 16, 8), (48, 21, 12), (48, 29, 22), (54, 100, 1))
        for theta in (U//2, 48*U//49):
            for odds in (-9*U, -3*U, U):
                for loss in (0, 7):
                    self.assertLessEqual(slope(100, 80, odds, theta, cases, loss),
                                         chord(100, 80, odds, theta, cases, True, loss))

    def test_mesh_repeat_debit(self):
        k, m, n = 24838, 63000, 12582912
        clip = [0, 0, [], []]
        q = 10**7
        empty = slots.S - 45*q
        rank = 63*U
        F = log(1 << 64, k+2)
        charge = max(F + log(q, empty), 9*U) + rank-U
        fee = n*log(empty, slots.S)-9*rank*k+10*log(1, n*10+1)-360*U
        term = [1, 10, 2, [[9, q, slots.D//2, clip, clip, U, 0]]]
        with patch.multiple(slots, mesh_mode=True, secant=True, partition=True,
                            tilt=True, ladder=True, k=k, m=m, n=n, N=180000,
                            prices=lambda *args: (-U, 0, U)):
            for band in range(24):
                denom = 1000000 if 7 <= band <= 12 else 14000000
                for low, d in ((True, denom), (False, 180000)):
                    self.assertEqual(slots.prepare(term, 3, low=low, band=band)[3],
                                     fee-up(45*m*charge, d))

    def test_step_cuts_and_charges_agree(self):
        with patch.multiple(slots, step_mode=True, mesh_mode=True, secant=True, N=120000):
            for band in range(24):
                if band in (7, 8, 9, 10):
                    cut, denom = 2900000, 320000
                elif band in (11, 12):
                    cut, denom = 2600000, 950000
                else:
                    cut, denom = 2000000, 13000000
                self.assertEqual(slots.collision_cut(band), cut)
                self.assertEqual(slots.repeat_denominator(True, band), denom)
                self.assertEqual(slots.repeat_denominator(False, band), 120000)
                self.assertLess((cut*12582912)**10 * denom, (62500*10**7)**10 * 2**77)

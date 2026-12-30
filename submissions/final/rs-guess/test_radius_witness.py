"""Check packed group fields independently of the Lean generator."""
import gzip
import json
from pathlib import Path
import unittest

from radius_arithmetic import U
from radius_witness import limits, packed, slot


def decode_slot(n):
    shape = n % 2**20 - 256
    center = (n >> 20) % 2**20
    counts = [(n >> 40) % 8, (n >> 43) % 8]
    n >>= 46
    sides = []
    for count in counts:
        terms = []
        for _ in range(count):
            terms.append([n % 16, (n >> 4) % 2**23])
            n >>= 27
        sides.append(terms)
    if n:
        raise ValueError("unconsumed correction data")
    return [shape, center, *sides]


def groups(tree):
    if len(tree) == 2:
        for _, _, _, trial in tree[1]:
            yield from trial
    else:
        yield from groups(tree[2])
        yield from groups(tree[3])


class WitnessPacking(unittest.TestCase):
    def test_word_bounds(self):
        terms = [[15,2**23-1]]*7
        data = [2**20-257,2**20-1,terms,terms]
        self.assertEqual(decode_slot(int(slot(data),16)),data)
        for side in [terms+[[0,0]],[[0,2**23]],[[16,1]]]:
            with self.assertRaises(ValueError):
                slot([0,0,side,[]])

    def test_slot_round_trip(self):
        for variant, layer, expected in (("coarse",0,5827), ("coarse",1,5866),
                                         ("wide",0,3593), ("wide",1,3333)):
            count = 0
            path = Path(__file__).with_name(f"radius_{variant}{layer}.jsonl.gz")
            with gzip.open(path) as src:
                for _, _, tree in map(json.loads, src):
                    for _, _, _, two, one, _, _ in groups(tree):
                        for data in (two, one):
                            self.assertEqual(decode_slot(int(slot(data), 16)), data)
                        count += 1
            self.assertEqual(count, expected)

    def test_repeat_limits_match_expanded_slots(self):
        # Include all-negative pairs, zero miss, uneven lengths, and loss
        # that requires rounding up. The last slot has no suffix debit.
        for field in (0, 100*U):
            for rows in (
                [(1,-20*U,0,9*U,2*U,7)],
                [(3,-20*U,-2*U,8*U,U,1),(1,-25*U,-U,8*U,2*U,0),
                 (4,-30*U,-U,10*U,3*U,1)],
            ):
                pairs,slopes,clips = [],[],[]
                suffix = 0
                for length,pair,miss,odds,beta,loss in reversed(rows):
                    for _ in range(length):
                        pairs.append(field+pair+suffix)
                        slopes.append(beta)
                        clips.append(field+odds-beta-((loss*U+6)//7))
                        suffix += miss
                high = max(pairs)
                span = max(0,high,high-min(pairs)+max(slopes))
                self.assertEqual(limits(rows,field,7), f"⟨({high}),{span},{max(clips)}⟩")

    def test_overflow_is_rejected(self):
        for n in (-1, 16):
            with self.assertRaises(ValueError):
                packed([(n, 4), (0, 4)])

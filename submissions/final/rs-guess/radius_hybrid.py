"""Directed check of the mixed pair and triple tests in RadiusHybrid.md."""
import json
from pathlib import Path

from radius_triples import verify

if __name__ == '__main__':
    data = json.loads(Path(__file__).with_suffix('.json').read_text())
    assert len(data)==2 and [row[0] for row in data]==[21334,1355]
    assert [len(row[3]) for row in data]==[10,13]
    verify(14155776,21734,48902,48902,data[0],hybrid_bits=31)
    verify(4980736,1362,3065,3065,data[1],hybrid_bits=35)

"""Reconstruct selected siblings directly from a signed 15/12/9 trace.

This is a serialization cross-check. The compiled badge checks acceptance.
"""
import argparse
from pathlib import Path
import sys

from grades import LAYOUT, BYTES, schedule
from joint import width

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'harness'))
from rfh.signed import parse


def audit(data, graded):
    proof = parse(data)
    if proof is None:
        raise ValueError("invalid signed file")
    stream = bytearray()
    for i, (n, draws, _, _) in enumerate(LAYOUT):
        height = (n-1).bit_length()
        live = {}
        widths = []
        leaves = 0
        for query, answer in proof.trace:
            if len(query) not in (69, (229,261,261)[i]):
                continue
            index = int.from_bytes(query[-4:], 'little')
            if index >> 29 != i:
                continue
            node = index % (1 << 29)
            leaf = len(query) != 69
            tag = 224 if leaf else 240
            if not tag <= query[-5] <= tag+3:
                continue
            if not (1 <= node < 2*n and (node >= n) == leaf):
                raise ValueError("noncanonical tree node")
            r = height + 1 - node.bit_length()
            def grade(j):
                return BYTES[i][j] if graded else width(i,j)
            if query[-5] != tag + 32 - (32 if node == 1 else grade(r)):
                raise ValueError("wrong grade in trace")
            if leaf:
                leaves += 1
            else:
                if max(live, default=0) // 2 != node:
                    raise ValueError("wrong parent order")
                w = grade(r-1)
                for side in range(2):
                    child = query[32*side:32*(side+1)]
                    kept = child[:24] + child[56-w:]
                    if any(child[24:56-w]):
                        raise ValueError("nonzero discarded bytes")
                    digest = live.pop(node*2+side, None)
                    if digest is None:
                        stream.extend(kept)
                        widths.append(r-1)
                    elif digest[:24]+digest[56-w:] != kept:
                        raise ValueError("wrong child in trace")
            if live.setdefault(node,answer) != answer:
                raise ValueError("inconsistent duplicate")
        if leaves != draws or set(live) != {1}:
            raise ValueError("incomplete trace")
        print(f"L{i} siblings={len(widths)} conservative={sum(width(i,r) for r in widths)}"
              f" graded={sum(BYTES[i][r] for r in widths)}", end="")
        for bank in (1841,1583,1600):
            row = schedule(bank)[i]
            print(f" bits{bank}={(sum(row[r] for r in widths)+7)//8}", end="")
        print()
    # Recovery replaces nine FE2 words by a 32-byte tag. Only the last
    # nonce slot is beyond that splice. The final 600 path bytes occupy
    # nonce slots and unused L0 row suffixes, in that order.
    offsets = (32,184,352,552,768,1000,1104,1208,5056,5224,5424,5640,
               5872,5976,6080,9160,9328,9528,9744,9976,11600-112)
    spill = bytearray()
    for off in offsets:
        spill.extend(proof.pi[5800+off:5808+off])
    for j in range(15):
        pos = 5800+1440+256*j
        used = min(32,max(0,48-32*j))
        spill.extend(proof.pi[pos+used:pos+32])
    if len(spill) != 600 or proof.pi[19456:] + spill != stream:
        raise ValueError("serialized path suffix differs")
    print(f"matched {len(stream)} sibling bytes in {len(proof.pi)} bytes")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("signed_file", type=Path)
    parser.add_argument("--graded", action="store_true")
    args = parser.parse_args()
    audit(args.signed_file.read_bytes(), args.graded)

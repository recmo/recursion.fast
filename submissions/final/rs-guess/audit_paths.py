"""Reconstruct selected siblings directly from a signed 15/12/9 trace.

This is a serialization cross-check. The compiled badge checks acceptance.
"""
import argparse
from pathlib import Path
import sys

from grades import LAYOUT, BYTES, schedule
from joint import width

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'harness'))
from rfh.signed import Signed, parse


def fixture(directory):
    proof = Signed((directory / 'terminal.bin').read_bytes())
    raw = (directory / 'terminal.trace').read_bytes()
    off = 0
    while off < len(raw):
        n = int.from_bytes(raw[off:off+8], 'little')
        off += 8
        if n+32 > len(raw)-off:
            raise ValueError("truncated trace")
        proof.trace.append((raw[off:off+n],raw[off+n:off+n+32]))
        off += n+32
    return proof


def audit(proof, graded, shared=False, bits=None, internal=False):
    base = 3768 if internal else 4456 if shared else 5800
    if proof is None:
        raise ValueError("invalid signed file")
    stream = bytearray()
    padding = []
    for i, (n, draws, _, _) in enumerate(LAYOUT):
        height = (n-1).bit_length()
        live = {}
        widths = []
        leaves = 0
        packed = length = 0
        grades = schedule(bits)[i] if bits else None
        for query, answer in proof.trace:
            if len(query) not in (69, (229,261,261)[i]):
                continue
            index = int.from_bytes(query[-4:], 'little')
            if index >> 29 != i:
                continue
            node = index % (1 << 29)
            leaf = len(query) != 69
            tag = 224 if leaf else 240
            if bits:
                tag = 160 if leaf else 128
            if not tag <= query[-5] <= tag+(27 if bits else 3):
                continue
            if not (1 <= node < 2*n and (node >= n) == leaf):
                raise ValueError("noncanonical tree node")
            r = height + 1 - node.bit_length()
            def grade(j):
                if grades:
                    return grades[j]
                return 8*(BYTES[i][j] if graded else width(i,j))
            if query[-5] != tag + (256 - (256 if node == 1 else grade(r))) // (1 if bits else 8):
                raise ValueError("wrong grade in trace")
            if leaf:
                leaves += 1
            else:
                if max(live, default=0) // 2 != node:
                    raise ValueError("wrong parent order")
                w = grade(r-1)
                for side in range(2):
                    child = query[32*side:32*(side+1)]
                    drop = 256-w
                    mask = ((1 << drop)-1) << 192
                    value = int.from_bytes(child, 'little')
                    if value & mask:
                        raise ValueError("nonzero discarded bits")
                    digest = live.pop(node*2+side, None)
                    if digest is None:
                        kept = (value & ((1 << 192)-1)) | ((value >> (192+drop)) << 192)
                        packed |= kept << length
                        length += w
                        widths.append(r-1)
                    elif int.from_bytes(digest, 'little') & ~mask != value:
                        raise ValueError("wrong child in trace")
            if live.setdefault(node,answer) != answer:
                raise ValueError("inconsistent duplicate")
        if leaves != draws or set(live) != {1}:
            raise ValueError("incomplete trace")
        stream.extend(packed.to_bytes((length+7)//8, 'little'))
        if length % 8:
            padding.append(len(stream)-1)
        print(f"L{i} pad={-length%8} siblings={len(widths)} conservative={sum(width(i,r) for r in widths)}"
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
    spill = []
    for off in offsets:
        spill.extend(range(base+off, base+8+off))
    for j in range(15):
        pos = base+1440+256*j
        used = min(32,max(0,48-32*j))
        spill.extend(range(pos+used, pos+32))
    if len(proof.pi) < base + 13656:
        raise ValueError("truncated path header")
    positions = [*range(base+13656, len(proof.pi)), *spill]
    if len(spill) != 600 or bytes(proof.pi[j] for j in positions) != stream:
        raise ValueError("serialized path suffix differs")
    print(f"matched {len(stream)} sibling bytes in {len(proof.pi)} bytes")
    if bits:
        # Physical byte indices whose top bit is unused, including spilled bytes.
        print("padding offsets", *(positions[j] for j in padding))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("signed_file", type=Path)
    parser.add_argument("--graded", action="store_true")
    parser.add_argument("--shared", action="store_true")
    parser.add_argument("--internal", action="store_true", help="single-digest terminal proof")
    parser.add_argument("--bits", type=int, choices=(1841,1583,1600))
    args = parser.parse_args()
    path = args.signed_file
    proof = fixture(path) if path.is_dir() else parse(path.read_bytes())
    audit(proof, args.graded, args.shared, args.bits, args.internal)

"""Offline screen for a 20-bit terminal stack. No changes to the protocol."""
from collections import Counter, defaultdict
from math import ceil
from pathlib import Path
from struct import unpack_from, iter_unpack
import sys


def trace(packet):
    def word(i):
        return unpack_from('<Q', packet, i)[0]
    proof = word(0)
    assert packet[8:16] == b'SUniWH02' and proof == 166408
    offset = 8 + proof
    n = word(offset)
    offset += 8
    lengths = []
    for _ in range(n):
        size = word(offset)
        lengths.append(size)
        offset += size + 40
    assert len(packet) - offset == 4776 and n == 1585
    assert lengths[73:721] == ([792] + [72]*14 + [88]*12)*24
    assert lengths[1158:1401] == ([1552] + [128]*8)*27
    assert lengths[-169:-9] == ([512] + [128]*7)*20
    size = sum(lengths) + n*40
    assert size == 278999
    tree = sum(lengths[73:721]) + 648*40
    first = 27*(1552+40+8*168)
    second = 20*(512+40+7*168)
    print('tree, opening 0, opening 1, rest', tree, first, second, size-tree-first-second)
    # All lengths are fixed by the schedule. Before the first opening,
    # every query after the first starts with the previous answer.
    original = b'T' + packet[16+proof:offset]
    pos = 1
    packed = bytearray(b'T')
    for i, length in enumerate(lengths):
        pos += 8
        omit = 32 if 1 <= i < 1158 else 0
        packed.extend(original[pos+omit:pos+length+32])
        pos += length+32
    restored = bytearray(packed[:1])
    pos = 1
    for i, length in enumerate(lengths):
        prefix = restored[-32:] if 1 <= i < 1158 else b''
        count = length+32-len(prefix)
        restored.extend(length.to_bytes(8, 'little') + prefix + packed[pos:pos+count])
        pos += count
    assert restored == original and pos == len(packed) == 229296
    print('trace words, before and after', len(original)//8, len(packed)//8)
    return size, len(packed)//8 + 597


def pages(states, size, typed):
    rows = 449 + (size+1)//136 + 1
    state = ceil(states*25*128*ceil(rows/128)/4096)
    storage = ceil((4776 + size + 1)/32768)
    return state + storage + 5 + ceil(typed/4096)


def measure(path):
    # Reduced matrix with the original logical column IDs, before tile placement.
    data = path.read_bytes()
    assert len(data) == 1988475*24
    counts = Counter()
    flags = bytearray(1 << 20)
    for k, a, b in iter_unpack('<QQQ', data):
        flags[(k >> 2) % (1 << 20)] |= 1 << (k & 3)
        counts[k >> 22] += 1
    rows = defaultdict(list)
    for k, a, b in iter_unpack('<QQQ', data):
        x = (k >> 2) % (1 << 20)
        if flags[x] == 4:
            rows[x].append((k >> 22, a, b))
    def private(y):
        return y < 17*16384 or 48*16384 <= y < 53*16384
    assert sum(map(private, counts)) == 245799
    equations = []
    for row in rows.values():
        for limb in (1, 2):
            s = [(e[0], e[limb]) for e in row if e[limb]]
            if s:
                equations.append(s)
    for length in (3, 5, 10, 65):
        for weighted in (False, True):
            candidates = []
            for s in equations:
                if len(s) > length or (not weighted and any(c != 1 for _, c in s)):
                    continue
                for y, c in s:
                    if private(y):
                        candidates.append(((len(s)-2)*counts[y], len(s), counts[y], y, [z for z,_ in s if z != y]))
            protect, omit = set(), set()
            extra = 0
            for cost, _, refs, y, rhs in sorted(candidates):
                if y in protect or y in omit or not omit.isdisjoint(rhs):
                    continue
                omit.add(y)
                protect.update(rhs)
                extra += cost
            print('independent',length,'weighted',weighted,'pivots',len(omit),'typed pages',ceil((245799-len(omit))/4096),'raw expansion',extra)
            if length == 5 and not weighted:
                assert len(omit) == 16470
                chosen = 245799 - len(omit)
    return chosen


if __name__ == '__main__':
    size, stored = trace(Path(sys.argv[1]).read_bytes())
    for states in (6, 4, 3):
        print('states',states,'pages',pages(states,size,246196))
    typed = measure(Path(sys.argv[2]))
    # Only the first six lanes of each 43-byte WOTS input vary. Keep
    # every key block and nine lanes per path/statement input.
    windows = 399*6 + 32*17 + 18*9
    for states, stride in ((6,2560), (4,2560), (4,2528), (4,2512)):
        used = stride*25*states + typed + windows + 8192 + stored
        print('states', states, 'stride', stride, 'words', used, 'pages', ceil(used/4096), 'free', (160 if states == 6 else 128)*4096-used)
    for states in (6,4):
        for cells,overhead in ((246196,5),(typed,3)):
            limit = max(n for n in range(size+1) if pages(states,n,cells)-5+overhead <= 128)
            print('states',states,'typed',cells,'full trace limit',limit,'cut',size-limit)

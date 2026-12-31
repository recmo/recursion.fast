"""Audit the recovered wire schedules against signed traces without a service key."""
import json
from pathlib import Path


def le(data):
    return int.from_bytes(data, "little")


def read(name):
    data = Path(f"stream/{name}.bin").read_bytes()
    end = 8 + le(data[:8])
    proof = data[8:end]
    count = le(data[end:end+8])
    pos = end + 8
    trace = []
    for _ in range(count):
        size = le(data[pos:pos+8])
        pos += 8
        trace.append((data[pos:pos+size], data[pos+size:pos+size+32]))
        pos += size + 32
    assert pos + 597*8 == len(data) and count <= 16384
    return proof, trace


def audit(name, bits, thresholds, levels, child):
    proof, trace = read(name)
    q = levels[0][1]
    wire = le(proof[-59:])
    at = 0
    for level, (base, count) in enumerate([(1151,7), (1451,4)]):
        x = (wire >> (236*level)) % (1 << 236)
        digest = (x % (1 << 172) + ((x >> 172) << 192)).to_bytes(32, "little")
        assert child[base][1] == digest
        for j in range(1, count):
            query, answer = trace[at]
            assert query == digest and trace[at] == child[base+j]
            digest = answer
            at += 1
    assert at == 9
    seed = trace[9][1] + f"WHIR-P76-R{q}".encode() + proof_header() + proof[-59:]
    assert len(seed) == 159
    assert trace[10][0] == seed + b"\0" + trace[5][1] + trace[8][1]

    def chain(index=None):
        nonlocal at, state
        query, state_next = trace[at]
        assert query.startswith(state)
        if index is not None:
            assert le(state_next[16:24]) < thresholds[index]
            assert le(query[-8:]) < 1 << bits[index]
            paid.append(index)
        state = state_next
        at += 1
        return state

    paid = []
    state = trace[10][1]
    at = 11
    chain(0)
    # Skip the shared reductions and their initial seed answers, checked by the reader.
    at = 9 + 157
    state = trace[at-1][1]
    chain(1)
    paths = []
    for i, (n, draws, _, ticket, *grades) in enumerate(levels):
        for j in range(4):
            chain([2,9,16][i] + j)
            chain()
            if j < 3 and not (i == 0 and j == 2):
                for _ in range(4-j):
                    chain()
        if i < 2:
            chain([6,13][i])
            for _ in range(29):
                chain()
        chain()
        k = [7,14,20][i]
        assert ticket == thresholds[k]
        answer = chain(k)
        positions = []
        while True:
            sample = answer[:16] + answer[24:] if not positions else answer
            positions.extend((le(sample[j:j+5])*n) >> 40 for j in range(0,len(sample)-4,5))
            if len(positions) >= draws:
                break
            answer = chain()
        full = 1 << len(grades)
        deep = 2*n - full
        live = set()
        for p in positions[:draws]:
            node = full+p if p < deep else n+p-deep
            live.add(node)
            assert trace[at][0] == b"BEEPv1D" + bytes([i]) + (p//4).to_bytes(8, "little")
            leaf = trace[at+1][0]
            assert len(leaf) == (229 if i == 0 else 261)
            if i == 0:
                assert leaf[192:224] == bytes(32)
            assert le(leaf[-4:]) == (i << 29) + node
            at += 2
        total = 0
        while live != {1}:
            node = max(live)
            live.remove(node)
            if node ^ 1 in live:
                live.remove(node ^ 1)
            else:
                total += grades[len(grades)+1-node.bit_length()]
            parent = node // 2
            live.add(parent)
            pair = trace[at][0]
            assert len(pair) == 69 and le(pair[-4:]) == (i << 29) + parent
            at += 1
        paths.append((total+7)//8)
        if i < 2:
            chain([8,15][i])
    assert paid == list(range(21)) and at == len(trace)
    assert at <= 289 + sum(row[1]*(len(row)-2) for row in levels)
    print(name, "proof", len(proof), "paths", paths, "other", len(proof)-sum(paths),
          "calls", at, "checked all 21 nonce thresholds and 11 child digests")


def proof_header():
    # Bind the uncompressed 24-byte prefix followed by the statement.
    statement = Path("stream/statements").read_bytes()[-32:]
    return b"Slvm6\0\0\x03" + (1).to_bytes(8, "little") + (1 << 17).to_bytes(8, "little") + statement


if __name__ == "__main__":
    params = [json.loads(line) for line in Path("params").read_text().splitlines()]
    _, child = read("child")
    audit("trial14", params[0], params[1], params[2:5], child)
    audit("trial15", params[0], params[5], params[6:9], child)

"""Decode the packed front independently and compare with the ordered trace."""
import ast
from pathlib import Path
import sys


def decode(src, packed, halving=False):
    slots = ast.literal_eval("[" + src.read_text().split("= &[")[1].split("];")[0] + "]")
    s = slots[:slots.index((3, 6))]
    # tau, zerocheck, A/B/C, wiring, plane, conjugate batch
    s += [(3, 6)] * 20 + [(0, 4), (3, 7)] * 20 + [(0, 6), (3, 7)]
    s += [(0, 4), (3, 7)] * 21 + [(0, 2), (3, 7)]
    s += ([(0, 2), (3, 7)] * 5 if halving else [(0, 62)]) + [(3, 20)]
    data, bits, size = (5672, 1024, 5800) if halving else (6088, 989, 6208)
    assert len(packed) == size and (packed[0], packed[7]) == (83, 3)
    nonces = int.from_bytes(packed[1:7] + packed[data:], "little")
    assert nonces.bit_length() <= bits
    logical = bytearray(b"Slvm6\0\0\x03" + (1).to_bytes(8, "little") + (1 << 17).to_bytes(8, "little"))
    at = 8
    for op, n in s:
        if op == 0:
            logical.extend(packed[at:at + 8*n])
            at += 8*n
        else:
            logical.extend((nonces % (1 << n)).to_bytes(8, "little"))
            nonces >>= n
    assert at == data and nonces == 0 and len(logical) == (6848 if halving else 7224)
    return logical


def check_trace(src, out):
    pi = (out / "terminal.bin").read_bytes()
    trace = (out / "terminal.trace").read_bytes()
    # The first batch query contains one field element and its nonce.
    cursor = 0
    for _ in range(197):
        cursor += 40 + int.from_bytes(trace[cursor:cursor+8], "little")
        assert cursor <= len(trace)
    halving = int.from_bytes(trace[cursor:cursor+8], "little") == 56
    front, count = (5800, 203) if halving else (6208, 211)
    logical = decode(src, pi[:front], halving)
    off = 0
    body = bytearray()
    for i in range(count):
        n = int.from_bytes(trace[off:off+8], "little")
        assert off + n + 40 <= len(trace)
        query = trace[off+8:off+8+n]
        if i == 0:
            assert query == b"lvm6/1\0"
        else:
            assert query[:32] == trace[off-32:off]
            if i == 1:
                assert query[32:] == logical[:840]
            else:
                body.extend(query[32:])
        if halving and i >= 197:
            assert n == (56 if i < 202 else 40)
            lane = int.from_bytes(trace[off+24+n:off+32+n], "little")
            assert lane < (1 << 63 if i < 202 else 1350901668993603)
        off += n + 40
    assert body == pi[front:front+136] + logical[840:]
    print(f"Logical front and 136-byte seed match the first {count} verifier queries")


if __name__ == "__main__":
    src, out = map(Path, sys.argv[1:3])
    if sys.argv[3:]:
        assert sys.argv[3:] == ["--trace"]
        check_trace(src, out)
    else:
        packed = (out / "front.bin").read_bytes()
        assert packed[6205] & 16  # The fixture exercises the final nonce's high bit.
        assert decode(src, packed) == (out / "front.bin.raw").read_bytes()
        print("Front matches 7224 logical bytes, 6208 packed bytes and 989 nonce bits")

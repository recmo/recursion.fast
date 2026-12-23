"""Decode the packed front independently and compare with the ordered trace."""
import ast
from pathlib import Path
import sys


def decode(src, packed):
    slots = ast.literal_eval("[" + src.read_text().split("= &[")[1].split("];")[0] + "]")
    s = slots[:slots.index((3, 6))]
    # tau, zerocheck, A/B/C, wiring, plane, conjugate batch
    s += [(3, 6)] * 20 + [(0, 4), (3, 7)] * 20 + [(0, 6), (3, 7)]
    s += [(0, 4), (3, 7)] * 21 + [(0, 2), (3, 7), (0, 62), (3, 20)]
    assert len(packed) == 6208 and (packed[0], packed[7]) == (83, 3)
    nonces = int.from_bytes(packed[1:7] + packed[6088:], "little")
    assert nonces.bit_length() <= 989
    logical = bytearray(b"Slvm6\0\0\x03" + (1).to_bytes(8, "little") + (1 << 17).to_bytes(8, "little"))
    at = 8
    for op, n in s:
        if op == 0:
            logical.extend(packed[at:at + 8*n])
            at += 8*n
        else:
            logical.extend((nonces % (1 << n)).to_bytes(8, "little"))
            nonces >>= n
    assert at == 6088 and nonces == 0 and len(logical) == 7224
    return logical


def check_trace(src, out):
    pi = (out / "terminal.bin").read_bytes()
    trace = (out / "terminal.trace").read_bytes()
    logical = decode(src, pi[:6208])
    off = 0
    body = bytearray()
    for i in range(211):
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
        off += n + 40
    assert body == pi[6208:6344] + logical[840:]
    print("Logical front and 136-byte seed match the first 211 verifier queries")


if __name__ == "__main__":
    src, out = map(Path, sys.argv[1:3])
    if len(sys.argv) == 4:
        assert sys.argv[3] == "--trace"
        check_trace(src, out)
    else:
        packed = (out / "front.bin").read_bytes()
        assert packed[6205] & 16  # The fixture exercises the final nonce's high bit.
        assert decode(src, packed) == (out / "front.bin.raw").read_bytes()
        print("Front matches 7224 logical bytes, 6208 packed bytes and 989 nonce bits")

"""Audit sparse draw tickets, positions and path charges after secure replay."""
import argparse
import json
from pathlib import Path
import re
import sys
import windows as w

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from audit_stream import audit, signed


def check(proof, logs, first, nine=False, chunks=None, eleven=False, tight=False, width=False, fast=None):
    layout, counts, tickets, fixed = w.NONCES, w.QUERIES, w.TICKETS, w.FIXED
    domains = w.model.BASE
    if fast == 11:
        from eleven_wire import NEW as layout
        from revive import SCHEDULE, NEW
        domains = tuple(row[0] for row in SCHEDULE)
        counts = tuple(row[-1] for row in SCHEDULE)
        tickets = NEW
        fixed = 20728 - 1208
    elif fast:
        if fast == 12:
            from fallback12 import SCHEDULE, NEW
            fast = 17
        else:
            from fast_schedule import SCHEDULE, NEW
        from fast_schedule18 import MOVED, OLD, prices
        domains = tuple(row[0] for row in SCHEDULE)
        counts = fast, 12, 9
        layout = MOVED if fast == 18 else OLD
        tickets = prices(False) if fast == 18 else NEW
        fixed = (21240 if fast == 18 else 20984) - 1208
    elif eleven or tight or width:
        from eleven_wire import NEW as layout
        if width:
            from width_l0 import SCHEDULE, NEW
        elif tight:
            from tight_l0 import SCHEDULE, NEW
        else:
            from eleven_domain import SCHEDULE, NEW
        domains = tuple(row[0] for row in SCHEDULE)
        counts = tuple(row[-1] for row in SCHEDULE)
        tickets = NEW
        fixed -= w.model.WIDTH[1] + w.model.WIDTH[2]
    elif nine:
        from nine import nonce_layout, SCHEDULE, NEW
        _, layout = nonce_layout()
        counts = tuple(row[-1] for row in SCHEDULE)
        tickets = NEW
        fixed -= w.model.WIDTH[-1]
    packed = int.from_bytes(proof.pi[w.TABLE:w.TABLE + 48], "little")
    nonces = []
    for j, (_, bits) in enumerate(layout):
        if j in w.DRAW_SLOTS:
            nonces.append(packed % (1 << bits))
        packed >>= bits
    paths = []
    work = []
    left = chunks
    trace = proof.trace
    for i, (n, count, ticket, nonce) in enumerate(zip(domains, counts, tickets, nonces, strict=True)):
        extra = (count - 4 + 5) // 6
        candidates = [k for k, (q, h) in enumerate(trace)
                      if len(q) == 40 and q[32:] == nonce.to_bytes(8, "little")
                      and int.from_bytes(h[16:24], "little") < ticket
                      and [len(x) for x, _ in trace[k+1:k+extra+3]] == [32]*extra + [16, 261]]
        if len(candidates) != 1:
            raise ValueError(f"ambiguous or missing L{i} ticket")
        k, = candidates
        draws = []
        for j in range(extra + 1):
            q, h = trace[k+j]
            if j and q != trace[k+j-1][1]:
                raise ValueError("broken draw expansion")
            data = h if j else h[:16] + h[24:]
            draws.extend(int.from_bytes(data[t:t+5], "little") * n >> 40
                         for t in range(0, len(data)-4, 5))
        draws = draws[:count]
        nodes = [int.from_bytes(q[-4:], "little") % (1 << 29) for q, _ in trace
                 if len(q) == 261 and q[-5] in (0xE2, 0xE3)
                 and int.from_bytes(q[-4:], "little") >> 29 == i]
        full = 1 << (n-1).bit_length()
        if nodes != [p+full if p < 2*n-full else p+full-n for p in draws]:
            raise ValueError(f"L{i} opening positions differ")
        path_size, heap = w.model.path_functions(i, n)
        size = path_size(draws)
        if heap(draws) != size:
            raise ValueError("path models disagree")
        charged = set()
        for log in logs:
            if fast:
                matches = re.findall(rf"^L{i} first nonce (\d+), (\d+) queries, (\d+) sibling bytes$", log, re.M)
                if len(matches) != 1:
                    raise ValueError(f"L{i} missing first-hit statistics")
                selected, asked, siblings = map(int, matches[0])
                if selected != nonce or asked <= nonce or siblings != size:
                    raise ValueError(f"L{i} first-hit audit mismatch")
                # SIMD workers and service windows may ask different numbers
                # of queries beyond the same deterministic minimum.
                charged.add(nonce + 1)
                continue
            matches = re.findall(rf"^L{i} search (\d+) trials, (\d+) sibling bytes$", log, re.M)
            if len(matches) != 1 or int(matches[0][1]) != size:
                raise ValueError(f"L{i} path charge differs")
            trials = int(matches[0][0])
            charged.add(trials)
            if trials <= nonce or (first and trials != (nonce // w.BATCH + 1)*w.BATCH):
                raise ValueError(f"L{i} trial count differs")
        if len(charged) != 1:
            raise ValueError(f"L{i} timed and secure work differ")
        trials, = charged
        if chunks is not None:
            chunk = 128*w.BATCH
            if trials > left*chunk:
                if nonce < left*chunk or trials != (nonce//w.BATCH+1)*w.BATCH:
                    raise ValueError(f"L{i} fallback batch mismatch")
                left = 0
            else:
                if trials % chunk:
                    raise ValueError(f"L{i} partial chunk")
                left -= trials//chunk
        work.append(trials)
        paths.append(size)
    if left:
        raise ValueError("unspent adaptive budget")
    if len(paths) != 3 or fixed + sum(paths) != len(proof.pi):
        raise ValueError("sparse wire size differs")
    return dict(nonces=nonces, trials=work, paths=paths, fixed=fixed, total=len(proof.pi))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    policy = parser.add_mutually_exclusive_group()
    policy.add_argument("--chunks", type=int, choices=range(512), metavar="N",
                        help="check the shared adaptive budget and fallback")
    policy.add_argument("--first", action="store_true", help="check the stopping batch at each layer")
    profile = parser.add_mutually_exclusive_group()
    profile.add_argument("--eleven", action="store_true", help="audit the 17/11/9 opening")
    profile.add_argument("--nine", action="store_true", help="audit the 17/12/9 opening")
    profile.add_argument("--tight", action="store_true", help="audit 17/11/9 with the 132000-agreement bound")
    profile.add_argument("--width", action="store_true")
    profile.add_argument("--fast", type=int, choices=(11, 12, 17, 18))
    args = parser.parse_args()
    if args.fast and args.chunks is not None:
        parser.error("fast profiles use the first eligible nonce")
    d = args.stream
    n = audit(d, d.with_suffix(".log"), "terminal")["steps"]
    proof = signed.parse((d / f"proof-{n}.bin").read_bytes())
    print(json.dumps(check(proof, [(d / f"{m}-{n}.log").read_text()
                                  for m in ("timed", "secure")], args.first, args.nine, args.chunks, args.eleven, args.tight, args.width, args.fast)))

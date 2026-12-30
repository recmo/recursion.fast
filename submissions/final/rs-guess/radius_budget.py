"""Compare proven 14/11/9 inputs with conditional 13/10/8 draw targets."""

import numpy as np

import grades
import joint
import stopping as selector
from radius_move import commitment_permutations
from radius_tail import BUDGET, S, tail, ticket, unfinished

CASES = (
    (13369344, 24838, 45000, 77),
    (5242880, 1556, 3180, 77),
    (2621440, 101, 230, 76),
)


TRADEOFFS = (
    ((0, 0, 0), (77, 77, 76)),
    ((0, 0, 1), (77, 77, 116)),
    ((1, 0, 0), (112, 83, 81)),
    ((1, 1, 0), (112, 115, 81)),
    ((1, 0, 1), (112, 83, 116)),
    ((0, 0, 2), (77, 77, 156)),
    ((1, 1, 1), (106, 110, 110)),
)


def screen(
    extras=(0, 0, 0),
    caps=(77, 77, 76),
    *,
    regroup=False,
    proven=False,
    seeds=(571019, 820173),
):
    windows = 14
    bonus = 2000
    samples = 200000
    draws = (14, 11, 9) if proven else (13, 10, 8)
    shift = caps == (95, 122, 76)
    if proven:
        assert regroup and (extras, caps) in (
            ((1, 0, 1), (95, 77, 134)),
            ((1, 1, 0), (95, 122, 76)),
            ((1, 0, 2), (95, 77, 176)),
            ((1, 1, 1), (95, 107, 134)),
        )
    print("draws", draws, "proven inputs" if proven else "conditional inputs")
    assert tuple(k for _, k, _, _ in CASES) == joint.K
    layers = []
    for i, ((n, k, m, base), q, extra, b) in enumerate(
        zip(CASES, draws, extras, caps, strict=True)
    ):
        if shift:
            n = (102, 41, 19)[i] << 17
            m = (66160, 5535, 510)[i]
        elif proven:
            m = (66160, 5450 if extras[1] else 5600, 489 if extras[2] == 2 else 497)[i]
        assert extra >= 0
        assert b >= base
        assert 2 * (b + 20) + 256 <= 112 * (6 + extra)
        seed, cuts = joint.probes(k, b, extra)
        assert joint.reserve(k, b, seed, cuts, extra) <= 1
        layers.append(joint.Layer(n, q, m, b, 0, seed, cuts))
    layers = tuple(layers)
    print("probe plans", [(l.seed, l.cuts) for l in layers])
    print(
        "extra",
        extras,
        "list bits",
        tuple(l.bits for l in layers),
        "bonus",
        bonus,
        flush=True,
    )
    assert all(l.n <= 1 << 24 and l.n % (1 << 17) == 0 for l in layers)
    cost = commitment_permutations(layers)
    assert cost == 71565309 and cost < 71827453
    selector.LAYERS = layers
    selector.TS = joint.wire_thresholds(layers, extras)
    grades.LAYOUT = tuple((l.n, l.draws, l.agreement + 20, ticket(l)) for l in layers)
    schedule = tuple(tuple(max(w, 229) for w in row) for row in grades.schedule(1600))
    for j, l, row in zip(selector.TICKETS, layers, schedule, strict=True):
        selector.TS[j] = ticket(l)
        assert ((33 << 51) * ticket(l) + 4440) << 139 <= 295 << min(row)
    print("tickets", [ticket(l) for l in layers], "bits", list(map(min, schedule)))
    swaps = ((1, 16), (8, 17)) if regroup else ()
    bits = joint.allocate(selector.TS, swaps=swaps)
    if proven and not shift:
        # Keep 25 bits on the last ticket after reserving optional windows.
        if extras[2] == 2:
            bits[18] -= 1
            bits[20] += 1
        assert bits[20] == 24
        bits[19] -= 1
        bits[20] += 1
    first = set(range(13)) - {4} | {14}
    if regroup:
        first = first - {1, 8} | {16, 17}
    assert sum(bits) == 384 and sum(bits[j] for j in first) == 256
    attempts = [
        (1 << b) - (windows * selector.WINDOW if i in selector.TICKETS else 0)
        for i, b in enumerate(bits)
    ]
    assert min(attempts) > 0, "mandatory search has no nonce space"
    exhaustion = sum(
        unfinished([t], a, True) for t, a in zip(selector.TS, attempts, strict=True)
    )
    assert exhaustion << 40 < S
    print("nonce allocation", bits, "exhaustion", exhaustion / S)
    print(
        "mandatory mean",
        sum(joint.U / t for t in selector.TS),
        "tail",
        tail(selector.TS) / S,
    )
    fixed = (
        8232
        + 80 * sum(extras)
        + sum(a * b for a, b in zip(draws, joint.ROWS, strict=True))
    )
    opts = {"grades": schedule, "fixed_saving": selector.FIXED - fixed}
    policy = selector.train(100000, 401, windows, 5, 32768, bonus, **opts)
    for seed in seeds:
        _, size, _, work = selector.evaluate(policy, samples, seed, **opts)
        print(
            seed,
            "bytes",
            size.mean(),
            "p99",
            np.quantile(size, 0.99),
            "under",
            np.mean(size < 32768),
            "trials",
            work.mean(),
            "p99",
            np.quantile(work, 0.99),
            "over budget",
            np.mean(work > 28300000),
            flush=True,
        )


def transfer_screen(last=(510, 116), *, middle=False, last_extra=1):
    """Mandatory searches for the unrestricted bounds in RadiusTransfer.md."""
    extras = (1, int(middle), last_extra)
    marks = (66160, 5450 if middle else 5600, last[0])
    caps = (95, 107 if middle else 77, last[1])
    for draws in ((13, 10, 8), (14, 11, 9)):
        layers = []
        for (n, k, _, _), q, m, b, e in zip(
            CASES, draws, marks, caps, extras, strict=True
        ):
            seed, cuts = joint.probes(k, b, e)
            assert joint.reserve(k, b, seed, cuts, e) <= 1
            assert 2 * (b + 20) + 256 <= 112 * (6 + e)
            layers.append(joint.Layer(n, q, m, b, 0, seed, cuts))
        ts = joint.wire_thresholds(layers, extras)
        for j, layer in zip(selector.TICKETS, layers, strict=True):
            ts[j] = ticket(layer)
        print(draws, "tickets", [ticket(layer) for layer in layers])
        print("mandatory mean", sum(joint.U / t for t in ts), "tail", tail(ts) / S)

        if last_extra == 2 and draws[-1] == 8:
            # Give the last ticket all trials, even those owed to other groups.
            assert 10000 * BUDGET * ticket(layers[-1]) < 381 * joint.U
            risks = [
                unfinished([ticket(layers[-1]._replace(agreement=m))], BUDGET, upper)
                for m, upper in ((259, True), (260, False))
            ]
            assert 100 * risks[0] <= S < 100 * risks[1]
            print("L2 alone, tails at 259 and 260 marks", *(r / S for r in risks))

        if middle and draws == (14, 11, 9):
            # One fewer draw in isolation. Keep all other tickets fixed.
            for i, marks_at_limit in enumerate((47890, 3425, 255)):
                layer = layers[i]._replace(draws=draws[i] - 1)
                trial = list(layers)
                trial[i] = layer
                thresholds = joint.wire_thresholds(trial, extras)
                for j, candidate in zip(selector.TICKETS, trial, strict=True):
                    thresholds[j] = ticket(candidate)
                risks = []
                for m in (marks_at_limit, marks_at_limit + 1):
                    t = ticket(layer._replace(agreement=m))
                    assert 0 < t <= joint.U
                    thresholds[selector.TICKETS[i]] = t
                    risks.append(tail(thresholds))
                assert 100 * risks[0] <= S < 100 * risks[1]
                print("layer", i, "last passing marks", marks_at_limit,
                      "tails", *(risk / S for risk in risks))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument(
        "--beep", action="store_true", help="compare extra initial affine samples"
    )
    actions.add_argument(
        "--transfer",
        action="store_true",
        help="screen the ordinary bounds after random restriction",
    )
    actions.add_argument(
        "--seven",
        action="store_true",
        help="compare the 500-mark bound with conditional draw targets",
    )
    actions.add_argument(
        "--shorten",
        action="store_true",
        help="price the shortened L2 bound and conditional draw targets",
    )
    actions.add_argument(
        "--middle", action="store_true", help="price the 5,450-mark L1 certificate"
    )
    actions.add_argument("--eight", action="store_true", help="price eight common L2 marks")
    actions.add_argument("--shift", action="store_true", help="move a block from L2 to L1")
    args = parser.parse_args()
    if args.transfer:
        transfer_screen()
    elif args.seven:
        transfer_screen((500, 136))
        screen((1, 0, 1), (95, 77, 136), regroup=True, seeds=(917243, 648137))
    elif args.shorten:
        transfer_screen((497, 134))
        screen(
            (1, 0, 1), (95, 77, 134), regroup=True, proven=True, seeds=(917243, 648137)
        )
        screen((1, 0, 1), (95, 77, 134), regroup=True, seeds=(917243, 648137))
    elif args.shift:
        screen((1, 1, 0), (95, 122, 76), regroup=True, proven=True, seeds=(917243, 648137))
    elif args.eight:
        transfer_screen((489, 176), last_extra=2)
        screen((1, 0, 2), (95, 77, 176), regroup=True, proven=True, seeds=(917243, 648137))
    elif args.middle:
        transfer_screen((497, 134), middle=True)
        screen(
            (1, 1, 1), (95, 107, 134), regroup=True, proven=True, seeds=(917243, 648137)
        )
    elif args.beep:
        for extra, bits in TRADEOFFS:
            screen(extra, bits, seeds=(917243, 648137))
    else:
        screen()

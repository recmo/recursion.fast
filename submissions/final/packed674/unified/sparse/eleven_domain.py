"""Numerical pass for 17/11/9. Apply after the wire pass to a copied stage.

Keep the original degrees, powers, precision, trial parameters, mixture
weights, cells and list-bit caps. Change domain sizes and retained list
lengths, then reprice all trial fees using exact integer arithmetic.
"""
from pathlib import Path
import argparse
import os
import re

from schedule_screen import DEN, K, POWER, bands, ceildiv, model, static_bounds, ticket, trial_logs

NEW = (77010469981, 21571740559, 165199107254)
SCHEDULE = ((8388608, 139937, 678, 17), (8388608, 16903, 69, 11), (3145728, 1238, 41, 9))
NONCE_WIDTHS = {7416: 35, 12800: 37, 18560: 34}
RETAINED = (17, 21, 24)
OLD = (77010469981, 200535640034, 37817565423)


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f'expected one {old!r}, got {text.count(old)}')
    return text.replace(old, new)


def thresholds(text):
    for old, new in zip(OLD, NEW, strict=True):
        text = once(text, str(old), str(new))
    return text


def reprice(text, i):
    n, m, _, _ = SCHEDULE[i]
    degree, retained = K[i]-1, 1 << RETAINED[i]
    rows, _, loss = bands(text, i)
    fit, _ = model(i, rows, POWER[i])
    if not fit(n, m, retained):
        raise ValueError(f'list or mixture check failed for layer {i}')
    logs = trial_logs(text, i)

    def price(match):
        name, _, size, weight, a, beta, v, _ = match[1].split(',')
        t = int(size)
        x, y, z, lx, lu = logs[name]
        if (x, y, z) != (int(a), int(beta), int(v)):
            raise ValueError(f'wrong trial coefficients for {name}')
        k = max(x, z, 3*x+y-z)
        fee = ceildiv(k*(t*loss*(degree+1)*retained + m*(t*(t-1)//2)*1000), 1000*retained)
        cost = -lu*n-lx*(t-1)*(degree+1)+fee
        return f'⟨{name},{fee},{t},{weight},{a},{beta},{v},{cost}⟩'

    old = re.search(rf'def layer{i} : Layer := ⟨.*?⟩', text)[0]
    new = f'def layer{i} : Layer := ⟨{n},{degree},{m},{retained},{loss}⟩'
    text = once(text, old, new)
    return re.sub(rf'⟨(test{i}_\d+,[^⟩]+)⟩', price, text)


def verify():
    ingest = 0
    for i, (n, m, delta, q) in enumerate(SCHEDULE):
        static_bounds(i)
        # DomainLog.slot reserves five words for each group of four.
        groups = 1 << (21 if i < 2 else 20)
        assert n <= 4*groups and 5*groups <= 2**24
        # Both portions of the ragged heap consist of full eight-block CRT tiles.
        deep = 2*n - (1 << (n-1).bit_length())
        tile = 8 << (15-4*i)
        assert deep % tile == (n-deep) % tile == 0
        assert ticket(i, n, m, q) == NEW[i]
        assert NEW[i]*(m+delta)**q*ceildiv(2**40, n)**q <= 1895 << (40*q-75)
        assert NEW[i] << tuple(NONCE_WIDTHS.values())[i] >= 140*DEN
        quota = K[i]+8
        ingest += 78+n*(187503+44*K[i]+10*quota)+quota*185215
    # PackedBundle0333.ingest_static and PackedBundle0345.indexed_resources.
    assert ingest == 19541757304132
    assert 250000000000000 + ingest <= 272981392768776


def lean(name, text):
    if name == 'PackedBundle0301':
        text = once(text, '| .middle => 4194304 | .last => 2359296',
                    '| .middle => 8388608 | .last => 3145728')
        text = once(text, '| .first => 23 | _ => 22', '| .last => 22 | _ => 23')
        return thresholds(text)
    if name == 'PackedBundle0303Part1':
        return once(text, 'if t = 0 then 23 else 22', 'if t < 2 then 23 else 22')
    if name == 'PackedDomainLog':
        return once(text, 'if l = 0 then 2^21 else 2^20', 'if l < 2 then 2^21 else 2^20')
    if name == 'UnifiedFinish':
        # Rechecked by terminal_size using decide +kernel over the new XIR.
        return once(text, 'def terminalWords : Nat := 455671', 'def terminalWords : Nat := 457363')
    if name == 'PackedBundle0318':
        # reader_budget uses both depth branches in code but pays only the
        # deeper cost plus a branch per position. Keep the aggregate exact.
        steps = sum(n*(8661 + (n-1).bit_length()*7675 + 1) for n, *_ in SCHEDULE)
        return once(text, '2800000000000 := by', f'{steps} := by')
    if name == 'PackedBundle0320':
        text = once(text, 'if l = 1 then 4194304 else 2359296', 'if l = 1 then 8388608 else 3145728')
        text = once(text, 'if l = 1 then 11748 else 1089', 'if l = 1 then 16903 else 1238')
        return once(text, 'if l = 1 then 23 else 22 : Nat', 'if l = 1 then 21 else 24 : Nat')
    if name == 'PackedBundle0343':
        return once(text, '11748+49+20 | .last => 1089+21+20',
                    '16903+49+20 | .last => 1238+21+20')
    if name in ('PackedBandLayer1', 'PackedBandLayer2'):
        return reprice(text, int(name[-1]))
    raise ValueError(name)


def native(text):
    text = once(text, '[1 << 23, 1 << 22, 9 << 18]', '[1 << 23, 1 << 23, 12 << 18]')
    text = once(text, '        1,\n        11,\n        22,', '        1,\n        11,\n        23,')
    # The library domain module closes over the original level heights.
    # Compile its unchanged point and batch algorithms in this module so
    # their bounds use the same local LEVELS as the commitment tree.
    text = once(text, "self as b, Block, Level, domain,", "self as b, Block, Level,")
    release = Path(os.environ.get("PACKED674_STAGE", ".lake/674work/native-agent/release"))
    source = (release/"src/crates/r3core/src/open6.rs").read_text()
    _, body = source.split("pub mod domain {")
    body = body.split("\n}\n", 1)[0]
    if "use super::{F64, LEVELS};" not in body or "pub fn fill(" not in body:
        raise ValueError("review packed domain module")
    return thresholds(text) + "\nmod domain {" + body + "\n}\n"


def stage(directory, kind='lean'):
    verify()
    directory = Path(directory)
    if kind == 'native':
        path = directory/'mod.rs'
        path.write_text(native(path.read_text()))
        return
    names = ('UnifiedFinish', 'PackedBundle0301', 'PackedBundle0303Part1', 'PackedDomainLog',
             'PackedBundle0318', 'PackedBundle0320', 'PackedBundle0343', 'PackedBandLayer1', 'PackedBandLayer2')
    files = [directory/f'{name}.lean' for name in names]
    changes = {path: lean(path.stem, path.read_text()) for path in files}
    for path, text in changes.items():
        path.write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=['lean', 'native'])
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    stage(args.directory, args.kind)

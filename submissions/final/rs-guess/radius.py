"""Generate and optionally refit the larger-radius list certificates."""
import argparse
from contextlib import chdir, redirect_stdout
import json
from pathlib import Path

from grades import LAYOUT
import joint_cert
import layer_search
import package_joint

HERE = Path(__file__).resolve().parent


def adaptive_cover(m, N, e, W):
    """Grow consecutive intervals, checking the rounded dual on the full grid."""
    G = layer_search.c.G

    def attempt(lo, hi):
        cost, row = layer_search.lp.fit(lo, hi, m, N, e / 1e6, width=W)
        if not 0 < cost < m:
            return None
        # Reserve part of the slack for rounding and the grid between LP samples.
        scale = 1 + 0.45 * (m / cost - 1)
        terms = [[j, round(w * scale)] for j, w in row[-1] if round(w * scale) > 0]
        candidate = [*(round(x * scale) for x in row[:3]), lo, hi, terms]
        return candidate if layer_search.checked(candidate, m, N, e, W) else None

    rows = []
    lo, step = 0, G // 5000
    while lo < G:
        best = None
        for _ in range(28):
            hi = min(G, lo + step)
            row = attempt(lo, hi)
            if row:
                best = row
                if hi == G:
                    break
                step *= 2
            elif best:
                break
            else:
                step = max(1, step * 2 // 3)
        if not best:
            raise ValueError(f'No certified interval from {lo}/{G}')
        # Two bisections keep the number of bands down without pushing the
        # slack so close to zero that the kernel reductions become expensive.
        if best[4] < G:
            left, right = best[4], hi
            for _ in range(2):
                mid = (left + right) // 2
                row = attempt(lo, mid)
                if row:
                    best, left = row, mid
                else:
                    right = mid
        step = max(1, (best[4] - lo) * 9 // 10)
        lo = best[4]
        rows.append(best)
    return rows


def refit(cover):
    i, n, m, bits = (cover[key] for key in ('layer', 'n', 'm', 'bits'))
    layer_search.configure(i, n)
    regions = layer_search.regions(i, n, m, bits)
    cover['rows'] = [(adaptive_cover if W == n and i != 2 else layer_search.cover)(m, N, e, W)
                     for N, e, W in regions]


def joint_source(covers):
    # Only the list and duplicate-point part is independent of the wire prices.
    end = 'end Packed674.Columns14.JointPrice'
    src = (HERE / 'JointPrice.lean').read_text().split(end, 1)[0] + end + '\n'
    baseline = json.loads((HERE / 'joint_covers.json').read_text())
    counts = [sum(map(len, c['rows'])) for c in covers]
    assert sum(counts) + 13 <= 256
    src = src.replace('111 band charges', f'{sum(counts)} band charges')
    for i, (old, new) in enumerate(zip(baseline, covers, strict=True)):
        assert i == new['layer'] and new['n'] == old['n']
        assert new['bits'] == old['bits'] and new['m'] < old['m']
        count = sum(map(len, old['rows']))
        src = src.replace(f'{count}+', f'{counts[i]}+')
        src = src.replace(f'(a := {count})', f'(a := {counts[i]})')
        src = src.replace(f" {old['m']}", f" {new['m']}")
    # Certify only the draw inequality. The remaining label and replay
    # charges depend on the wire schedule chosen by the caller.
    tickets = []
    draws = []
    for cover, (n, q, _, _) in zip(covers, LAYOUT, strict=True):
        assert cover['n'] == n
        mass = (cover['m'] + 20) * (((1 << 40) + n - 1) // n)
        tickets.append((1895 << (64 + 40*q - 139)) // mass**q)
        draws.append(q)
    return src + f"""
namespace Radius
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
def points : Fin 3 → Nat := !{[c['n'] for c in covers]}
def agree : Fin 3 → Nat := !{[c['m'] for c in covers]}
def draws : Fin 3 → Nat := !{draws}
def ticket : Fin 3 → Nat := !{tickets}
def mass (k : Fin 3) := (agree k + 20) * ((2^40 + points k - 1) / points k)
theorem draw_bound (k : Fin 3) :
    ticket k * (mass k)^draws k * 2^139 ≤ 1895 * 2^(64 + 40*draws k) ∧
    1895 * 2^(64 + 40*draws k) < (ticket k + 1) * (mass k)^draws k * 2^139 := by
  fin_cases k <;> decide
end Radius
#print axioms Packed674.Columns14.JointPrice.joint
#print axioms Packed674.Columns14.JointPrice.joint_lists
#print axioms Radius.draw_bound
"""


def generate(out, fit=False):
    covers = json.loads((HERE / 'radius_covers.json').read_text())
    out.mkdir(parents=True, exist_ok=True)
    with chdir(HERE):
        for i, cover in enumerate(covers):
            if fit:
                refit(cover)
            assert all(0 < len(rows) <= (256 if i == 2 else 64) for rows in cover['rows'])
            with (out / f'ShortLayer{i}.lean').open('w') as stream, redirect_stdout(stream):
                joint_cert.emit(cover)
    # Layer two pays for its full cover in the joint count, bypassing the
    # coarser standalone 2^-258 corollary that assumes at most 64 bands.
    (out / 'CountedCover.lean').write_text((HERE / 'CountedCover.lean').read_text())
    path = out / 'ShortLayer2.lean'
    src = path.read_text().replace('import ColumnCharges', 'import CountedCover')
    src = src.replace('bandsOK rows', 'bandsChain 0 rows')
    src = src.replace('layerCover layer', 'countedLayerCover layer')
    src = src.replace('Guess.Cover ', 'Guess.CountedCover ')
    src = src.replace('Guess.count_witnesses_exact', 'Guess.count_witnesses_counted')
    path.write_text(src)
    package_joint.split_last_layer(out, stops=(0, 19, 25, 37, 49, 61, 73))
    (out / 'Radius.lean').write_text(joint_source(covers))
    if fit:
        (out / 'radius_covers.json').write_text(json.dumps(covers) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path)
    parser.add_argument('--refit', action='store_true')
    args = parser.parse_args()
    generate(args.out.resolve(), args.refit)

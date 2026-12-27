"""Stage the 1600/295 Lean overlay after generating the private 1841/54 proof.

Usage: python3 split.py PACKED_LEAN PRIVATE_LEAN OVERLAY
Read OVERLAY/order one module at a time with the overlay first on LEAN_PATH.
"""
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import re
import sys

pins = {
    'BitGrade': 'ea1aae8dd04f51d920e764f356e3ea869a37f5735bc55de4222148c559aad09b',
    'TrialReader': 'fc38caa546ddfe8698afec655bafe3649e5b1ad3bb2b33c60dd4bc53411e9833',
    'SharedLate': '76962d81d751df9b58d1a2fda24eed15b10f77fe3844bbc11361f36a58a3436b',
    'JointBinding': '6a1bc741907d4b4d1e8ed15486d2ba27789f44696fdc74a36cd1f67d8b563784',
    'JointPrice': 'f03918179d09c55ee35f35bc5c7ac9a2b67793f209aa4bb12e00956d04650281',
    'PrivateLate': 'cfb0d53b576e59af968f26729bf1451eb9bd556eff5141aabcb985659e5a98e0',
}


def specialize(name, text):
    if name not in pins:
        return text
    if sha256(text.encode()).hexdigest() != pins[name]:
        raise ValueError(f'Unexpected baseline module {name}')
    if name == 'BitGrade':
        return (text.replace('widths1841', 'widths1600').replace('codes 7', 'codes 4')
                .replace('7 ≤', '4 ≤').replace('232 ≤', '229 ≤'))
    if name == 'TrialReader':
        return text.replace('7 ≤ width', '4 ≤ width')
    if name == 'JointPrice':
        # The exponents are per-layer minima minus the 139-bit price scale.
        text = text.replace('54 * 2^93', '295 * 2^(![90,91,93] k : Nat)')
    if name == 'JointBinding':
        text = text.replace('7 ≤ bytes', '4 ≤ bytes')
    if name == 'SharedLate':
        # The middle tree needs at least 230 bits to cover its larger ticket.
        a = text.index('  have hw := (BitGrade.limits')
        b = text.index('theorem fiber_price', a)
        text = text[:a] + '''  let floor : Layer → Nat := fun t => if t = .first then 229 else if t = .middle then 230 else 232
  have hw : floor l ≤ mchgBitWidth (Columns14.Trial.width l i) := by
    unfold Columns14.Trial.width
    dsimp only
    split
    · cases l <;> decide
    · by_cases hr : Columns14.Trial.depth l - i.log2 < 16
      · have bounds (t : Layer) : ∀ r : Fin 16, floor t ≤ mchgBitWidth (BitGrade.grade t.idx r) := by
          cases t <;> decide +kernel
        exact bounds l ⟨_,hr⟩
      · rw [BitGrade.grade, ite_eq_right (by omega)]
        cases l <;> decide
  have h : passing l * 2^139 ≤ 295 * 2^(floor l) := by cases l <;> decide +kernel
  exact h.trans (Nat.mul_le_mul_left 295 (Nat.pow_le_pow_right (by decide) hw))

''' + text[b:]
    return re.sub(r'\b54\b', '295', text.replace('1841', '1600'))


def stage(packed, private, out):
    if out.resolve() in (packed.resolve(), private.resolve(), Path(__file__).parent.resolve()):
        raise ValueError('Use a separate overlay directory')
    files = {f.stem: f for directory in (packed, Path(__file__).parent, private)
             for f in sorted(directory.glob('*.lean'))}
    deps = {}
    todo = ['PrivateSolution', 'CheckPrivate']
    while todo:
        n = todo.pop()
        if n in deps:
            continue
        imports = re.findall(r'^\s*(?:public +)?import +(\w+)', files[n].read_text(), re.M)
        deps[n] = sorted(set(imports) & files.keys())
        todo.extend(deps[n])
    order = []
    affected = set()
    for n in TopologicalSorter(deps).static_order():
        if n in pins or affected.intersection(deps[n]):
            order.append(n)
            affected.add(n)
    if not pins.keys() <= affected or not {'PrivateSolution', 'CheckPrivate'} <= affected:
        raise ValueError('Missing split or certificate module')
    sources = {n: specialize(n, files[n].read_text()) for n in order}
    out.mkdir(parents=True, exist_ok=True)
    for n, text in sources.items():
        dest = out / (n + '.lean')
        if not dest.exists() or dest.read_text() != text:
            dest.write_text(text)
    (out / 'order').write_text(''.join(n + '\n' for n in order))


if __name__ == '__main__':
    stage(*map(Path, sys.argv[1:]))

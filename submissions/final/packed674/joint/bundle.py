"""Bundle the joint proofs in dependency order to reduce Lake startup time."""
from pathlib import Path
import argparse
import shutil
from release import graph, IMPORT, check_sizes


def bundle(src, out):
    lean = src / 'lean'
    dest = out / 'lean'
    if dest.exists() and any(dest.iterdir()):
        raise ValueError('use a fresh output directory')
    deps, order = graph(lean)
    dest.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src/'claim.json', out/'claim.json')
    # Keep the circuit and extractor off the critical path of Binding.opening.
    units = ('SharedCircuit', 'SharedOutput', 'SharedTerminal')
    levels = {'PackedBundle0338': 1, 'PackedBundle0363': 2}
    for mod in order:
        if mod.startswith('Joint') or mod == 'Fast':
            levels[mod] = max((levels.get(d, 0) for d in deps[mod]), default=0)
        elif mod != 'Solution':
            shutil.copyfile(lean/(mod+'.lean'), dest/(mod+'.lean'))
    for i, name in enumerate(units):
        external = set(units[:i])
        parts = []
        for mod in order:
            if not (mod.startswith('Joint') or mod == 'Fast') or levels[mod] != i:
                continue
            text = (lean/(mod+'.lean')).read_text()
            external.update(m for m in IMPORT.findall(text) if m != 'Fast' and not m.startswith('Joint'))
            parts.append(f'section Scope{mod}\n{IMPORT.sub("",text).strip()}\nend Scope{mod}\n')
        imports = ''.join(f'import {m}\n' for m in sorted(external))
        (dest/(name+'.lean')).write_text(imports+'\n'+'\n'.join(parts))
    text = IMPORT.sub(lambda m: '' if m[1].startswith('Joint') else m[0], (lean/'Solution.lean').read_text())
    (dest/'Solution.lean').write_text('import SharedTerminal\n' + text)
    graph(dest)
    check_sizes(dest, out/'claim.json', out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    bundle(args.stage, args.out)

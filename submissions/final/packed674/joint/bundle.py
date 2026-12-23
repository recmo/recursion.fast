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
    members = {m for m in deps if m.startswith('Joint') or m == 'Fast'}
    name = 'SharedTerminal'
    external = set()
    parts = []
    for mod in order:
        path = lean / (mod + '.lean')
        if mod in members:
            text = path.read_text()
            external.update(set(IMPORT.findall(text)) - members)
            parts.append(f'section Scope{mod}\n{IMPORT.sub("",text).strip()}\nend Scope{mod}\n')
        elif mod == 'Solution':
            text = IMPORT.sub(lambda m: '' if m[1] in members else m[0], path.read_text())
            (dest/path.name).write_text(f'import {name}\n' + text)
        else:
            shutil.copyfile(path, dest/path.name)
    imports = ''.join(f'import {m}\n' for m in sorted(external))
    (dest/(name+'.lean')).write_text(imports+'\n'+'\n'.join(parts))
    graph(dest)
    check_sizes(dest, out/'claim.json', out)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    bundle(args.stage, args.out)
